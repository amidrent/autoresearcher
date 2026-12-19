use crate::{
    Result,
    config::{ServerConfig, SessionCookie, remove_cookie},
};
use axum::{
    Router,
    body::{Body, to_bytes},
    extract::{Request, State},
    http::{HeaderMap, HeaderValue, Method, StatusCode, Uri, header::*},
    response::{IntoResponse, Response},
};
use futures_util::StreamExt;
use reqwest::{
    Client, RequestBuilder,
    cookie::{CookieStore, Jar},
    redirect,
};
use serde::Serialize;
use std::{
    io,
    path::PathBuf,
    sync::{Arc, Mutex, MutexGuard},
    time::Duration,
};
use tokio::{net::TcpListener, sync::watch, task::JoinHandle};

const ALLOWED_METHODS: &str = "GET, POST, PUT, PATCH, DELETE, OPTIONS";
const ALLOWED_HEADERS: &str = "Content-Type, X-CSRF-Token, Last-Event-ID";
const ARTIFACT_HASH: &str = "x-artifact-sha256";
const UNAVAILABLE: &str = "Studio bridge unavailable";

#[derive(Serialize)]
pub struct ProxyInfo {
    base_url: String,
}

pub struct Bridge {
    path: PathBuf,
    gateway: Arc<Gateway>,
    server: JoinHandle<()>,
}

struct Gateway {
    host: String,
    session_path: PathBuf,
    active: Mutex<Option<Session>>,
}

struct Session {
    config: ServerConfig,
    prefix: String,
    client: Client,
    jar: Jar,
    // A change of server or identity invalidates all earlier requests and SSE.
    lifetime: watch::Sender<()>,
}

impl Bridge {
    pub async fn bind(directory: PathBuf) -> io::Result<Self> {
        let path = directory.join("studio.json");
        let session_path = directory.join("session.json");
        let session = ServerConfig::load(&path)?.map(Session::new).transpose()?;
        if let Some(active) = &session
            && let Some(cookie) = active.config.load_cookie(&session_path)
        {
            active.install(&cookie);
        }
        let listener = TcpListener::bind((std::net::Ipv4Addr::LOCALHOST, 0)).await?;
        let gateway = Arc::new(Gateway {
            host: listener.local_addr()?.to_string(),
            session_path,
            active: Mutex::new(session),
        });
        let router = Router::new().fallback(handle).with_state(gateway.clone());
        let server = tokio::spawn(async move {
            if axum::serve(listener, router).await.is_err() {
                eprintln!("Studio loopback bridge stopped");
            }
        });
        Ok(Self {
            path,
            gateway,
            server,
        })
    }

    fn active(&self) -> Result<MutexGuard<'_, Option<Session>>> {
        self.gateway.active.lock().map_err(|_| UNAVAILABLE)
    }

    pub fn config(&self) -> Result<Option<ServerConfig>> {
        Ok(self.active()?.as_ref().map(|s| s.config.clone()))
    }

    pub fn configure(&self, url: &str) -> Result<()> {
        let config = ServerConfig::parse(url)?;
        let mut active = self.active()?;
        if active.as_ref().is_some_and(|old| old.config == config) {
            return Ok(());
        }
        let next = Session::new(config).map_err(|_| UNAVAILABLE)?;
        next.config
            .save(&self.path)
            .map_err(|_| "Cannot save Studio server")?;
        *active = Some(next);
        remove_cookie(&self.gateway.session_path).map_err(|_| "Cannot remove saved Studio session")
    }

    pub fn proxy_info(&self) -> Result<ProxyInfo> {
        let active = self.active()?;
        let session = active.as_ref().ok_or("Connect to a Studio server first")?;
        Ok(ProxyInfo {
            base_url: format!("http://{}{}", self.gateway.host, session.prefix),
        })
    }
}

impl Drop for Bridge {
    fn drop(&mut self) {
        self.server.abort();
        if let Ok(mut active) = self.active() {
            *active = None;
        }
    }
}

impl Session {
    fn new(config: ServerConfig) -> io::Result<Self> {
        let mut random = [0u8; 32];
        getrandom::fill(&mut random).map_err(|_| io::Error::other("No system randomness"))?;
        let token: String = random.iter().map(|b| format!("{b:02x}")).collect();
        let client = Client::builder()
            .no_proxy()
            .redirect(redirect::Policy::none())
            .connect_timeout(Duration::from_secs(10))
            // Read timeout resets on each chunk, including the 20 s SSE heartbeat.
            .read_timeout(Duration::from_secs(60))
            .build()
            .map_err(io::Error::other)?;
        Ok(Self {
            config,
            prefix: format!("/p/{token}"),
            client,
            jar: Jar::default(),
            lifetime: watch::channel(()).0,
        })
    }

    fn install(&self, cookie: &SessionCookie) {
        let (name, value) = cookie.pair();
        self.jar.add_cookie_str(
            &format!("{name}={value}; Path=/; HttpOnly"),
            &self.config.origin(),
        );
    }

    fn request(&self, method: &Method, uri: &Uri, headers: &HeaderMap) -> Option<Forward> {
        let path = uri.path().strip_prefix(&self.prefix)?;
        if uri.scheme().is_some() || uri.authority().is_some() || !api_path(path) {
            return None;
        }
        // Never join or parse client text as a relative/absolute URL. The
        // validated configuration is the only source of scheme and authority.
        let mut url = self.config.origin();
        url.set_path(path);
        url.set_query(uri.query());
        let origin = url.origin().ascii_serialization();
        // Snapshot only this origin's jar. No automatic Set-Cookie processing:
        // only a successful login may install a new credential.
        let cookie = self.jar.cookies(&url);
        let mut request = self
            .client
            .request(method.clone(), url)
            .header(ORIGIN, origin);
        if let Some(mut cookie) = cookie {
            cookie.set_sensitive(true);
            request = request.header(COOKIE, cookie);
        }
        for name in [
            ACCEPT.as_str(),
            CONTENT_TYPE.as_str(),
            "x-csrf-token",
            "last-event-id",
        ] {
            for value in headers.get_all(name) {
                request = request.header(name, value);
            }
        }
        let route = match (method, path) {
            (&Method::POST, "/api/auth/login") => Route::Login,
            (&Method::POST, "/api/auth/logout") => Route::Logout,
            (&Method::GET, "/api/auth/me") => Route::Me,
            _ => Route::Other,
        };
        Some(Forward {
            request,
            route,
            end: self.lifetime.subscribe(),
        })
    }
}

fn api_path(path: &str) -> bool {
    path.starts_with("/api/")
        && path[5..].split('/').all(|part| {
            !matches!(part, "" | "." | "..")
                && part
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~'))
        })
}

fn authorize(gateway: &Gateway, req: &Request) -> Option<Forward> {
    let mut hosts = req.headers().get_all(HOST).iter();
    if hosts.next()? != gateway.host.as_str() || hosts.next().is_some() {
        return None;
    }
    let mut origins = req.headers().get_all(ORIGIN).iter();
    if let Some(origin) = origins.next() {
        if origins.next().is_some()
            || !matches!(
                origin.to_str().ok()?,
                "tauri://localhost" | "http://tauri.localhost" | "https://tauri.localhost"
            )
        {
            return None;
        }
    } else if req.method() == Method::OPTIONS {
        return None;
    }
    gateway
        .active
        .lock()
        .ok()?
        .as_ref()?
        .request(req.method(), req.uri(), req.headers())
}

async fn handle(State(gateway): State<Arc<Gateway>>, req: Request) -> Response {
    let Some(forward) = authorize(&gateway, &req) else {
        return StatusCode::FORBIDDEN.into_response();
    };
    let (parts, body) = req.into_parts();
    let mut response = match parts.method {
        Method::OPTIONS => StatusCode::NO_CONTENT.into_response(),
        Method::GET | Method::POST | Method::PUT | Method::PATCH | Method::DELETE => forward
            .send(&gateway, body)
            .await
            .unwrap_or_else(IntoResponse::into_response),
        _ => StatusCode::METHOD_NOT_ALLOWED.into_response(),
    };
    let headers = response.headers_mut();
    headers.insert(CACHE_CONTROL, HeaderValue::from_static("no-store"));
    headers.insert(X_CONTENT_TYPE_OPTIONS, HeaderValue::from_static("nosniff"));
    headers.insert(VARY, HeaderValue::from_static("Origin"));
    if let Some(origin) = parts.headers.get(ORIGIN) {
        headers.insert(ACCESS_CONTROL_ALLOW_ORIGIN, origin.clone());
        headers.insert(
            ACCESS_CONTROL_ALLOW_CREDENTIALS,
            HeaderValue::from_static("true"),
        );
        headers.insert(
            ACCESS_CONTROL_EXPOSE_HEADERS,
            HeaderValue::from_static("X-Artifact-SHA256, Retry-After"),
        );
        if parts.method == Method::OPTIONS {
            headers.insert(
                ACCESS_CONTROL_ALLOW_METHODS,
                HeaderValue::from_static(ALLOWED_METHODS),
            );
            headers.insert(
                ACCESS_CONTROL_ALLOW_HEADERS,
                HeaderValue::from_static(ALLOWED_HEADERS),
            );
        }
    }
    response
}

#[derive(Clone, Copy)]
enum Route {
    Login,
    Logout,
    Me,
    Other,
}

impl Gateway {
    fn replace_cookie(
        &self,
        end: &mut watch::Receiver<()>,
        route: Route,
        cookie: Option<SessionCookie>,
    ) -> std::result::Result<(), StatusCode> {
        // Check the generation under the same lock as configure and persist.
        // A delayed login or /me cannot overwrite a newer identity on disk.
        let mut active = self
            .active
            .lock()
            .map_err(|_| StatusCode::INTERNAL_SERVER_ERROR)?;
        let session = active.as_mut().ok_or(StatusCode::GONE)?;
        if !matches!(end.has_changed(), Ok(false)) {
            return Err(StatusCode::GONE);
        }
        // Closing SSE on logout can prompt an anonymous /me. Its 401 must
        // not cancel the in-flight logout that revokes the server session.
        if !matches!(route, Route::Me) || session.jar.cookies(&session.config.origin()).is_some() {
            session.lifetime.send_replace(());
            *end = session.lifetime.subscribe();
        }
        session.jar = Jar::default();
        if let Some(cookie) = cookie {
            session.install(&cookie);
            if session
                .config
                .save_cookie(&self.session_path, cookie)
                .is_ok()
            {
                return Ok(());
            }
            // A failed write must never leave a previous user's login behind.
            eprintln!("Cannot save Studio session; using memory only");
        }
        if remove_cookie(&self.session_path).is_err() {
            // Still send logout upstream so the server can revoke the token.
            eprintln!("Cannot remove saved Studio session");
        }
        Ok(())
    }
}

struct Forward {
    request: RequestBuilder,
    route: Route,
    end: watch::Receiver<()>,
}

impl Forward {
    async fn send(
        mut self,
        gateway: &Gateway,
        body: Body,
    ) -> std::result::Result<Response, StatusCode> {
        if matches!(self.route, Route::Logout) {
            // This request already holds its cookie. Forget it locally even if
            // the network goes down before the server acknowledges logout.
            gateway.replace_cookie(&mut self.end, self.route, None)?;
        }
        let upstream = tokio::select! {
            biased;
            _ = self.end.changed() => return Err(StatusCode::GONE),
            result = async {
                let bytes = to_bytes(body, 1 << 20).await.map_err(|_| StatusCode::PAYLOAD_TOO_LARGE)?;
                self.request.body(bytes).send().await.map_err(|_| StatusCode::BAD_GATEWAY)
            } => result?,
        };
        let status = upstream.status();
        if status.is_redirection() {
            return Err(StatusCode::BAD_GATEWAY);
        }
        match (self.route, status) {
            (Route::Login, StatusCode::OK) => {
                let mut cookies = upstream
                    .cookies()
                    .filter_map(|c| SessionCookie::parse(c.name(), c.value()));
                let cookie = cookies.next().filter(|_| cookies.next().is_none());
                let valid = cookie.is_some();
                gateway.replace_cookie(&mut self.end, self.route, cookie)?;
                if !valid {
                    return Err(StatusCode::BAD_GATEWAY);
                }
            }
            (Route::Me, StatusCode::UNAUTHORIZED) => {
                gateway.replace_cookie(&mut self.end, self.route, None)?
            }
            _ => {}
        }
        let mut response = Response::builder().status(status);
        // Set-Cookie, Location, hop-by-hop and upstream CORS headers stay private.
        for name in [CONTENT_TYPE.as_str(), ARTIFACT_HASH, RETRY_AFTER.as_str()] {
            if let Some(value) = upstream.headers().get(name) {
                response = response.header(name, value);
            }
        }
        let stream = upstream.bytes_stream().take_until(async move {
            let _ = self.end.changed().await;
        });
        response
            .body(Body::from_stream(stream))
            .map_err(|_| StatusCode::BAD_GATEWAY)
    }
}

#[cfg(test)]
mod tests;
