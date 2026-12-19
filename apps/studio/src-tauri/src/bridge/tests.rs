use super::*;
use axum::body::Bytes;
use futures_util::stream;
use std::fs;
use tokio::time::timeout;

const APP: &str = "tauri://localhost";
const PDF: &[u8] = b"%PDF-1.7\n\x00\xff\n%%EOF\n";
const DIGEST: &str = "f7e14b30a9f23e023d9e94d90012eb0360d79e97a766222c6d4e82fdb332c846";
const EVENT: &[u8] = b"id: 9\ndata: {\"type\":\"audit\"}\n\n";

async fn upstream() -> String {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());
    let app = Router::new().fallback(endpoint).with_state(origin.clone());
    tokio::spawn(async move { axum::serve(listener, app).await.unwrap() });
    origin
}

async fn endpoint(State(origin): State<String>, req: Request) -> Response {
    let headers = req.headers();
    if headers.get(ORIGIN).and_then(|h| h.to_str().ok()) != Some(&origin)
        || headers.contains_key(AUTHORIZATION)
        || headers.contains_key("x-forwarded-for")
        || headers.contains_key(REFERER)
    {
        return StatusCode::BAD_REQUEST.into_response();
    }
    let query = req.uri().query();
    let expected = if query == Some("studio") {
        "studio_session=opaque"
    } else {
        "ar_studio_session=opaque"
    };
    match (req.method(), req.uri().path()) {
        (&Method::GET, "/api/health") => "healthy".into_response(),
        (&Method::GET, "/api/redirect") => {
            axum::response::Redirect::temporary("/api/health").into_response()
        }
        (&Method::POST, "/api/auth/login") if query == Some("denied") => (
            StatusCode::UNAUTHORIZED,
            [(SET_COOKIE, "ar_studio_session=opaque; Path=/")],
        )
            .into_response(),
        (&Method::POST, "/api/auth/login") => (
            [
                (SET_COOKIE, "unrelated=ignored; Path=/"),
                (
                    SET_COOKIE,
                    if query == Some("studio") {
                        "studio_session=opaque; HttpOnly; Path=/; SameSite=Lax; Secure"
                    } else {
                        "ar_studio_session=opaque; HttpOnly; Path=/; SameSite=Lax; Secure"
                    },
                ),
                (ACCESS_CONTROL_ALLOW_ORIGIN, "*"),
                (ACCESS_CONTROL_ALLOW_CREDENTIALS, "false"),
            ],
            r#"{"user":{"role":"owner"},"csrf_token":"test-csrf"}"#,
        )
            .into_response(),
        _ if headers.get(COOKIE).is_none_or(|h| h != expected) || query == Some("revoked") => {
            StatusCode::UNAUTHORIZED.into_response()
        }
        (&Method::GET, "/api/auth/me") => StatusCode::OK.into_response(),
        (&Method::POST, "/api/auth/logout") => StatusCode::NO_CONTENT.into_response(),
        (&Method::PUT, "/api/me/preferences") => {
            if headers.get("x-csrf-token").is_none_or(|v| v != "test-csrf")
                || headers
                    .get(CONTENT_TYPE)
                    .is_none_or(|v| v != "application/json")
            {
                return StatusCode::FORBIDDEN.into_response();
            }
            to_bytes(req.into_body(), 1024)
                .await
                .unwrap()
                .into_response()
        }
        (&Method::GET, "/api/events")
            if headers.get("last-event-id").is_some_and(|id| id == "8") =>
        {
            let frame = stream::once(async { Ok::<_, io::Error>(Bytes::from_static(EVENT)) });
            (
                [(CONTENT_TYPE, "text/event-stream")],
                Body::from_stream(frame.chain(stream::pending())),
            )
                .into_response()
        }
        (&Method::GET, "/api/runs/ab/pdf") => (
            [("content-type", "application/pdf"), (ARTIFACT_HASH, DIGEST)],
            PDF,
        )
            .into_response(),
        (&Method::GET, "/api/audit") => req
            .uri()
            .query()
            .unwrap_or_default()
            .to_owned()
            .into_response(),
        _ => StatusCode::NOT_FOUND.into_response(),
    }
}

struct Fixture {
    dir: tempfile::TempDir,
    origin: String,
    bridge: Bridge,
    web: Client,
}

impl Fixture {
    async fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        let bridge = Bridge::bind(dir.path().to_owned()).await.unwrap();
        assert!(bridge.config().unwrap().is_none());
        assert!(bridge.proxy_info().is_err());
        let origin = upstream().await;
        bridge.configure(&origin).unwrap();
        let web = Client::builder()
            .no_proxy()
            .timeout(Duration::from_secs(5))
            .build()
            .unwrap();
        Self {
            dir,
            origin,
            bridge,
            web,
        }
    }

    fn base(&self) -> String {
        self.bridge.proxy_info().unwrap().base_url
    }

    fn url(&self, path: &str) -> String {
        format!("{}{path}", self.base())
    }

    fn saved(&self) -> PathBuf {
        self.dir.path().join("session.json")
    }

    async fn restart(self) -> Self {
        drop(self.bridge);
        let bridge = Bridge::bind(self.dir.path().to_owned()).await.unwrap();
        Self { bridge, ..self }
    }

    async fn login(&self) {
        let response = self
            .web
            .post(self.url("/api/auth/login"))
            .header(ORIGIN, APP)
            .send()
            .await
            .unwrap();
        assert_eq!(response.status(), StatusCode::OK);
        assert!(!response.headers().contains_key(SET_COOKIE));
        assert_eq!(response.headers()[ACCESS_CONTROL_ALLOW_ORIGIN], APP);
        assert_eq!(response.headers()[ACCESS_CONTROL_ALLOW_CREDENTIALS], "true");
        let session: serde_json::Value =
            serde_json::from_slice(&response.bytes().await.unwrap()).unwrap();
        assert_eq!(session["user"]["role"], "owner");
        assert_eq!(session["csrf_token"], "test-csrf");
    }

    async fn me(&self) -> StatusCode {
        self.web
            .get(self.url("/api/auth/me"))
            .send()
            .await
            .unwrap()
            .status()
    }
}

#[tokio::test]
async fn only_exact_loopback_host_capability_and_webview_origin() {
    let f = Fixture::new().await;
    let base = f.base();
    let (host, token) = base.split_once("/p/").unwrap();
    assert!(host.starts_with("http://127.0.0.1:"));
    assert_eq!(token.len(), 64);
    assert!(token.bytes().all(|b| b.is_ascii_hexdigit()));
    let health = f.url("/api/health");
    for req in [
        f.web.get(format!("{host}/api/health")),
        f.web.get(format!("{host}/p/{}/api/health", "f".repeat(64))),
        f.web.get(format!("{base}0/api/health")),
        f.web.get(&health).header(HOST, "127.0.0.1"),
        f.web.get(&health).header(HOST, "127.0.0.1:1"),
        f.web.get(&health).header(HOST, "localhost"),
        f.web.get(&health).header(ORIGIN, "null"),
        f.web
            .get(&health)
            .header(ORIGIN, "https://tauri.localhost.evil"),
        f.web.get(&health).header(ORIGIN, APP).header(ORIGIN, APP),
        f.web
            .request(Method::OPTIONS, &health)
            .header(ORIGIN, "https://evil.invalid"),
        f.web
            .request(Method::OPTIONS, format!("{host}/api/health"))
            .header(ORIGIN, APP),
    ] {
        let res = req.send().await.unwrap();
        assert_eq!(res.status(), StatusCode::FORBIDDEN);
        assert!(!res.headers().contains_key(ACCESS_CONTROL_ALLOW_ORIGIN));
    }
    let res = f.web.get(health).send().await.unwrap();
    assert!(!res.headers().contains_key(ACCESS_CONTROL_ALLOW_ORIGIN));
    assert_eq!(res.text().await.unwrap(), "healthy");
}

#[tokio::test]
async fn preflight_is_local_and_only_reflects_tauri_origins() {
    let f = Fixture::new().await;
    for origin in [APP, "http://tauri.localhost", "https://tauri.localhost"] {
        let res = f
            .web
            .request(Method::OPTIONS, f.url("/api/me/preferences"))
            .header(ORIGIN, origin)
            .header(ACCESS_CONTROL_REQUEST_METHOD, "PUT")
            .header(ACCESS_CONTROL_REQUEST_HEADERS, "content-type,x-csrf-token")
            .send()
            .await
            .unwrap();
        assert_eq!(res.status(), StatusCode::NO_CONTENT);
        let h = res.headers();
        assert_eq!(h[ACCESS_CONTROL_ALLOW_ORIGIN], origin);
        assert_eq!(h[ACCESS_CONTROL_ALLOW_CREDENTIALS], "true");
        assert_eq!(
            h[ACCESS_CONTROL_ALLOW_HEADERS],
            "Content-Type, X-CSRF-Token, Last-Event-ID"
        );
        assert_eq!(
            h[ACCESS_CONTROL_ALLOW_METHODS],
            "GET, POST, PUT, PATCH, DELETE, OPTIONS"
        );
        assert_eq!(h[VARY], "Origin");
    }
}

#[tokio::test]
async fn rejects_non_api_paths_absolute_form_traversal_and_redirects() {
    let f = Fixture::new().await;
    let uri = f.base().parse::<Uri>().unwrap();
    for path in [
        "/",
        "/api",
        "/api/",
        "/api//other",
        "/api/a/../admin",
        "/api/./health",
        "/api/%2e%2e/health",
        "/api/http://127.0.0.1:1",
        "/api/%2f%2flocalhost",
        "/api/%5cfoo",
        "//example.org/api/health",
        "/api/auth/%252f",
        "/apiXYZ/health",
    ] {
        // Avoid client-side URL normalization so the bridge sees the raw path.
        let req = Request::builder()
            .uri(format!("{}{path}", uri.path()))
            .header(HOST, uri.authority().unwrap().as_str())
            .body(Body::empty())
            .unwrap();
        assert!(authorize(&f.bridge.gateway, &req).is_none(), "{path}");
    }
    let req = Request::builder()
        .uri(f.url("/api/health"))
        .header(HOST, uri.authority().unwrap().as_str())
        .body(Body::empty())
        .unwrap();
    assert!(authorize(&f.bridge.gateway, &req).is_none());
    let res = f.web.get(f.url("/api/redirect")).send().await.unwrap();
    assert_eq!(res.status(), StatusCode::BAD_GATEWAY);
    assert!(!res.headers().contains_key(LOCATION));
    let res = f.web.head(f.url("/api/health")).send().await.unwrap();
    assert_eq!(res.status(), StatusCode::METHOD_NOT_ALLOWED);
}

#[tokio::test]
async fn jar_and_disk_are_cleared_even_when_only_port_changes() {
    let f = Fixture::new().await;
    let old = f.base();
    let res = f
        .web
        .get(f.url("/api/auth/me"))
        .header(COOKIE, "ar_studio_session=opaque")
        .send()
        .await
        .unwrap();
    assert_eq!(res.status(), StatusCode::UNAUTHORIZED);
    f.login().await;
    f.bridge.configure(&f.origin).unwrap();
    assert_eq!(f.me().await, StatusCode::OK);
    assert!(f.bridge.configure("http://remote").is_err());
    assert_eq!(f.base(), old);
    assert!(f.saved().is_file());
    f.bridge.configure(&upstream().await).unwrap();
    assert!(!f.saved().exists());
    assert_ne!(old, f.base());
    assert_eq!(f.me().await, StatusCode::UNAUTHORIZED);
    assert_eq!(
        f.web
            .get(format!("{old}/api/health"))
            .send()
            .await
            .unwrap()
            .status(),
        StatusCode::FORBIDDEN
    );
    f.bridge.configure(&f.origin).unwrap();
    assert_eq!(f.me().await, StatusCode::UNAUTHORIZED);
}

#[tokio::test]
async fn restart_restores_only_private_session_and_logout_forgets_it() {
    let f = Fixture::new().await;
    f.login().await;
    let saved: serde_json::Value = serde_json::from_slice(&fs::read(f.saved()).unwrap()).unwrap();
    assert!(saved == serde_json::json!({"url": f.origin, "session_cookie": "opaque"}));
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            f.saved().metadata().unwrap().permissions().mode() & 0o777,
            0o600
        );
    }
    let old = f.base();
    let f = f.restart().await;
    assert_ne!(old, f.base());
    assert_eq!(f.me().await, StatusCode::OK);
    let logout = f.web.post(f.url("/api/auth/logout")).send().await.unwrap();
    assert_eq!(logout.status(), StatusCode::NO_CONTENT);
    assert!(!f.saved().exists());
    assert_eq!(f.me().await, StatusCode::UNAUTHORIZED);
    assert_eq!(f.restart().await.me().await, StatusCode::UNAUTHORIZED);
}

#[tokio::test]
async fn anonymous_me_during_logout_does_not_cancel_server_revocation() {
    let f = Fixture::new().await;
    f.login().await;
    let (resume, wait) = tokio::sync::oneshot::channel();
    // Withhold the body until the SSE disconnect has prompted a second /me.
    let body = reqwest::Body::wrap_stream(stream::once(async move {
        let _ = wait.await;
        Ok::<_, io::Error>(Bytes::from_static(b"{}"))
    }));
    let logout = f.web.post(f.url("/api/auth/logout")).body(body).send();
    let probe = async {
        while f.saved().exists() {
            tokio::task::yield_now().await;
        }
        assert_eq!(f.me().await, StatusCode::UNAUTHORIZED);
        let _ = resume.send(());
    };
    let (response, check) = tokio::join!(logout, timeout(Duration::from_secs(3), probe));
    check.unwrap();
    assert_eq!(response.unwrap().status(), StatusCode::NO_CONTENT);
}

#[tokio::test]
async fn restores_go_server_cookie_under_its_original_name() {
    let f = Fixture::new().await;
    let login = f
        .web
        .post(f.url("/api/auth/login?studio"))
        .send()
        .await
        .unwrap();
    assert_eq!(login.status(), StatusCode::OK);
    let f = f.restart().await;
    let me = f
        .web
        .get(f.url("/api/auth/me?studio"))
        .send()
        .await
        .unwrap();
    assert_eq!(me.status(), StatusCode::OK);
}

#[tokio::test]
async fn failed_login_cannot_set_cookies_and_me_401_clears_both_stores() {
    let f = Fixture::new().await;
    let denied = f
        .web
        .post(f.url("/api/auth/login?denied"))
        .send()
        .await
        .unwrap();
    assert_eq!(denied.status(), StatusCode::UNAUTHORIZED);
    assert!(!f.saved().exists());
    assert_eq!(f.me().await, StatusCode::UNAUTHORIZED);
    f.login().await;
    let revoked = f
        .web
        .get(f.url("/api/auth/me?revoked"))
        .send()
        .await
        .unwrap();
    assert_eq!(revoked.status(), StatusCode::UNAUTHORIZED);
    assert!(!f.saved().exists());
    assert_eq!(f.me().await, StatusCode::UNAUTHORIZED);
    assert_eq!(f.restart().await.me().await, StatusCode::UNAUTHORIZED);
}

#[tokio::test]
async fn malformed_or_wrong_origin_sessions_are_not_loaded() {
    let mut f = Fixture::new().await;
    let other = upstream().await;
    for json in [
        "not json".to_owned(),
        serde_json::json!({"url": other, "session_cookie": "opaque"}).to_string(),
        serde_json::json!({"url": f.origin, "session_cookie": "opaque", "extra": 1}).to_string(),
        serde_json::json!({"url": f.origin, "session_cookie": "opaque; other=cookie"}).to_string(),
        serde_json::json!({"url": f.origin, "session_cookie": "opaque\n"}).to_string(),
        serde_json::json!({"url": f.origin, "session_cookie": "x".repeat(513)}).to_string(),
    ] {
        f.login().await;
        fs::write(f.saved(), json).unwrap();
        f = f.restart().await;
        assert!(
            f.bridge
                .active()
                .unwrap()
                .as_ref()
                .is_some_and(|s| s.jar.cookies(&s.config.origin()).is_none())
        );
        assert_eq!(f.me().await, StatusCode::UNAUTHORIZED);
    }
}

#[cfg(unix)]
#[tokio::test]
async fn symlinked_or_public_sessions_are_not_loaded() {
    use std::os::unix::fs::{PermissionsExt, symlink};
    let f = Fixture::new().await;
    f.login().await;
    let target = f.dir.path().join("other.json");
    fs::rename(f.saved(), &target).unwrap();
    symlink(&target, f.saved()).unwrap();
    let f = f.restart().await;
    assert_eq!(f.me().await, StatusCode::UNAUTHORIZED);
    assert!(target.is_file());
    f.login().await;
    fs::set_permissions(f.saved(), fs::Permissions::from_mode(0o644)).unwrap();
    assert_eq!(f.restart().await.me().await, StatusCode::UNAUTHORIZED);
}

#[tokio::test]
async fn stale_responses_cannot_restore_a_forgotten_session() {
    let f = Fixture::new().await;
    f.login().await;
    let mut old = f
        .bridge
        .active()
        .unwrap()
        .as_ref()
        .unwrap()
        .lifetime
        .subscribe();
    let result = f.web.post(f.url("/api/auth/logout")).send().await.unwrap();
    assert_eq!(result.status(), StatusCode::NO_CONTENT);
    let cookie = SessionCookie::parse("ar_studio_session", "opaque");
    assert_eq!(
        f.bridge
            .gateway
            .replace_cookie(&mut old, Route::Login, cookie),
        Err(StatusCode::GONE)
    );
    assert!(!f.saved().exists());
    assert_eq!(f.me().await, StatusCode::UNAUTHORIZED);
}

#[tokio::test]
async fn failed_save_does_not_switch_the_live_session() {
    let f = Fixture::new().await;
    f.login().await;
    let old = f.base();
    let path = f.dir.path().join("studio.json");
    std::fs::rename(&path, f.dir.path().join("previous.json")).unwrap();
    std::fs::create_dir(path).unwrap();
    assert!(f.bridge.configure(&upstream().await).is_err());
    assert_eq!(f.base(), old);
    assert_eq!(f.me().await, StatusCode::OK);
}

#[tokio::test]
async fn live_http_csrf_streaming_events_and_binary_pdf() {
    let f = Fixture::new().await;
    f.login().await;
    let put = || {
        f.web
            .put(f.url("/api/me/preferences"))
            .header(ORIGIN, APP)
            .header(CONTENT_TYPE, "application/json")
            .body("{}")
    };
    assert_eq!(put().send().await.unwrap().status(), StatusCode::FORBIDDEN);
    let res = put()
        .header("x-csrf-token", "test-csrf")
        .header(AUTHORIZATION, "untrusted")
        .header("x-forwarded-for", "192.0.2.1")
        .header(REFERER, "http://example.org")
        .send()
        .await
        .unwrap();
    assert_eq!(res.text().await.unwrap(), "{}");
    let audit = f
        .web
        .get(f.url("/api/audit?after=100&limit=3"))
        .send()
        .await
        .unwrap();
    assert_eq!(audit.text().await.unwrap(), "after=100&limit=3");
    let mut events = f
        .web
        .get(f.url("/api/events"))
        .header("last-event-id", "8")
        .send()
        .await
        .unwrap();
    assert_eq!(events.headers()[CONTENT_TYPE], "text/event-stream");
    let frame = timeout(Duration::from_secs(2), events.chunk())
        .await
        .unwrap()
        .unwrap()
        .unwrap();
    assert_eq!(&frame[..], EVENT);
    let pdf = f
        .web
        .get(f.url("/api/runs/ab/pdf"))
        .header(ORIGIN, APP)
        .send()
        .await
        .unwrap();
    assert_eq!(pdf.headers()[CONTENT_TYPE], "application/pdf");
    assert_eq!(pdf.headers()[ARTIFACT_HASH], DIGEST);
    assert_eq!(
        pdf.headers()[ACCESS_CONTROL_EXPOSE_HEADERS],
        "X-Artifact-SHA256, Retry-After"
    );
    assert_eq!(&pdf.bytes().await.unwrap()[..], PDF);
    f.bridge.configure(&upstream().await).unwrap();
    assert!(
        timeout(Duration::from_secs(2), events.chunk())
            .await
            .unwrap()
            .unwrap()
            .is_none()
    );
}
