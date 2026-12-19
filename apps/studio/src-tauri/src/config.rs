use crate::Result;
use axum::http::uri::Authority;
use reqwest::Url;
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use std::{
    fs,
    io::{self, Read},
    net::Ipv4Addr,
    path::Path,
};

const INVALID: &str = "Expected an HTTPS origin or http://127.0.0.1:<port>";

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ServerConfig {
    url: String,
}

impl ServerConfig {
    pub fn parse(raw: &str) -> Result<Self> {
        // Check the original authority before WHATWG parsing can erase a path,
        // empty userinfo, control characters or a non-canonical IPv4 spelling.
        let raw = raw.strip_suffix('/').unwrap_or(raw);
        let (scheme, host_port) = raw.split_once("://").ok_or(INVALID)?;
        if !matches!(scheme, "https" | "http")
            || host_port.contains(['/', '\\', '?', '#', '@', '%'])
            || host_port.ends_with(':')
        {
            return Err(INVALID);
        }
        let authority = host_port.parse::<Authority>().map_err(|_| INVALID)?;
        let url = Url::parse(raw).map_err(|_| INVALID)?;
        let host = url.host_str().ok_or(INVALID)?;
        if !valid_host(authority.host(), host) || url.port() == Some(0) {
            return Err(INVALID);
        }
        let mut origin = url.origin().ascii_serialization();
        if scheme == "http" {
            let port = authority.port_u16().ok_or(INVALID)?;
            if host != "127.0.0.1" {
                return Err(INVALID);
            }
            // Retain the explicit loopback port even for port 80.
            origin = format!("http://127.0.0.1:{port}");
        }
        Ok(Self { url: origin })
    }

    pub fn origin(&self) -> Url {
        Url::parse(&self.url).expect("validated Studio origin")
    }

    pub fn load(path: &Path) -> io::Result<Option<Self>> {
        // A malformed or obsolete file must lead to Server Connect, never an
        // implicit fallback server or an outbound request to an unchecked URL.
        Ok(load_json::<Self>(path, false)?.and_then(|c| Self::parse(&c.url).ok()))
    }

    pub fn save(&self, path: &Path) -> io::Result<()> {
        save_json(path, self)
    }

    pub fn load_cookie(&self, path: &Path) -> Option<SessionCookie> {
        let saved = load_json::<SessionFile>(path, true).ok()??;
        (saved.url == self.url && valid_cookie(saved.cookie.pair().1)).then_some(saved.cookie)
    }

    pub fn save_cookie(&self, path: &Path, cookie: SessionCookie) -> io::Result<()> {
        save_json(
            path,
            &SessionFile {
                url: self.url.clone(),
                cookie,
            },
        )
    }
}

#[derive(Deserialize, Serialize)]
struct SessionFile {
    url: String,
    #[serde(flatten)]
    cookie: SessionCookie,
}

// The Go server in internal/studio/rbac.go uses studio_session. Remember the
// wire spelling in the field name, never send a token under both names.
#[derive(Deserialize, Serialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum SessionCookie {
    Current { session_cookie: String },
    Studio { studio_session: String },
}

impl SessionCookie {
    pub fn parse(name: &str, value: &str) -> Option<Self> {
        if !valid_cookie(value) {
            return None;
        }
        match name {
            "ar_studio_session" => Some(Self::Current {
                session_cookie: value.into(),
            }),
            "studio_session" => Some(Self::Studio {
                studio_session: value.into(),
            }),
            _ => None,
        }
    }

    pub fn pair(&self) -> (&'static str, &str) {
        match self {
            Self::Current { session_cookie } => ("ar_studio_session", session_cookie),
            Self::Studio { studio_session } => ("studio_session", studio_session),
        }
    }
}

fn valid_cookie(value: &str) -> bool {
    // RFC 6265 cookie-octet: no whitespace, control bytes or delimiters.
    (1..=512).contains(&value.len())
        && value
            .bytes()
            .all(|b| b.is_ascii_graphic() && !matches!(b, b'"' | b',' | b';' | b'\\'))
}

pub fn remove_cookie(path: &Path) -> io::Result<()> {
    match fs::remove_file(path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        result => result,
    }
}

fn load_json<T: DeserializeOwned>(path: &Path, private: bool) -> io::Result<Option<T>> {
    let meta = match path.symlink_metadata() {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
        Ok(meta) if !meta.is_file() || meta.len() > 4096 => return Ok(None),
        Ok(meta) => meta,
    };
    let file = fs::File::open(path)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let opened = file.metadata()?;
        if opened.dev() != meta.dev()
            || opened.ino() != meta.ino()
            || (private && (opened.mode() & 0o077 != 0 || opened.nlink() != 1))
        {
            return Ok(None);
        }
    }
    #[cfg(not(unix))]
    let _ = (meta, private);
    let mut bytes = Vec::new();
    file.take(4097).read_to_end(&mut bytes)?;
    if bytes.len() > 4096 {
        return Ok(None);
    }
    Ok(serde_json::from_slice(&bytes).ok())
}

fn save_json(path: &Path, value: &impl Serialize) -> io::Result<()> {
    let dir = path.parent().ok_or(io::ErrorKind::InvalidInput)?;
    fs::create_dir_all(dir)?;
    let mut file = tempfile::NamedTempFile::new_in(dir)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        file.as_file()
            .set_permissions(fs::Permissions::from_mode(0o600))?;
    }
    serde_json::to_writer(&mut file, value)?;
    file.as_file().sync_all()?;
    file.persist(path)?;
    Ok(())
}

fn valid_host(raw: &str, parsed: &str) -> bool {
    if parsed.starts_with('[') {
        return raw.starts_with('['); // Url already validated the IPv6 literal.
    }
    if parsed.parse::<Ipv4Addr>().is_ok() {
        return raw == parsed;
    }
    raw.eq_ignore_ascii_case(parsed)
        && parsed.len() <= 253
        && parsed.split('.').all(|label| {
            (1..=63).contains(&label.len())
                && !label.starts_with('-')
                && !label.ends_with('-')
                && label
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'-')
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_origins_round_trip() {
        for (raw, canonical) in [
            ("https://STUDIO.example:443/", "https://studio.example"),
            ("https://host-2.local:65535", "https://host-2.local:65535"),
            ("https://[::1]:1234", "https://[::1]:1234"),
            ("https://127.0.0.1", "https://127.0.0.1"),
            ("http://127.0.0.1:18450", "http://127.0.0.1:18450"),
            ("http://127.0.0.1:80", "http://127.0.0.1:80"),
        ] {
            let config = ServerConfig::parse(raw).unwrap();
            assert_eq!(config.url, canonical);
            assert_eq!(config, ServerConfig::parse(canonical).unwrap());
        }
    }

    #[test]
    fn rejects_ambiguous_or_non_origin_inputs() {
        for raw in [
            "",
            "http://example.org:1234",
            "http://localhost:8443",
            "http://127.0.0.1",
            "http://127.1:18450",
            "https://127.1",
            "https://127.0.0.01",
            "https://2130706433",
            "http://127.0.0.2:7",
            "http://[::1]:123",
            "http://127.0.0.1:0",
            "https://host:0",
            "https://host:65536",
            "https://host:",
            "https://:443",
            "https://host:3:4",
            "http://0x7f000001:1",
            "http://%31%32%37.0.0.1:1",
            "https://@host",
            "https://user@host",
            concat!("https://", "user", ":", "pass", "@host"),
            "https://host?x",
            "https://host#x",
            "https://host?",
            "https://host#",
            "https://host/path",
            "https://host/.",
            "https://host/../",
            "https://host/foo/..",
            "https://host/%2e/",
            "https://host//",
            "https://host\\evil",
            "https:///host",
            "https://host\n",
            "https://host\t.evil",
            " https://host",
            "https://bad_host",
            "https://-host",
            "https://host-",
            "https://a..b",
            "https://host.",
            "file:///tmp",
        ] {
            assert!(ServerConfig::parse(raw).is_err(), "{raw:?}");
        }
    }

    #[test]
    fn private_atomic_url_only_config_and_revalidation() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("config/studio.json");
        assert_eq!(ServerConfig::load(&path).unwrap(), None);
        for raw in ["https://first", "https://second"] {
            let config = ServerConfig::parse(raw).unwrap();
            config.save(&path).unwrap();
            assert_eq!(ServerConfig::load(&path).unwrap(), Some(config));
            assert_eq!(
                fs::read_to_string(&path).unwrap(),
                format!(r#"{{"url":"{raw}"}}"#)
            );
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                assert_eq!(path.metadata().unwrap().permissions().mode() & 0o777, 0o600);
            }
        }
        for invalid in [
            "not json",
            r#"{"url":"http://remote"}"#,
            r#"{"url":"https://ok","other":1}"#,
        ] {
            fs::write(&path, invalid).unwrap();
            assert_eq!(ServerConfig::load(&path).unwrap(), None);
        }
    }
}
