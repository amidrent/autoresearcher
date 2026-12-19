//! Opt-in packaged check. Only the bundled main document gets the fixed probe;
//! no test IPC, external scripts, certificate overrides or production config.
use crate::config::ServerConfig;
use serde::{Deserialize, Serialize};
use std::{
    io::{self, Read},
    path::Path,
};
use tauri::{App, Manager, WebviewWindowBuilder, Wry, webview::PageLoadEvent};

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Input {
    url: String,
    login: String,
    password: String,
    run_id: String,
    pdf_sha256: String,
    #[serde(default)]
    check_quasar: bool,
}

pub struct Probe {
    directory: tempfile::TempDir,
    input: Input,
}

impl Probe {
    pub fn from_args() -> io::Result<Option<Self>> {
        if std::env::args_os().nth(1).as_deref() != Some("--studio-smoke".as_ref()) {
            return Ok(None);
        }
        let input: Input = serde_json::from_reader(io::stdin().lock().take(8192))
            .map_err(|_| io::Error::other("Invalid smoke input"))?;
        ServerConfig::parse(&input.url).map_err(io::Error::other)?;
        Ok(Some(Self {
            directory: tempfile::tempdir()?,
            input,
        }))
    }

    pub fn directory(&self) -> &Path {
        self.directory.path()
    }

    pub fn run(self, window: WebviewWindowBuilder<'_, Wry, App>) -> tauri::Result<()> {
        let script = format!(
            "({})({})",
            include_str!("smoke.js"),
            serde_json::to_string(&self.input)?
        );
        let expected = ServerConfig::parse(&self.input.url).expect("checked smoke URL");
        let dir = self.directory;
        window
            .on_navigation(local_document)
            .on_page_load(move |view, page| {
                if page.event() == PageLoadEvent::Finished
                    && local_document(page.url())
                    && view.eval(&script).is_err()
                {
                    view.app_handle().exit(1);
                }
            })
            .on_document_title_changed(move |view, title| {
                // A normal window close (exit 0) is NOT a positive smoke receipt.
                if title == "studio-smoke:pass" {
                    let saved = ServerConfig::load(&dir.path().join("studio.json"));
                    let ok = matches!(saved, Ok(Some(config)) if config == expected)
                        && matches!(view.is_decorated(), Ok(false));
                    view.app_handle().exit(if ok { 42 } else { 1 });
                } else if let Some(stage) = title.strip_prefix("studio-smoke:fail:") {
                    let code = stage
                        .parse::<i32>()
                        .ok()
                        .filter(|n| (1..=20).contains(n))
                        .unwrap_or(1);
                    view.app_handle().exit(code);
                }
            })
            .build()?;
        Ok(())
    }
}

fn local_document(url: &tauri::Url) -> bool {
    matches!(
        (url.scheme(), url.host_str()),
        ("tauri", Some("localhost")) | ("http" | "https", Some("tauri.localhost"))
    ) && url.port().is_none()
        && matches!(url.path(), "" | "/" | "/index.html")
}
