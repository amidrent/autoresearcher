#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

mod bridge;
mod config;
mod smoke;

use bridge::{Bridge, ProxyInfo};
use config::ServerConfig;
use tauri::{Manager, State};

type Result<T> = std::result::Result<T, &'static str>;

#[tauri::command]
fn get_server_config(state: State<'_, Bridge>) -> Result<Option<ServerConfig>> {
    state.config()
}

#[tauri::command]
fn set_server_config(url: String, state: State<'_, Bridge>) -> Result<()> {
    state.configure(&url)
}

#[tauri::command]
fn get_proxy_info(state: State<'_, Bridge>) -> Result<ProxyInfo> {
    state.proxy_info()
}

fn main() {
    tauri::Builder::default()
        .invoke_system(include_str!("ipc.js"))
        .invoke_handler(tauri::generate_handler![
            get_server_config,
            set_server_config,
            get_proxy_info
        ])
        .setup(|app| {
            let probe = smoke::Probe::from_args()?;
            let directory = match &probe {
                Some(probe) => probe.directory().to_owned(),
                None => app.path().app_config_dir()?,
            };
            let bridge = tauri::async_runtime::block_on(Bridge::bind(directory))?;
            app.manage(bridge);
            let window =
                tauri::WebviewWindowBuilder::from_config(app, &app.config().app.windows[0])?;
            match probe {
                Some(probe) => probe.run(window)?,
                None => {
                    window.build()?;
                }
            }
            Ok(())
        })
        .run(tauri::generate_context!())
        .expect("run Research Studio");
}
