fn main() {
    let commands = &["get_server_config", "set_server_config", "get_proxy_info"];
    tauri_build::try_build(
        tauri_build::Attributes::new()
            .app_manifest(tauri_build::AppManifest::new().commands(commands)),
    )
    .expect("build the Studio IPC allowlist");
}
