// JSON commands only. Go directly through Wry instead of Tauri's fetch-first
// transport: the latter requires an extra ipc: origin in connect-src.
(() => {
  const key = __INVOKE_KEY__
  const send = window.ipc.postMessage.bind(window.ipc)
  const encode = JSON.stringify.bind(JSON)
  Object.defineProperty(window.__TAURI_INTERNALS__, 'postMessage', {
    value: ({ cmd, callback, error, payload }) => {
      // ServerConnect sends new URL(raw).origin. Preserve the submitted spelling
      // for Rust to reject dot segments and IPv4 aliases erased by the browser.
      if (cmd === 'set_server_config') {
        const field = document.querySelector('input[name=url][type=url]')
        if (field?.validity.valid && new URL(field.value).origin === payload.url) {
          payload = { url: field.value }
        }
      }
      send(encode({
        cmd, callback, error, payload: payload ?? {},
        options: { customProtocolIpcBlocked: true }, __TAURI_INVOKE_KEY__: key,
      }))
    },
  })
})()
