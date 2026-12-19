async ({ url, login, password, run_id, pdf_sha256, check_quasar }) => {
  let stage = 1
  const fail = () => { document.title = `studio-smoke:fail:${stage}` }
  const timer = setTimeout(fail, 45000)
  const check = ok => { if (!ok) throw new Error('Check failed') }
  async function wait(selector) {
    while (!document.querySelector(selector)) await new Promise(resolve => setTimeout(resolve, 50))
    return document.querySelector(selector)
  }
  try {
    // Exercise the same Server Connect and Sign In forms as a normal launch.
    const server = await wait('input[name=url]')
    const { invoke } = window.__TAURI_INTERNALS__
    const hit = el => {
      const { x, y, width, height } = el.getBoundingClientRect()
      return el.contains(document.elementFromPoint(x + width / 2, y + height / 2))
    }
    const checkChrome = () => {
      const header = document.querySelector('header.mast[data-tauri-drag-region]')
      check(header?.lastElementChild.matches('.window-controls'))
      const buttons = [...header.querySelectorAll('.window-controls button')]
      check(buttons.length === 3 && buttons.every(hit))
      const edges = [...document.querySelectorAll('.window-edge')]
      check(edges.length === (header.querySelector('[aria-label="Restore"]') ? 0 : 8))
      for (const edge of edges) {
        const direction = edge.dataset.direction.replace(/[a-z]/g, '').toLowerCase()
        const { width, height } = edge.getBoundingClientRect()
        check(hit(edge) && getComputedStyle(edge).cursor === `${direction}-resize`)
        check(direction.length === 2 ? width === 10 && height === 10 : Math.min(width, height) === 5)
      }
      check(header.querySelector('button[aria-label="Minimize"]') && header.querySelector('button[aria-label="Close window"]'))
      check(!document.querySelector('button[data-tauri-drag-region],input[data-tauri-drag-region],select,.mast [aria-label="Appearance"]'))
    }
    checkChrome()
    check(typeof await invoke('plugin:window|is_maximized') === 'boolean')
    server.value = new URL(url).origin + '/./'
    server.form.requestSubmit()
    await wait('form [role=alert]')
    check(await invoke('get_server_config') === null)
    server.value = url
    server.form.requestSubmit()
    stage = 2
    const user = await wait('input[name=login]')
    check((await invoke('get_server_config')).url === new URL(url).origin)
    const { base_url } = await invoke('get_proxy_info')
    check(/^http:\/\/127\.0\.0\.1:\d+\/p\/[a-f0-9]{64}$/.test(base_url))
    const api = (path, init) => fetch(base_url + '/api' + path, {
      credentials: 'omit', redirect: 'error', cache: 'no-store', ...init,
    })
    stage = 3
    user.value = login
    document.querySelector('input[name=password]').value = password
    user.form.requestSubmit()
    await wait('button[aria-label="Run controls"]')
    checkChrome()
    check(hit(document.querySelector('h1[data-tauri-drag-region="true"]')))
    check(hit(document.querySelector('.sidebar > .bar[data-tauri-drag-region="true"] .brand[data-tauri-drag-region="true"]')))
    check(!/^owner\s*owner$/i.test(document.querySelector('.account').textContent))
    const toggle = document.querySelector('.window-controls [aria-label="Maximize"], .window-controls [aria-label="Restore"]')
    toggle.click()
    await new Promise(resolve => setTimeout(resolve, 250))
    checkChrome()
    check(!document.querySelector('.window-controls [role=alert]'))
    toggle.click()
    document.querySelector('button[aria-label="Settings"]').click()
    const tabs = await wait('.settings-tabs')
    check([...tabs.children].some(t => t.textContent === 'Server'))
    const contrast = await wait('[role=combobox][aria-label="Contrast"]')
    contrast.click()
    await wait('[role=listbox] [role=option]')
    check(!document.querySelector('select'))
    document.querySelector('dialog [aria-label="Close"]').click()
    const me = await (await api('/auth/me')).json()
    check(me.user.role === 'owner' && me.user.login === login && me.csrf_token)
    stage = 4
    const preferences = '/me/preferences'
    const body = JSON.stringify(await (await api(preferences)).json())
    const headers = { 'Content-Type': 'application/json' }
    const denied = await api(preferences, { method: 'PUT', headers, body })
    check(denied.status === 403 && (await denied.json()).error === 'csrf_denied')
    headers['X-CSRF-Token'] = me.csrf_token
    stage = 5
    const stream = new EventSource(base_url + '/api/events')
    await new Promise((resolve, reject) => {
      stream.onerror = reject
      stream.onopen = resolve
    })
    const event = new Promise((resolve, reject) => {
      stream.onerror = reject
      stream.onmessage = e => { if (JSON.parse(e.data).type === 'audit') resolve() }
    })
    stage = 6
    check((await api(preferences, { method: 'PUT', headers, body })).status === 200)
    stage = 7
    await event
    stream.close()
    stage = 8
    const pdf = await api(`/runs/${encodeURIComponent(run_id)}/pdf`)
    check(pdf.ok && pdf.headers.get('Content-Type') === 'application/pdf')
    check(pdf.headers.get('X-Artifact-SHA256') === pdf_sha256)
    const data = await pdf.arrayBuffer()
    check(new TextDecoder().decode(data.slice(0, 5)) === '%PDF-')
    stage = 9
    const hash = await crypto.subtle.digest('SHA-256', data)
    check(Array.from(new Uint8Array(hash), b => b.toString(16).padStart(2, '0')).join('') === pdf_sha256)
    if (check_quasar) {
      // The local pilot contains Quasar GD. CI staging only requires BSU T-1.
      stage = 11
      async function pickClaim(number, total) {
        const picker = '[role=combobox][aria-label="Claim"]'
        ;(await wait(picker)).click()
        const menu = await wait('[role=listbox][aria-label="Claim"]')
        const options = menu.querySelectorAll('[role=option]')
        check(options.length === total)
        options[number - 1].click()
        await wait(`${picker}[aria-expanded="false"]`)
        check(document.querySelector('.claim-nav span:not(.grow)')?.textContent === `${number} of ${total}`)
      }
      // The bound pilot maps contain three claims for BSU T-1 and four for Quasar GD.
      check(document.querySelector('.run-row[aria-current="true"]')?.title.startsWith(run_id))
      ;(await wait('.inspector-tabs button:nth-child(2)')).click()
      for (const number of [1, 3]) await pickClaim(number, 3)
      const row = [...document.querySelectorAll('.run-row')].find(item => item.querySelector('strong')?.textContent === 'Quasar GD')
      row.click()
      await wait('.run-row[aria-current="true"][title*="quasar-gd"]')
      ;(await wait('.inspector-tabs button:nth-child(2)')).click()
      for (const [number, count] of [[1, 4], [3, 8]]) {
        stage = number === 1 ? 11 : 12
        await pickClaim(number, 4)
        await wait('.statement .katex')
        const box = document.querySelector('.statement')
        check(box.querySelectorAll('.katex').length === count && !box.querySelector('.math-fallback,.katex-error'))
        check(box.querySelectorAll('.katex-display').length === (number === 1 ? 0 : 2))
        check(!/\\|UnitPair/.test(box.textContent))
      }
      await document.fonts.ready
      const box = document.querySelector('.statement')
      const displays = box.querySelectorAll('.katex-display')
      check(displays.length === 2 && box.scrollWidth <= box.clientWidth + 1)
      for (const display of displays) {
        const rect = display.getBoundingClientRect(), ink = display.querySelector('.katex-html')
        check(ink.getBoundingClientRect().left >= rect.left - 1 && getComputedStyle(display).overflowX === 'auto')
        display.scrollLeft = display.scrollWidth
        check(ink.getBoundingClientRect().right <= rect.right + 1)
      }
    }
    stage = 10
    check((await api('/auth/logout', { method: 'POST', headers, body: '{}' })).status === 204)
    check((await api('/auth/me')).status === 401)
    document.title = 'studio-smoke:pass'
  } catch {
    fail()
  } finally {
    clearTimeout(timer)
  }
}
