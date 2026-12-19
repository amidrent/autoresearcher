import assert from 'node:assert/strict'
import { readFileSync, readdirSync } from 'node:fs'
import { APCAcontrast, sRGBtoY } from 'apca-w3'
import { leak } from './pilot.mjs'

const planes = ['well','rail','canvas','panel','surface','lift','hover']
const minimum = { ink: 90, muted: 60, soft: 45, accent: 60 }
const semantic = ['verified','running','warning','negative','invalid','hint']
const syntax = ['syn-kw','syn-tactic','syn-type','syn-op','syn-num','syn-string','syn-comment','syn-ref','syn-hole']
const tokenKeys = [...planes,'rule','line','wire','marker',...Object.keys(minimum),...semantic,...syntax,'code-selected','hole-bg']
const rgb = hex => hex.slice(1).match(/../g).map(s => parseInt(s, 16))
export const button = (page, name) => page.getByRole('button', { name, exact: true })
export const click = (page, name) => button(page, name).click()
export const tab = (page, name) => click(page.locator('.inspector-tabs'), name)
export function bundles() {
  const files = readdirSync('dist', { recursive: true }).filter(name => /\.(html|js|css|svg|md)$/.test(name))
  assert(files.includes('index.html') && files.some(name => name.endsWith('.js')))
  for (const name of files) {
    const body = readFileSync(`dist/${name}`, 'utf8')
    assert(!leak.test(body), `Runtime reference in ${name}`)
    assert(!/localStorage|TactileJig|studio-prototype|pilot\.json/.test(body), `Rehearsal code in ${name}`)
  }
}

export async function clean(page, label) {
  const issues = await page.evaluate(async pattern => {
    await document.fonts.ready
    await new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)))
    const errors = []
    if (new RegExp(pattern, 'i').test(document.documentElement.outerHTML)) errors.push('runtime leak')
    if (window.xssProbe || document.querySelector('img[onerror],script:not([src])')) errors.push('HTML injection')
    if (document.querySelector('.katex-error')) errors.push('KaTeX error')
    if (document.querySelector('select')) errors.push('native dropdown')
    if (document.querySelector('.window-controls, [data-tauri-drag-region]')) errors.push('desktop chrome in browser')
    if (document.querySelector('.mast [aria-label="Appearance"]')) errors.push('permanent appearance control')
    const ids = Array.from(document.querySelectorAll('[id]'), el => el.id)
    if (new Set(ids).size !== ids.length) errors.push('duplicate id')
    if (document.documentElement.scrollWidth > innerWidth) errors.push('horizontal page overflow')
    for (const el of document.querySelectorAll('html,body,.studio,.mast,.stage-rail,.stage-rail nav,.stage-detail,.stage-preview,.metrics,.workspace,.tools,.blueprint,.zoom,.node-popover,.sidebar,.desk,.inspector,.inspector > .bar,.inspector-tabs,.lean,.source,.source-tools,.source-scroll:has(.wrap),.ref-preview,.journal,.log-head,.events,.notes,.notes form,.verification,.reader,.outline,.paper-scroll,.dialog-body,dialog[open]')) {
      if (el.clientWidth && el.scrollWidth > el.clientWidth) errors.push(`${el.className || el.tagName} overflow: ${el.scrollWidth - el.clientWidth}`)
    }
    return errors
  }, leak.source)
  assert.deepEqual(issues, [], label)
}

export function contrast(tokens, preset) {
  const y = {}
  for (const key of tokenKeys) {
    assert.match(tokens[key], /^#[a-f\d]{6}$/i, key)
    y[key] = sRGBtoY(rgb(tokens[key]))
  }
  if (preset === 'dark') for (const key of [...planes, 'rule','line','wire']) {
    const [r,,b] = rgb(tokens[key])
    assert(Math.abs(b - r) <= 3, `Blue cast on ${key}`)
  }
  const scores = {}
  function check(group, foregrounds, backgrounds, limit) {
    for (const fg of foregrounds) for (const bg of backgrounds) {
      const lc = Math.abs(APCAcontrast(y[fg], y[bg]))
      assert(lc >= limit, `${preset}: ${fg} on ${bg} Lc ${lc} < ${limit}`)
      scores[group] = Math.min(scores[group] ?? Infinity, lc)
    }
  }
  for (const [fg, limit] of Object.entries(minimum)) check(fg, [fg], planes, limit)
  check('semantic', semantic, planes, 60)
  check('filled', ['well'], ['accent', 'ink'], 60)
  const backgrounds = ['well', 'panel', 'code-selected']
  check('plain', ['ink'], backgrounds, 90)
  check('gutter', ['soft'], backgrounds, 45)
  check('syntax', syntax, backgrounds, 60)
  check('syntax', ['syn-hole'], ['hole-bg'], 60)
  return Object.fromEntries(Object.entries(scores).map(([name, value]) => [name, Number(value.toFixed(2))]))
}
async function pixels(page, bytes) {
  return page.evaluate(async encoded => {
    const img = new Image()
    img.src = `data:image/png;base64,${encoded}`
    await img.decode()
    const ctx = new OffscreenCanvas(img.width, img.height).getContext('2d')
    ctx.drawImage(img, 0, 0)
    const data = ctx.getImageData(0, 0, img.width, img.height).data
    let n = 0
    for (let i = 0; i < data.length; i += 4) {
      const r = data[i], g = data[i + 1], b = data[i + 2]
      if (Math.max(r,g,b) - Math.min(r,g,b) > 35) n++
    }
    return n * 400 / data.length
  }, bytes.toString('base64'))
}
async function sidebar(page) {
  const rows = await page.locator('.run-row').evaluateAll(items => items.map(el => {
    const s = getComputedStyle(el)
    const dot = el.querySelector('.dot')?.getBoundingClientRect()
    const fraction = el.querySelector('.fraction')
    return {
      flat: ['borderLeftWidth','borderRightWidth','borderTopWidth','borderBottomWidth','borderRadius'].every(k => s[k] === '0px') && s.boxShadow === 'none',
      dots: el.querySelectorAll('.dot').length, size: [dot?.width, dot?.height], fraction: fraction?.textContent,
      font: getComputedStyle(fraction).fontFamily, align: getComputedStyle(fraction).textAlign,
      extra: el.querySelectorAll('svg,.segment,.run-progress,progress').length, children: el.children.length,
      height: el.offsetHeight, subtitle: el.querySelector('.run-caption > span').offsetHeight, evidence: fraction.title,
    }
  }))
  assert.equal(rows.length, 5)
  assert.deepEqual(await page.locator('.run-list summary').allTextContents(), ['Track 1','Track 4','Track 5'])
  assert.equal(await page.locator('.connection').innerText(), 'Connected')
  assert.equal(await page.locator('.sidebar .brand svg').evaluate(el => el.getBoundingClientRect().width), 20)
  assert.deepEqual(await page.locator('.sidebar .brand').evaluate(el => [getComputedStyle(el).fontSize, getComputedStyle(el).fontWeight]), ['14px','600'])
  for (const r of rows) {
    assert(r.flat && r.dots === 1 && r.extra === 0 && r.children === 3, 'Expected a flat dot, title and fraction only')
    assert.deepEqual(r.size, [6,6])
    assert.deepEqual([r.height, r.subtitle], [44,16])
    assert.match(r.evidence, /^Latest evidence: Stage 0[0-7] · [0-7] complete$/)
    assert.match(r.fraction, /^0[0-7]\/07$/)
    assert.match(r.font, /mono/i)
    assert.equal(r.align, 'right')
  }
  for (const stage of ['07/07','04/07','03/07']) assert(rows.some(r => r.fraction === stage))
}
async function inspector(page) {
  const tabs = page.locator('.inspector-tabs button')
  assert.deepEqual(await tabs.allTextContents(), ['Lean','Verify','Paper','Notes'])
  assert.equal(await tabs.locator('*').count(), 0)
  const active = page.locator('.inspector-tabs [aria-pressed=true]')
  assert.equal(await active.evaluate(el => getComputedStyle(el).borderBottomWidth), '1px')
  assert.equal(await active.evaluate(el => getComputedStyle(el).borderBottomStyle), 'solid')
}
export async function capture(page, label) {
  await clean(page, label)
  const bytes = await page.screenshot({ path: `.audit/${label}.png`, animations: 'disabled' })
  const accent = await pixels(page, bytes)
  assert(accent <= 5, `${label}: accent coverage ${accent}`)
  return Number(accent.toFixed(3))
}
export async function matrix(page, role, preset, report) {
  for (const [width,height] of [[1440,900],[1280,800],[390,844]]) {
    const label = `${role}-${preset}-${width}x${height}`
    await page.setViewportSize({ width, height })
    await page.locator('.vertex').first().waitFor()
    const accent = await capture(page, label)
    const result = await page.evaluate(keys => {
      const root = document.documentElement
      const style = getComputedStyle(root)
      const measure = sel => document.querySelector(sel)?.getBoundingClientRect()
      return {
        preset: root.dataset.preset, tokens: Object.fromEntries(keys.map(k => [k,style.getPropertyValue(`--${k}`).trim()])),
        title: document.querySelector('.run-name').innerText, metrics: document.querySelector('.metrics').innerText,
        bands: ['.mast','.stage-rail','.tools','.log-head'].map(sel => measure(sel).height),
        toolbarBottom: measure('.tools').bottom, tabsBottom: measure('.inspector > .bar')?.bottom,
        firstCode: measure('.line')?.top, left: measure('.sidebar')?.width, right: measure('.inspector')?.width,
        overflow: root.scrollWidth - innerWidth, grid: style.getPropertyValue('--grid-dot').trim(),
        connectors: [...document.querySelectorAll('.stage-rail nav button')].map(el => getComputedStyle(el, '::after').content),
        stagePositions: [...document.querySelectorAll('.stage-rail nav button')].map(el => el.getBoundingClientRect().top),
      }
    }, tokenKeys)
    assert.equal(result.preset, preset)
    assert.match(result.title, /BSU T-1/)
    assert.match(result.metrics, /Wave 1\b/)
    assert.match(result.metrics, /Kernel verified/)
    assert.match(result.metrics, /2 min used/)
    assert.equal(result.overflow, 0)
    assert(result.connectors.every(content => content === 'none'))
    assert.equal(result.grid, preset === 'dark' ? 'rgba(255, 255, 255, 0.035)' : 'rgba(30, 27, 24, 0.045)')
    assert.equal(result.tokens.accent, preset === 'dark' ? '#D4D4CE' : '#2E2D2A')
    assert.deepEqual(planes.slice(0, 4).map(key => result.tokens[key]), preset === 'dark'
      ? ['#09090B', '#0B0B0D', '#0E0E10', '#141416'] : ['#EEECE7', '#F3F1EC', '#F6F4EF', '#FAF9F5'])
    assert.doesNotMatch(result.metrics, /0 waves|Wave 0|— sorry|Wave —/)
    assert.equal(result.bands[0], 48)
    assert.equal(await page.locator('.map-foot,.node-status,.map-options,.tools h2').count(), 0)
    assert.equal(await page.locator('.tools [role="combobox"]').innerText(), 'Key steps')
    assert.equal(await page.locator('.tools .modes button').count(), 3)
    assert.equal(await page.locator('.zoom').evaluate(el => getComputedStyle(el).position), 'absolute')
    assert.equal(await page.locator('.mast .run-name').count(), 1)
    assert.match(await page.locator('.mast kbd').textContent(), /Ctrl K|⌘K/)
    const chrome = result.bands.reduce((total, h) => total + h, 0)
    assert.equal(result.stagePositions.length, 7)
    assert.equal(new Set(result.stagePositions).size, 1)
    const lc = contrast(result.tokens, preset)
    if (width === 390) {
      await click(page, 'Open sidebar')
      await sidebar(page)
      await clean(page, `${label}-sidebar`)
      await click(page, 'Collapse sidebar')
      await click(page, 'Open inspector')
      await inspector(page)
      await clean(page, `${label}-inspector`)
      await click(page, 'Collapse inspector')
    } else {
      assert.deepEqual([result.left,result.right], [240,380])
      assert.deepEqual(result.bands, [48,36,36,28])
      assert(chrome <= 155, `Permanent chrome: ${chrome}px`)
      assert.equal(result.toolbarBottom, result.tabsBottom)
      const shapes = await page.evaluate(() => ['definition', 'theorem', 'target'].map(kind => {
        const vertex = document.querySelector(`.vertex.${kind}`)
        const mark = vertex.querySelector('.status-mark')
        return { height: vertex.querySelector('rect').getBoundingClientRect().height, viewport: mark.getAttribute('width'), ink: mark.getBoundingClientRect().width }
      }))
      assert.deepEqual(shapes.map(s => s.height), [30,32,42])
      // Nested SVG bounds measure the glyph ink, not the entire viewBox.
      assert(shapes.every(s => s.viewport === '14' && s.ink > 8 && s.ink <= 14))
      assert(result.firstCode <= 170, `First Lean line starts at ${result.firstCode}px`)
      assert.match(result.metrics, /Next limit: 180 min/)
      if (width === 1440) assert.match(result.metrics, /No proof gaps/)
      await sidebar(page)
      await inspector(page)
    }
    report.push({ label, accent, lc, chrome, firstCode: result.firstCode, overflow: result.overflow })
    console.log(`${label}: ${chrome}px chrome, accent ${accent}%, APCA ${lc.ink}/${lc.muted}/${lc.soft} · accent ${lc.accent} · syntax ${lc.syntax} · semantic ${lc.semantic}`)
  }
  await page.setViewportSize({ width: 1440, height: 900 })
}
