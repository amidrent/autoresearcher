import assert from 'node:assert/strict'
import { readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import test from 'node:test'
import { contrast as checkContrast } from './visual.mjs'
import katex from 'katex'
import { createElement } from 'react'
import { renderToStaticMarkup } from 'react-dom/server'
import { Client, isDesktop, RequestError, resizeDirections, windowCommand } from '../src/api.ts'
import { paperMacros, renderMath, statementBody } from '../src/math.ts'
import { layout, paths, scoped } from '../src/graph.ts'
import { adjacency, relationship } from '../src/model.ts'
import { landing, resolveSelection } from '../src/study.ts'
import { availability, confirmationKey, hintThreads, needsAttention, prerequisites, primaryActivity, referencedResults } from '../src/evidence.ts'
import { currentTarget, defaultIntent, delivery, draftGroup, draftKey, editDraft, failedDraft, hintContext, rebindDraft, sourceTarget, updateDrafts, verdictTarget } from '../src/drafts.ts'
import { markdownBlocks, texOutline } from '../src/outline.ts'
import { code, currentSource, excerpt, gaps, isStale, nodeEvidence, outcome, outcomeLabel, progress, related, restartMessage, reviewLabel, sourcePath, stageNumber, status, verified } from '../src/model.ts'
import { display, inlineParts, mathOptions, proxyBase, serverOrigin } from '../src/safety.ts'
import { accents, contrasts, defaults, planes, presets, readPreferences, tokens } from '../src/theme.ts'
import { hash, leak, pdfHash, pilotID, target, withPilot } from './pilot.mjs'

const limits = { ink: 90, muted: 60, soft: 45, accent: 60, semantic: 60, syntax: 60, gutter: 45, plain: 90, filled: 60 }

test('Dark and Light: UI and Lean syntax pass APCA for 180 curated combinations + 120 custom hex extremes', () => {
  assert.deepEqual(defaults, { preset: 'dark', surface_tone: 0, accent: 'neutral', contrast: 'standard', custom_themes: [] })
  const keys = [...planes,'rule','line','wire','ink','muted','soft','marker','accent','verified','running','warning','negative','invalid','hint',
    'syn-kw','syn-tactic','syn-type','syn-op','syn-num','syn-string','syn-comment','syn-ref','syn-hole']
  const dark = tokens(defaults), light = tokens({ ...defaults, preset: 'light' })
  assert.deepEqual(keys.map(k => dark[k]), [
    '#09090B','#0B0B0D','#0E0E10','#141416','#18181A','#1E1E20','#1B1B1D','#222224','#303032','#626264',
    '#ECECE8','#C1C1BE','#A2A2A5','#85858A','#D4D4CE','#92D2AE','#E8D59F','#EFB47C','#F2B1A6','#F0AFC0','#DCC5A7',
    '#EBB7A6','#9FD6BB','#C8D6B1','#E9D094','#F1C19A','#D8C8AF','#BDBDBA','#E3DED0','#FFB2A8',
  ])
  assert.deepEqual(keys.map(k => light[k]), [
    '#EEECE7','#F3F1EC','#F6F4EF','#FAF9F5','#F4F2EC','#EFECE5','#F0EDE7','#DEDAD1','#C6C2B9','#928E86',
    '#1E1B18','#4E5053','#66686B','#85817C','#2E2D2A','#236048','#64501D','#774607','#8B3D30','#892C46','#634538',
    '#873D35','#285C43','#485B29','#705218','#814316','#694C35','#626461','#38352D','#8B302A',
  ])
  assert.deepEqual(Object.keys(presets), ['dark','light'])
  for (const preset of ['orca-obsidian','graphite','high-contrast','warm-paper']) {
    const normalized = readPreferences({ preset, surface_tone: 0, accent: 'emerald', contrast: 'standard' })
    assert.deepEqual(normalized, { ...defaults, preset: preset === 'warm-paper' ? 'light' : 'dark' })
  }
  assert.deepEqual(accents, ['neutral','stone','ochre','slate','terracotta','sage'])
  const colors = [...accents, '#000000', '#ffffff', '#123AbC', '#AC7C30']
  let count = 0
  const minima = {}
  for (const preset of Object.keys(presets)) for (const accent of colors) for (const contrast of contrasts) {
    for (let surface_tone = -2; surface_tone <= 2; surface_tone++) {
      const palette = tokens({ preset, accent, contrast, surface_tone })
      count++
      assert.equal(palette['grid-dot'], preset === 'dark' ? 'rgba(255, 255, 255, 0.035)' : 'rgba(30, 27, 24, 0.045)')
      const scores = checkContrast(palette, preset)
      for (const [fg, minimum] of Object.entries(limits)) {
        assert(scores[fg] >= minimum, `${preset}, tone ${surface_tone}: ${fg} Lc ${scores[fg]}`)
        minima[fg] = Math.min(minima[fg] ?? Infinity, scores[fg])
      }
    }
  }
  assert.equal(count, 300)
  console.log('APCA minima across 300 themes', minima)
})

test('saturated custom accents stay legible for both text and filled actions at extreme tones', () => {
  for (const preset of Object.keys(presets)) for (const surface_tone of [-2, 2]) {
    for (const accent of ['#ff0000','#00ff00','#0000ff','#ff00ff','#00ffff','#ffff00']) {
      checkContrast(tokens({ ...defaults, preset, surface_tone, accent }), preset)
    }
  }
})

test('frameless main has only the required window permissions; native selectors and mint stay out', async () => {
  const config = JSON.parse(readFileSync('src-tauri/tauri.conf.json'))
  const caps = JSON.parse(readFileSync('src-tauri/capabilities/default.json'))
  assert.equal(config.app.windows.find(w => w.label === 'main').decorations, false)
  assert.deepEqual(caps.windows, ['main'])
  assert(caps.local && !caps.remote)
  const commands = ['minimize','toggle_maximize','close','is_maximized']
  assert.deepEqual(caps.permissions.filter(p => p.startsWith('core:')).sort(), [
    'core:window:allow-start-dragging', 'core:window:allow-start-resize-dragging',
    ...commands.map(k => `core:window:allow-${k.replaceAll('_', '-')}`),
  ].sort())
  assert(!isDesktop())
  const calls = []
  try {
    globalThis.window = { __TAURI_INTERNALS__: { invoke: async (command, payload) => calls.push([command, payload]) } }
    assert(isDesktop())
    for (const cmd of commands) await windowCommand(cmd)
    assert.deepEqual(calls, commands.map(cmd => [`plugin:window|${cmd}`, undefined]))
    assert.deepEqual(resizeDirections, ['North','South','East','West','NorthEast','NorthWest','SouthEast','SouthWest'])
    for (const direction of resizeDirections) {
      await windowCommand('start_resize_dragging', { value: direction })
      assert.deepEqual(calls.at(-1), ['plugin:window|start_resize_dragging', { value: direction }])
    }
  } finally { delete globalThis.window }
  const studio = readFileSync('src/Studio.tsx', 'utf8')
  assert.match(studio, /data-tauri-drag-region/)
  assert.doesNotMatch(studio, /SunMoon|label="Appearance"/)
  for (const name of readdirSync('src')) {
    const source = readFileSync(`src/${name}`, 'utf8')
    assert(!/<select\b/.test(source) && !/6ec89f/i.test(source), `Native select or retired accent in ${name}`)
  }
})

test('status names the blocker before any historical verification and never counts partial as passed', () => {
  const r = { integrity_ok: true, stages: ['complete','complete','complete','missing','missing','missing','missing'] }
  assert.equal(progress(r), 'Awaiting proof · Admitted')
  r.stages[3] = 'partial'
  assert.equal(progress(r), 'Proof incomplete')
  assert.equal(outcomeLabel(r, 3), 'Incomplete')
  assert.equal(status({ ...r, running: 'false' }), 'Incomplete')
  assert.equal(progress({ ...r, running: true }), 'Computation active')
  assert.equal(status({ ...r, running: true }), 'Running')
  assert.equal(outcomeLabel({ ...r, running: true }, 3), 'Incomplete')
  r.stages[3] = 'barrier'
  assert.equal(progress(r), 'Proof blocked')
  const exhausted = { ...r, meta: { status: 'budget_exhausted' }, files: {} }
  assert.equal(progress(exhausted), 'Budget exhausted')
  assert.equal(outcomeLabel(exhausted, 3), 'Budget exhausted')
  assert.equal(outcomeLabel({ ...exhausted, files: { '04_proof/BARRIER_REPORT.md': 'digest' } }, 3), 'Barrier')
  r.stages[1] = 'invalid'
  assert.match(progress({ ...r, integrity_ok: false }), /^Invalid at Novelty/)
})

test('approval is never inferred from artifact completeness, a recommendation or one reviewer', () => {
  const run = { stages: Array(7).fill('complete'), historical_complete: true, integrity_ok: true }
  for (const [referee_status, label] of [
    [undefined, 'Review recorded'], [{ approved: false, referee_verdict: 'APPROVE' }, 'Review recorded'],
    [{ approved: false, referee_verdict: 'READY_FOR_ARXIV' }, 'Referee recommends submission'],
    [{ approved: false, formalist_verdict: 'REJECT', referee_verdict: 'APPROVE' }, 'Rejected'],
    [{ approved: false, referee_verdict: 'REQUEST_CHANGES' }, 'Changes requested'],
    [{ approved: false, referee_verdict: 'NEEDS_MAJOR_REVISION' }, 'Major revision requested'],
    [{ approved: false, referee_verdict: 'NEEDS_MINOR_REVISION' }, 'Minor revision requested'],
    [{ approved: false, formalist_verdict: 'APPROVE', referee_verdict: 'APPROVE' }, 'Review recorded'],
    [{ approved: false, formalist_verdict: 'REJECT', referee_verdict: 'READY_FOR_ARXIV' }, 'Rejected'],
    [{ approved: false, formalist_verdict: 'APPROVE', referee_verdict: 'APPROVED_FOR_ARCHIVE' }, 'Review recorded'],
  ]) {
    const sample = { ...run, referee_status }
    assert.equal(outcome(sample, 6), 'review')
    assert.equal(outcomeLabel(sample, 6), label)
    assert.doesNotMatch(progress(sample), /Passed|Approved|7\/7/)
    assert.equal(status(sample), 'Review')
    assert.equal(needsAttention(sample, 7), true)
  }
  for (const [verdict, label] of [['READY_FOR_ARXIV','Referee recommends submission'], ['APPROVED_FOR_ARCHIVE','Approved for archive']]) {
    const sample = { ...run, referee_status: { approved: true, formalist_verdict: 'APPROVE', referee_verdict: verdict } }
    assert.equal(reviewLabel(sample.referee_status), label)
    assert.equal(outcome(sample, 6), 'approved')
    assert.equal(status(sample), 'Verified')
    assert.equal(needsAttention(sample, 7), false)
  }
  const approved = { ...run, referee_status: { approved: true } }
  assert.equal(outcomeLabel(approved, 6), 'Approved')
  approved.stages[6] = 'invalid'
  assert.equal(outcomeLabel(approved, 6), 'Integrity conflict')
})

test('proof gap counts require explicit evidence and restart warns before interruption', () => {
  for (const count of [null, undefined, -1]) assert.equal(gaps(count), '')
  assert.deepEqual([0,1,2].map(gaps), ['No proof gaps','1 proof gap','2 proof gaps'])
  for (const existing of [true,false]) {
    assert.match(restartMessage(true, existing), /^Restart will interrupt the active computation\..*child run.*admission/)
    assert.doesNotMatch(restartMessage(false, existing), /interrupt the active computation/)
  }
})

const mathHTML = (tex, block, macros) => renderMath(tex, block, macros,
  (source, options) => katex.renderToString(source, { ...options, output: 'html' }))

test('paper-local commands support balanced arguments, operators and safe unknown-symbol recovery', () => {
  const macros = paperMacros(String.raw`% \newcommand{\Unused}{oops}
    \newcommand{\Vec}[1]{\mathbf{#1}}
    \newcommand\Pair[2]{\langle \Vec{#1},#2\rangle}
    \renewcommand{\Vec}[1]{\widehat{\mathbf{#1}}}
    \DeclareMathOperator{\rank}{rank}
    \newcommand{\unsafe}{\href{javascript:alert(1)}{click}}
    \newcommand{\loopTest}{\loopTest}
    \begin{document}\newcommand{\TooLate}{oops}`)
  assert.equal(macros['\\Vec'], '\\widehat{\\mathbf{#1}}')
  assert.equal(macros['\\rank'], '\\operatorname{rank}')
  assert(!macros['\\Unused'] && !macros['\\TooLate'])
  const html = mathHTML('\\rank\\Pair{x}{y}+\\FooBar(\\rho_{E})', false, macros)
  assert.match(html, /FooBar/)
  assert.match(html, /ρ/)
  assert.doesNotMatch(html, /katex-error|\\/)
  assert.doesNotMatch(mathHTML('\\unsafe', false, macros), /<(?:img|a|script)\b/i)
  assert.throws(() => mathHTML('\\loopTest', false, macros), /Too many expansions/)
  assert.deepEqual([mathOptions.trust, mathOptions.strict, mathOptions.maxExpand], [false, false, 500])
})

test('Quasar GD Claim 1 (UnitPair) and Claim 3: live bound paper, no raw macros or KaTeX errors', () => withPilot(async ({ http, accounts }) => {
  assert.equal((await http.post('/api/auth/login', { data: accounts.owner })).status(), 200)
  const base = '/api/runs/2026-12-wave3a-quasar-gd'
  const run = await (await http.get(base)).json()
  const response = await http.get(`${base}/documents/paper.tex`)
  assert.equal(response.headers()['x-artifact-sha256'], run.files['06_paper/paper.tex'])
  const paper = await response.text(), macros = paperMacros(paper)
  assert.equal(macros['\\UnitPair'], '\\mathcal U')
  for (const [index, label, total, blocks] of [[0, 'thm:elementary', 4, 0], [2, 'thm:increasing', 8, 2]]) {
    const claim = run.claims[index]
    assert.equal(claim.tex_label, label)
    const raw = excerpt(paper, claim)
    if (index === 0) assert.match(raw, /\\UnitPair/)
    const parts = inlineParts(statementBody(raw))
    const math = parts.filter((_, i) => i % 2)
    assert.equal(math.length, total)
    assert.equal(math.filter(s => s.startsWith('$$')).length, blocks)
    const rendered = parts.map((s, i) => {
      if (!(i % 2)) return s
      const size = s.startsWith('$$') ? 2 : 1
      return mathHTML(s.slice(size, -size), size === 2, macros)
    }).join('')
    assert.doesNotMatch(rendered, /katex-error|\\|UnitPair/)
    assert.match(rendered, index === 0 ? /ρ/ : /μ/)
  }
}))

test('text and untrusted math cannot mount HTML, images, or active links', () => {
  const input = '<img src=x onerror="alert(1)"> **$x^2$** `a` <script>test()</script>'
  const parts = inlineParts(display(input))
  assert.equal(parts.join(''), input)
  assert.deepEqual(parts.filter((_, i) => i % 2), ['**$x^2$**','`a`'])
  const markup = renderToStaticMarkup(createElement('p', null, ...parts))
  assert.doesNotMatch(markup, /<(?:img|script)\b/i)
  assert.match(markup, /&lt;script&gt;/)
  assert.equal(mathOptions.trust, false)
  for (const tex of ['\\href{javascript:alert(1)}{x}', '\\includegraphics{https://invalid.example/p}', '\\htmlClass{malicious}{x}']) {
    const rendered = katex.renderToString(tex, mathOptions)
    assert.doesNotMatch(rendered, /<(?:img|a|script)\b|class="malicious"/i)
  }
  const samplePath = ['', 'home', 'example', 'data'].join('/')
  const privateText = `Herdr BB SSH cloud-hub cloud-worker hc-space ${samplePath} vm_host=private-machine`
  assert(leak.test(samplePath))
  assert.doesNotMatch(display(privateText), leak)
  assert.doesNotMatch(display(privateText), /private-machine|example\/data/)
  assert.equal(display('Lemma: a ∈ B, x ∈ \\mathbb{R}'), 'Lemma: a ∈ B, x ∈ \\mathbb{R}')
})

test('sign-in failures distinguish invalid credentials from retryable limits without reflecting raw errors', () => {
  assert.match(new RequestError(401, 'invalid_credentials').message, /Incorrect login or password/)
  assert.match(new RequestError(429, 'login_rate_limited', '287').message, /Too many.+287 s/)
  assert.match(new RequestError(503, 'auth_busy', '2').message, /busy.+2 s/)
  assert.doesNotMatch(new RequestError(500, 'private detail', 'not a duration').message, /private|duration/)
})

test('HTTP 409 preserves the server code without reflecting malformed or unknown errors', async t => {
  const client = new Client('', {}, assert.fail, assert.fail)
  const responses = ['stale_revision','idempotency_conflict','runs_readonly','integrity_conflict','unknown_code',undefined,null,42]
  let body
  t.mock.method(globalThis, 'fetch', async () => new Response(body, { status: 409 }))
  for (const value of responses) {
    body = JSON.stringify({ error: value })
    await assert.rejects(client.get('/runs'), error => {
      assert(error instanceof RequestError)
      assert.equal(error.status, 409)
      assert.equal(error.code, typeof value === 'string' ? value : '')
      assert.doesNotMatch(error.message, /unknown_code/)
      return true
    })
  }
  body = 'not JSON'
  await assert.rejects(client.get('/runs'), { status: 409, code: '' })
})

test('only a stale file revision enters source review; collisions rotate keys, uncertain retries keep them', () => {
  const file = { stage: 4, anchor: '04_proof/Solution/F.lean', revision_sha256: 'old' }
  const stage = { stage: 4, anchor: '', revision_sha256: '' }
  for (const target of [file, stage]) {
    const draft = { runId: 'run', intent: 'Hint', target, body: 'Try induction.', busy: true, idempotencyKey: 'pending' }
    for (const code of ['idempotency_conflict','runs_readonly','integrity_conflict','']) {
      const failed = failedDraft(draft, new RequestError(409, code))
      assert.equal(failed.busy, false)
      assert.equal(failed.body, draft.body)
      assert(!failed.conflict && failed.error)
      assert.doesNotMatch(failed.error, /Source changed/)
      assert.equal(failed.idempotencyKey, code === 'idempotency_conflict' ? undefined : 'pending')
      assert(!editDraft(failed, 'Edited').error)
    }
    assert.equal(failedDraft(draft, new Error()).idempotencyKey, 'pending')
    assert(!failedDraft(draft, { status: 409, code: 'stale_revision' }).conflict)
    const stale = failedDraft(draft, new RequestError(409, 'stale_revision'))
    if (target === file) {
      assert.equal(stale.conflict, 'source')
      assert.equal(editDraft(stale, 'Edited').conflict, 'source')
    } else {
      assert(!stale.conflict && stale.error)
      assert.doesNotMatch(stale.error, /Source changed/)
      assert(!editDraft(stale, 'Edited').error)
    }
  }
})

test('verdict conflicts require fresh, complete stage evidence and an explicit rebind', () => {
  const run = { stages: Array(7).fill('complete'), fingerprints: { 7: 'old' } }
  const draft = { runId: 'run', intent: 'Verdict', target: verdictTarget(run, 7), decision: 'approve', body: 'Checked' }
  run.fingerprints[7] = 'new'
  for (const code of ['stale_revision','integrity_conflict']) {
    const failed = failedDraft(draft, new RequestError(409, code))
    assert.equal(failed.conflict, 'verdict')
    assert.equal(editDraft(failed, 'Edited').conflict, 'verdict')
    assert.equal(failed.target.revision_sha256, 'old')
    const revised = rebindDraft(failed, currentTarget(run, {}, failed.target))
    assert(!revised.conflict && !revised.error)
    assert.equal(revised.target.revision_sha256, 'new')
    assert.equal(revised.decision, 'approve')
  }
  run.stages[6] = 'invalid'
  assert.equal(currentTarget(run, {}, draft.target), undefined)
})

test('desktop connections accept only a server origin and an isolated loopback capability', () => {
  assert.equal(serverOrigin('https://studio.example.org:444/'), 'https://studio.example.org:444')
  assert.equal(serverOrigin('http://127.0.0.1:1234'), 'http://127.0.0.1:1234')
  for (const raw of ['https://user@host','https://host/path','http://remote:8080','file:///tmp','https://example.org/?query']) {
    assert.throws(() => serverOrigin(raw))
  }
  const base = 'http://127.0.0.1:51234/p/' + 'a'.repeat(64)
  assert.equal(proxyBase({ base_url: base + '/' }), base)
  for (const raw of [base.slice(0,-1), base.replace('127.0.0.1','example.com'), base + '/api', base + '?q']) {
    assert.throws(() => proxyBase(raw))
  }
})

test('revision checks are path-specific, not just membership in a set of hashes', () => {
  const run = { files: { '06_paper/paper.tex': 'new', other: 'old' }, fingerprints: {}, integrity_issues: [] }
  const anchor = '06_paper/paper.tex#thm:values'
  assert(isStale(run, { anchor, revision_sha256: 'old' }))
  assert(!isStale(run, { anchor, revision_sha256: 'new' }))
  run.integrity_issues.push('06_paper/paper.tex')
  assert(isStale(run, { anchor, revision_sha256: 'new' }))
})

test('activity prioritizes integrity, barriers, failed verification, run-wide activity, partial evidence and latest outcome', () => {
  const run = { stages: Array(7).fill('complete'), running: false }
  assert.equal(primaryActivity(run), 7)
  run.stages[2] = 'partial'
  assert.equal(primaryActivity(run), 3)
  run.running = true
  assert.equal(primaryActivity(run), 0)
  run.audit = { status: 'failed' }
  assert.equal(primaryActivity(run), 5)
  run.stages[3] = 'barrier'
  assert.equal(primaryActivity(run), 4)
  run.stages[5] = 'invalid'
  assert.equal(primaryActivity(run), 6)
  for (const n of [3,4,5,6]) assert(needsAttention(run, n))
  const hints = ['queued','delivered','acknowledged'].map((status, i) => ({ hint_id: 'first', status,
    ...(!i && { context: { declaration_id: 'Solution.exactIff' }, body: 'An observation' }) }))
  const threads = hintThreads([...hints, { hint_id: 'second', status: 'queued' }])
  assert.equal(threads.length, 2)
  assert.equal(threads[1].last.status, 'acknowledged')
  assert.equal(threads[1].first.context.declaration_id, 'Solution.exactIff')
  assert.equal(threads[1].first.body, 'An observation')
})

test('only actual dependency paths are lit; omitted, unrelated, ambiguous and placeholder nodes are not inferred', () => {
  const [a,b,c,d,e] = ['a','b','c','d','e'].map((id, i) => ({ id, name: id, file: 'Solution/F.lean', kind: 'lemma', deps: i && i < 4 ? [String.fromCharCode(96 + i)] : [] }))
  e.has_sorry = true
  const nodes = [d,e,c,a,b]
  const trace = paths(adjacency(nodes), 'c')
  assert.deepEqual([...trace.ancestors], ['c','b','a'])
  assert.deepEqual([...trace.descendants], ['c','d'])
  assert.equal(trace.edge('a','b'), 'ancestor')
  assert.equal(trace.edge('b','c'), 'direct')
  assert.equal(trace.edge('c','d'), 'downstream')
  assert.equal(trace.edge('a','e'), 'unrelated')
  assert.equal(relationship(nodes, e.id, { lean_decl: d.id }), 'No indexed dependency path')
  assert.deepEqual(scoped(nodes, d, b, 'Path'), [d,c,b])
  assert.deepEqual(scoped(nodes, d, e, 'Path'), [e])
  assert.deepEqual(scoped(nodes, d, b, 'Sorry'), [e])
  assert.deepEqual(scoped(nodes, d, b, 'Partial'), [d,c,a,b])
  assert.deepEqual(referencedResults('`a` `b` `e` `a`', [...nodes, { ...b, id: 'S.b' }]), [a])
})

test('only confirmed computation defaults to hint delivery; read-only and paused runs never promise it', () => {
  assert.equal(defaultIntent({ running: true }), 'Hint')
  assert.equal(delivery({ running: true }, true), 'Delivered at the next proof boundary')
  for (const running of [false,undefined,'true',null]) {
    assert.equal(defaultIntent({ running }), 'Note')
    assert.match(delivery({ running }, true), /No active proof.*on this run, not on restarted children/)
  }
  assert.match(delivery({ running: true }, false), /read-only/)
})

test('session draft identities include run, intent, anchor and revision; a late response cannot steal another anchor', () => {
  const target = { stage: 4, anchor: '04_proof/Solution/F.lean#S.a', declaration_id: 'S.a', revision_sha256: 'A' }
  const draft = { runId: 'run', intent: 'Hint', body: 'An observation', target, idempotencyKey: 'pending' }
  const revised = rebindDraft(draft, { ...target, revision_sha256: 'B' })
  const another = rebindDraft(draft, { ...target, anchor: '04_proof/Solution/F.lean#S.b', declaration_id: 'S.b' })
  const drafts = [draft, revised, another, { ...draft, intent: 'Note' }, { ...draft, runId: 'child' }]
  assert.equal(new Set(drafts.map(draftKey)).size, 5)
  assert.equal(editDraft(draft, draft.body).idempotencyKey, 'pending')
  assert.equal(rebindDraft(draft, { ...target }).idempotencyKey, 'pending')
  for (const changed of [revised, another, editDraft(draft, ''), editDraft(draft, 'changed')]) assert(!changed.idempotencyKey)
  let book = { entries: new Map(), active: new Map() }
  for (const d of drafts) book = updateDrafts(book, { action: 'save', draft: d })
  book = updateDrafts(book, { action: 'settle', draft: { ...draft, error: 'uncertain' } })
  assert.equal(book.entries.get(draftKey(draft)).idempotencyKey, 'pending')
  assert.equal(book.active.get(draftGroup('run','Hint')), draftKey(another))
  book = updateDrafts(book, { action: 'clear', draft })
  assert.equal(book.entries.size, 4)
  assert.equal(book.active.get(draftGroup('run','Hint')), draftKey(another))
  assert.deepEqual(hintContext({ stage: 4, anchor: '', revision_sha256: '' }), { stage: 4 })
  assert.throws(() => hintContext({ ...target, revision_sha256: '' }), /Missing source revision/)
})

test('document outlines retain physical lines, ignore fenced Markdown and commented TeX, and preserve balanced titles', () => {
  const blocks = markdownBlocks('# Title\nParagraph\n## Next\n```lean\n# not a heading\n```\n\n## Last')
  assert.deepEqual(blocks.flatMap(b => b.heading ? [[b.start, b.heading.section]] : []), [[1,'Title'],[3,'Next'],[8,'Last']])
  assert.deepEqual(texOutline('% \\section{ignore}\n\\section{Main $x_{i}$}\\label{s}\n\\subsection*{Part}'), [
    { section: 'Main $x_{i}$', start: 2, level: 1 }, { section: 'Part', start: 3, level: 2 },
  ])
})

function checkGraph(run, lean) {
  const seen = new Set()
  for (const [file, source] of Object.entries(lean.sources)) {
    assert.equal(hash(source), run.files[sourcePath(file)])
    assert.equal(lean.file_digests[file], hash(source))
    assert.equal(currentSource(run, lean, file), hash(source))
  }
  for (const n of lean.nodes) {
    assert(!seen.has(n.id))
    const lines = excerpt(lean.sources[n.file], n).split('\n')
    assert(lines[0].includes(`${n.kind} ${n.name}`), n.id)
    assert(lines.at(-1).trim())
    for (const dep of n.deps) assert(seen.has(dep), `${dep} → ${n.id}`)
    seen.add(n.id)
  }
  for (const c of lean.claims) {
    assert(seen.has(c.lean_decl))
    assert.equal(c.audit_receipt_sha256, run.files['05_verify/audit-receipt.json'])
  }
}
function checkFirst(run, lean) {
  const nodes = lean.nodes
  assert.deepEqual(run.stages, Array(7).fill('complete'))
  assert.equal(run.audit.sorry_count, 0)
  assert.deepEqual([run.waves_used, run.guard_waves_completed, run.waves_display], [0,0,1])
  assert.equal(run.score.sum, 32)
  assert.equal(run.falsify.checked_points, 35)
  assert.equal(run.tables.tables.flatMap(t => t.cells).length, 149)
  assert.equal(run.tables.scalars.length, 9)
  assert.equal(run.files['06_paper/paper.pdf'], pdfHash)
  assert.equal(nodes.length, 20)
  assert.equal(nodes.filter(n => n.file === 'Solution/Main.lean').length, 11)
  assert.equal(nodes.flatMap(n => n.deps).length, 54)
  const exact = nodes.find(n => n.name === 'exactIff')
  assert.deepEqual([exact.start, exact.end], [150,159])
  assert(verified(run))
  assert.equal(nodeEvidence(run, lean, exact), 'Included in verified solution')
  assert.equal(nodeEvidence(run, lean, { ...exact, has_sorry: true }), 'Contains sorry')
  assert.equal(nodeEvidence(run, lean, nodes[0]), 'Frozen definition')
  for (const audit of [null, { ...run.audit, solution_files: [] }, { ...run.audit, comparator_pass: false }, { ...run.audit, sorry_count: null }]) {
    assert.equal(nodeEvidence({ ...run, audit }, lean, exact), 'Unverified source')
  }
  const stale = { ...lean, file_digests: { [exact.file]: 'old' } }
  assert.equal(currentSource(run, stale, exact.file), undefined)
  assert.equal(nodeEvidence(run, stale, exact), 'Unverified source')
  assert.equal(nodeEvidence(run, { ...lean, file_digests: undefined }, exact), 'Unverified source')
  assert.deepEqual(exact.deps, ['Challenge.vADR','Challenge.vNoisyOpt','Solution.strictGap','Solution.noiseFloor'])
  const goal = nodes.find(n => n.id === target)
  assert.deepEqual([goal.start, goal.end], [169,209])
  assert(goal.deps.includes(run.problem.challenge_decl))
  assert.deepEqual(run.claims.map(c => [c.tex_label,c.start,c.end]), [
    ['thm:values',135,151],['thm:transition',219,231],['thm:chambers',435,449],
  ])
  assert(run.claims.every(c => c.lean_decl === target))
  for (const n of nodes) assert.equal(related(nodes, run.claims, n.id).length, 3)
  assert.equal(related(nodes, run.claims, exact.id)[0].tex_label, 'thm:transition')
  assert.equal(relationship(nodes, goal.id, run.claims[0]), 'Directly proves')
  assert.equal(relationship(nodes, exact.id, run.claims[0]), 'Used by the proof of')
  assert.deepEqual(scoped(nodes, goal, exact, 'Path'), [exact,goal])
  const targetContext = sourceTarget(lean, exact.file, exact)
  assert.deepEqual(hintContext(targetContext), { stage: 4, anchor: '04_proof/Solution/Main.lean#Solution.exactIff',
    declaration_id: 'Solution.exactIff', revision_sha256: lean.file_digests[exact.file] })
  assert.deepEqual(currentTarget(run, lean, targetContext), targetContext)
  assert(!currentTarget(run, stale, targetContext))
  assert(!currentTarget(run, { ...lean, nodes: [] }, targetContext))
  assert(!currentTarget({ ...run, integrity_issues: [sourcePath(exact.file)] }, lean, targetContext))
  assert.equal(currentTarget(run, lean, verdictTarget(run, 6)).revision_sha256, run.fingerprints[6])
  const active = { ...run, running: true }
  const caps = { mode: 'local', stages: ['proof-run'] }
  const confirmation = state => confirmationKey(state, caps, 'proof-run', 'restart')
  assert.notEqual(confirmation(active), confirmation(run))
  assert.notEqual(confirmation(active), confirmation({ ...active, effective_budget: { max_waves: 1, max_wall_minutes: 1 } }))
  const policy = availability(active, caps, 'proof-run')
  assert(policy.existing && policy.start && !policy.restart && !policy.stop)
  const locked = availability(active, { mode: 'readonly', stages: [] }, 'proof-run')
  for (const key of ['start','stop','restart']) assert.match(locked[key], /Read-only/)
  const all = layout(nodes, goal, exact, 'All', false)
  assert.equal(all.vertices.length, 20)
  assert.equal(all.edges.length, 54)
  for (const narrow of [true,false]) for (const scope of ['Neighbors','Overview']) {
    const graph = layout(nodes, goal, exact, scope, narrow)
    assert(graph.vertices.some(v => v.node === exact))
    assert(graph.edges.every(e => e.to.node.deps.includes(e.from.node.id)))
    assert(graph.vertices.every(v => v.x >= v.width / 2 && v.x + v.width / 2 <= graph.width))
  }
}

test('live scanner: all pilot bindings, BSU T-1 20/54/3, Wave 1 and physical line oracles', () => withPilot(async ({ http, accounts, runs }) => {
  const login = await http.post('/api/auth/login', { data: accounts.owner })
  assert.equal(login.status(), 200)
  async function get(path) {
    const response = await http.get(`/api/runs${path}`)
    assert.equal(response.status(), 200)
    return response.json()
  }
  const list = (await get('')).runs
  assert.deepEqual(list.map(code), ['BSU T-1','BSU T-2','BSU T-3','Tuza 1981','Quasar GD'])
  assert.deepEqual(list.slice(0,4).map(stageNumber), [7,7,3,4])
  assert.deepEqual(list.filter(r => status(r) === 'Verified').map(code), ['BSU T-1','BSU T-2','Quasar GD'])
  for (const item of list) {
    const run = await get(`/${item.id}`)
    const index = await get(`/${item.id}/lean`)
    const history = await get(`/${item.id}/worklog`)
    assert(!leak.test(JSON.stringify([run,index,history])))
    assert(run.integrity_ok)
    assert.equal(run.stages[1] === 'complete', run.novelty?.verdict === 'NO_PRIOR_ART_FOUND')
    assert.equal(run.stages[2] === 'complete', Boolean(run.score?.verdict.startsWith('ADMIT') && run.falsify?.survived))
    assert.equal(run.stages[4] === 'complete', run.audit?.status === 'verified' && run.audit.comparator_pass && run.audit.leanchecker_pass && run.audit.sorry_count === 0)
    if (run.stages[3] === 'barrier') assert(run.files['04_proof/BARRIER_REPORT.md'] && !run.audit)
    if (run.stages[6] === 'complete') {
      assert(run.formalist && run.referee)
      assert.deepEqual(run.referee_status, item.referee_status)
      assert.equal(run.formalist.verdict, 'APPROVE')
      assert.equal(run.referee.verdict, 'READY_FOR_ARXIV')
      assert.equal(run.referee_status.approved, true)
      assert.equal(outcome(run, 6), 'approved')
      assert.equal(needsAttention(run, 7), false)
      assert.equal(reviewLabel(run.referee_status), 'Referee recommends submission')
    }
    const initial = landing(run)
    const { node } = resolveSelection(run, index, initial.selection)
    assert.equal(initial.selection.runId, run.id)
    if (verified(run)) {
      assert.equal(initial.view.tab, 'Lean')
      assert.equal(node.id, run.problem.target_decl)
      assert.equal(primaryActivity(run), 7)
      assert.equal(resolveSelection(run, index, { declarationId: 'missing' }).node.id, node.id)
      assert.equal(resolveSelection(run, index, { declarationId: index.nodes[0].id }).node.id, index.nodes[0].id)
    }
    if (code(run) === 'Tuza 1981') {
      assert.equal(initial.view.tab, 'Paper')
      assert.equal(initial.selection.document, 'BARRIER_REPORT.md')
      assert.equal(primaryActivity(run), 4)
      assert.equal(index.nodes.length, 216)
      const cited = referencedResults(history.find(e => e.kind === 'barrier').detail, index.nodes)
      assert.equal(cited[0].name, 'double_bound_four')
      assert(cited.some(n => n.name === 'reduction_to_unit'))
      const partial = layout(index.nodes, node, cited[0], 'Partial', false)
      assert(partial.vertices.length > 3 && partial.vertices.every(v => v.node.file.startsWith('Solution/')))
      assert(partial.edges.every(e => e.to.node.deps.includes(e.from.node.id)))
    }
    if (code(run) === 'BSU T-3') {
      assert.equal(node.id, run.problem.challenge_decl)
      assert.equal(primaryActivity(run), 3)
      assert.deepEqual(prerequisites(run).map(c => c.ready), [true,false,false,false])
      assert.equal(progress(run), 'Falsification receipt missing')
      assert.equal(outcomeLabel(run, 2), 'Incomplete')
      assert(!run.running)
    }
    if (run.stages[5] === 'complete') {
      assert(run.build && run.tables && run.claims.length)
      const pdf = await http.get(`/api/runs/${item.id}/pdf`)
      assert.equal(hash(await pdf.body()), run.files['06_paper/paper.pdf'])
      const tex = await (await http.get(`/api/runs/${item.id}/documents/paper.tex`)).text()
      for (const c of run.claims) assert(excerpt(tex, c).includes(`\\label{${c.tex_label}}`))
    }
    checkGraph(run, index)
    if (run.id === pilotID) checkFirst(run, index)
  }
  // A changed binding on the disposable copy must not appear as a valid link.
  const path = join(runs, pilotID, '06_paper/claim_map.json')
  const claims = JSON.parse(readFileSync(path, 'utf8'))
  for (const change of [{ audit_receipt_sha256: 'stale' }, { lean_decl: 'Solution.fake' }, { tex_label: 'missing' }]) {
    writeFileSync(path, JSON.stringify({ ...claims, claims: [{ ...claims.claims[0], ...change }] }))
    const invalid = await get(`/${pilotID}`)
    assert.equal(invalid.stages[5], 'invalid')
    assert.equal(invalid.claims.length, 0)
  }
}))
