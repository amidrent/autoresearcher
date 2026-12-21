import { Fragment, useEffect, useLayoutEffect, useRef, useState, type CSSProperties, type ReactNode, type RefObject } from 'react'
import { Check, Copy, MessageSquarePlus, WrapText } from 'lucide-react'
import { consumers, currentSource, excerpt, formatMetric, nodeEvidence, warningDeclaration, type Declaration } from './model'
import { defaultIntent, sourceTarget } from './drafts'
import { useReadingPosition, useStudy } from './study'
import { display } from './safety'
import { Icon, Pending, Select } from './ui'

const keywords = /^(?:def|theorem|lemma|private|protected|noncomputable|abbrev|structure|class|namespace|open|end|import|variable|where|by|have|let|fun|match|with|if|then|else|in|do|show|from|calc|instance|section)$/
const tactics = /^(?:exact|intro|rintro|apply|refine|rw|simp|simpa|only|linarith|nlinarith|ring|field_simp|omega|positivity|by_contra|by_cases|constructor|obtain|rcases|unfold|change|ext|norm_num|aesop|trivial|rfl|decide|cases|induction)$/
const types = /^(?:ℕ|ℝ|ℤ|ℚ|ℂ|Prop|Type|Sort|Set|Matrix|Fin|Bool|Nat|Real|Int|List|Option|Monotone|Convex|Continuous)$/u
const operators = /^(?:⁻¹|:=|[∀∃→↔∧∨¬≤≥≠∈∉⊆⊂∪∩∑∏ᵀ⊢⟨⟩+\-*/=<>^∣×])$/u

function identifier(text: string) {
  if (!text.includes('_')) return text
  return text.split(/(?<=_)/).map((part, i) => <Fragment key={i}>{i > 0 && <wbr />}{part}</Fragment>)
}
function tokenKind(text: string) {
  if (text === '/-' || text.startsWith('--')) return 'syn-comment'
  if (text === '"') return 'syn-string'
  if (text === 'sorry' || text === 'admit') return 'syn-hole'
  if (/^\d/.test(text)) return 'syn-num'
  if (keywords.test(text)) return 'syn-kw'
  if (tactics.test(text)) return 'syn-tactic'
  if (types.test(text)) return 'syn-type'
  return operators.test(text) ? 'syn-op' : ''
}

// Indentation is layout only. Tab stops are two columns, matching the CSS tab-size.
function continuation(line: string) {
  let columns = 0
  for (const char of line) {
    if (char === ' ') columns++
    else if (char === '\t') columns += 2 - columns % 2
    else break
  }
  return { '--indent': `${columns + 2}ch` } as CSSProperties
}
function syntax(source: string, nodes: Declaration[], active: Declaration | undefined, jump: (id: string) => void) {
  // Only link unambiguous short names. A qualified reference can still point
  // from a Solution theorem to the identically named Challenge definition.
  const refs = new Map<string, string | undefined>()
  for (const n of nodes) refs.set(n.name, refs.has(n.name) ? undefined : n.id)
  for (const n of nodes) refs.set(n.id, n.id)
  if (active) { refs.delete(active.name); refs.delete(active.id) }

  // Keep Lean's nested block comments and strings opaque across physical lines.
  // ᵀ is a Unicode letter but acts as a postfix operator, even in Aᵀ.
  const tokens = /--.*|\/-|"|:=|⁻¹|ᵀ|\d+(?:\.\d+)?|(?:(?!ᵀ)[\p{L}\p{M}\p{N}_']|\.(?=[\p{L}_]))+|\S/gu
  const block = /\/-|-\//g
  const string = /\\.|"/g
  let depth = 0, quoted = false
  return display(source).split('\n').map(line => {
    const parts: ReactNode[] = []
    let at = 0
    while (at < line.length) {
      const scan = depth ? block : quoted ? string : tokens
      scan.lastIndex = at
      const match = scan.exec(line)
      const text = match?.[0]
      const end = match ? scan.lastIndex : line.length
      if (depth || quoted) {
        parts.push(<span key={at} className={depth ? 'syn-comment' : 'syn-string'}>{line.slice(at, end)}</span>)
        if (text === '"') quoted = false
        if (text === '/-') depth++
        if (text === '-/') depth--
      } else if (match && text) {
        if (at < match.index) parts.push(line.slice(at, match.index))
        if (text === '/-') depth++
        if (text === '"') quoted = true
        const target = refs.get(text)
        const kind = tokenKind(text)
        if (target && !kind) parts.push(<button className="lean-ref" data-target={display(target)} key={at} onClick={() => jump(target)}>{identifier(text)}</button>)
        else parts.push(kind ? <span className={kind} key={at}>{text}</span> : identifier(text))
      } else parts.push(line.slice(at))
      at = end
    }
    return { parts, indent: continuation(line) }
  })
}

function Breadcrumb({ file, node }: { file: string; node?: Declaration }) {
  const { lean, jump, inspect } = useStudy()
  const options = lean.nodes.map(n => ({ value: n.id, label: display(`${n.file.split('/').at(-1)} › ${n.name}`),
    badge: display(n.kind), detail: display(`${n.file} · ${n.id} · Lines ${n.start}–${n.end}`) }))
  const indexed = new Set(lean.nodes.map(n => n.file))
  for (const path of Object.keys(lean.sources)) if (!indexed.has(path)) {
    options.push({ value: `file:${path}`, label: display(path), badge: 'File', detail: 'No indexed declarations' })
  }
  return <Select searchable label="Declaration" value={node?.id ?? `file:${file}`} options={options}
    title={display(node ? `${file} › ${node.id} · Lines ${node.start}–${node.end}` : file)}
    onChange={value => value.startsWith('file:') ? inspect({ file: value.slice(5), anchor: undefined }) : jump(value)} />
}
function Dependencies({ node }: { node: Declaration }) {
  const { run, lean, jump, selectClaim, claim } = useStudy()
  const target = run.problem?.target_decl
  const reached = consumers(lean.nodes, node.id)
  const linked = claim && reached.has(claim.lean_decl)
  const proves = linked && node.id === claim.lean_decl && nodeEvidence(run, lean, node) === 'Included in verified solution'
  const warnings = currentSource(run, lean, node.file)
    ? run.falsify_warnings?.filter(w => warningDeclaration(lean, w)?.id === node.id) : undefined
  return <div className="dependencies">
    {warnings?.map((w, i) => <details key={`${w.warning_id}:${i}`}>
      <summary className="warn">SOFT_WARNING · {display(w.defect_class)} · normalized margin {formatMetric(w.normalized_margin)}</summary>
      <div>{display(w.branch_id)} · revision {w.node_revision} · advisory only</div>
      {w.detail && <p>{display(w.detail)}</p>}
    </details>)}
    {target && node.id !== target && reached.has(target) &&
      <button className="link" title={display(target)} onClick={() => jump(target)}>Used by main theorem →</button>}
    {linked && <button className="link linked-claim" onClick={() => selectClaim(claim)}>
      {proves ? 'Proves' : node.id === claim.lean_decl ? 'Mapped claim' : 'Supports'}: {display(claim.title)} →
    </button>}
    {node.deps.length > 0 && <details><summary>Uses {node.deps.length} declaration{node.deps.length === 1 ? '' : 's'}</summary>
      {node.deps.map(id => <button key={id} className="link" onClick={() => jump(id)}>{display(id)}</button>)}
    </details>}
  </div>
}

function useSourceLayout(viewport: RefObject<HTMLDivElement | null>) {
  const [narrow, setNarrow] = useState(true)
  useLayoutEffect(() => {
    const el = viewport.current!
    const inspector = el.closest<HTMLElement>('.inspector')!
    const measure = () => {
      if (!inspector.classList.contains('focused')) setNarrow(inspector.getBoundingClientRect().width < 520)
      el.parentElement!.classList.toggle('more-code', el.scrollWidth > el.clientWidth + el.scrollLeft + 1)
    }
    const observer = new ResizeObserver(measure)
    observer.observe(inspector)
    observer.observe(el.firstElementChild!)
    el.addEventListener('scroll', measure, { passive: true })
    measure()
    return () => { observer.disconnect(); el.removeEventListener('scroll', measure) }
  }, [viewport])
  return narrow
}

function useReferencePreview(id?: string) {
  const { lean, preview, setPreview } = useStudy()
  const [at, place] = useState({ left: 0, top: 0 })
  const timeout = useRef<number>(undefined)
  function clear() {
    window.clearTimeout(timeout.current)
    setPreview('')
  }
  useEffect(() => clear, [id])
  function start(target: EventTarget) {
    if (!(target instanceof Element)) return
    const ref = target.closest<HTMLElement>('.lean-ref')
    const next = ref?.dataset.target
    if (!ref || !next) return
    clear()
    timeout.current = window.setTimeout(() => {
      if (!ref.isConnected) return
      const rect = ref.getBoundingClientRect()
      place({ left: Math.max(8, Math.min(rect.left, innerWidth - 354)), top: rect.bottom + 128 < innerHeight ? rect.bottom + 6 : rect.top - 125 })
      setPreview(next)
    }, 300)
  }
  const n = lean.nodes.find(n => n.id === preview)
  const tooltip = n && <div role="tooltip" className="ref-preview" style={at}>
    <strong>{display(n.file)}:{n.start}</strong>
    <pre>{display(excerpt(lean.sources[n.file], n).split('\n').slice(0, 3).join('\n'))}</pre>
  </div>
  return { start, clear, tooltip }
}
function Source({ node, file }: { node?: Declaration; file: string }) {
  const { run, lean, compose, jump, view, inspect, focus, positions, refresh } = useStudy()
  const full = !node || view.fullFile === file
  const first = useRef<HTMLDivElement>(null)
  const viewport = useReadingPosition('Lean', true, full ? first : undefined, file)
  const narrow = useSourceLayout(viewport)
  const wrap = view.wrap ?? (narrow && !focus)
  const preview = useReferencePreview(node?.id)
  const [copied, copiedText] = useState('')
  const revision = currentSource(run, lean, file)
  const source = lean.sources[file]
  const selection = node && !full
  const visible = selection ? excerpt(source, node) : source
  function showFull(value: string) {
    positions.delete('Lean')
    positions.delete('Lean:focus')
    inspect({ fullFile: value === 'file' ? file : undefined })
  }
  async function copy(text: string) {
    try { await navigator.clipboard.writeText(display(text)); copiedText('Copied') } catch { copiedText('Select text to copy') }
    window.setTimeout(() => copiedText(''), 1600)
  }
  return <div className="lean">
    <div className="source-tools row">
      <Breadcrumb node={node} file={file} />
      {node && <Select label="Source range" title={full ? 'Full file' : 'Excerpt'} value={full ? 'file' : 'excerpt'}
        onChange={value => value === 'location' ? copy(`${file}:${node.start}–${node.end}`) : showFull(value)}
        options={[{ value: 'excerpt', label: 'Excerpt' }, { value: 'file', label: 'Full file' }, { value: 'location', label: 'Copy location' }]} />}
      <Icon label="Wrap" aria-pressed={wrap} onClick={() => inspect({ wrap: !wrap })}><WrapText /></Icon>
      <Icon label="Copy" onClick={() => copy(visible)}>{copied === 'Copied' ? <Check /> : <Copy />}</Icon>
      <Icon label={run.running === true ? 'Send hint…' : 'Annotate declaration'} disabled={!revision}
        onClick={() => compose(defaultIntent(run), sourceTarget(lean, file, node))}>
        <MessageSquarePlus />
      </Icon>
    </div>
    <div className="source" data-source={display(file)}>
      {copied && <span className="copy-result" role="status">{copied}</span>}
      {preview.tooltip}
      <div className="source-scroll scroll" ref={viewport} tabIndex={0} role="region" aria-label="Lean source"
        onPointerOver={e => preview.start(e.target)} onPointerOut={preview.clear} onFocus={e => preview.start(e.target)}
        onBlur={preview.clear} onScroll={preview.clear} onClick={preview.clear}>
        <div className={wrap ? 'lines wrap' : 'lines'}>
          {syntax(visible, lean.nodes, node, jump).map(({ parts, indent }, i) => {
            const number = (selection ? node.start : 1) + i
            const selected = full && node && number >= node.start && number <= node.end
            return <div key={number} className={selected ? 'line selected' : 'line'}
              ref={number === node?.start ? first : null} data-line={number}>
              <i data-number={number} aria-hidden="true" />
              {/* An empty flex item collapses out of the browser's native text selection. */}
              <code style={indent}>{parts.length ? parts : <br />}</code>
            </div>
          })}
        </div>
      </div>
    </div>
    {!revision && <div className="warn revision-notice">Source changed while you were reading. Your draft is preserved.
      <button className="link" onClick={refresh}>Review updated source →</button></div>}
    {node && <Dependencies key={node.id} node={node} />}
  </div>
}
export function Lean() {
  const { lean, node, view, leanError, retryLean } = useStudy()
  const files = Object.keys(lean.sources)
  const file = view.file && files.includes(view.file) ? view.file : node?.file ?? files[0]
  if (leanError) return <Pending error={leanError} retry={retryLean} />
  if (!file) return <div className="empty">No Lean source available.</div>
  return <Source file={file} node={node?.file === file ? node : undefined} />
}
