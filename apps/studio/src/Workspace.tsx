import { createContext, useContext, useEffect, useLayoutEffect, useRef, useState, type CSSProperties, type PointerEvent, type ReactNode } from 'react'
import { ArrowLeft, ChevronDown, Expand, PanelRight, Shrink } from 'lucide-react'
import { useData, useLive, useTask } from './live'
import { code, completed, formatMetric, gaps, modes, outcome, outcomeLabel, progress, runPath, stages, tabs, two, type Hint, type LeanIndex, type Mode, type Run, type RunList, type WorkEvent } from './model'
import { StudyContext, useNavigation, useStudy, type Sessions, type Study } from './study'
import { filters, type Filter } from './evidence'
import { StageDetail, StagePreview } from './Stages'
import type { Open, Overlay, Panels } from './Studio'
import { Blueprint } from './Blueprint'
import { Worklog } from './Worklog'
import { Lean } from './Inspector'
import { Verify } from './Verify'
import { Reader } from './Reader'
import { Notes } from './Notes'
import { Controls } from './Owner'
import { Dialog, Icon, Panel, Pending, Select, StatusMark } from './ui'
import { display } from './safety'

const initial = { sidebar: 240, inspector: 380, blueprint: .55 }
const minimum = { sidebar: 180, inspector: 280, blueprint: .25 }
const labels = { sidebar: 'Resize sidebar', inspector: 'Resize inspector', blueprint: 'Resize blueprint and worklog' }
type Pane = keyof typeof initial

function usePaneSizes(panels: Panels) {
  const root = useRef<HTMLDivElement>(null)
  const [width, setWidth] = useState(window.innerWidth)
  const [preferred, setPreferred] = useState(initial)
  useLayoutEffect(() => {
    const observer = new ResizeObserver(([entry]) => setWidth(Math.floor(entry.contentRect.width)))
    observer.observe(root.current!)
    return () => observer.disconnect()
  }, [])
  // Clamp the rendered widths, not the preferences, on window resize. A
  // collapsed pane consumes none of the space reserved for the other one.
  const room = Math.max(minimum.sidebar + minimum.inspector, width - 360)
  const sidebar = Math.min(preferred.sidebar, room - (panels.right ? minimum.inspector : 0))
  const inspector = Math.min(preferred.inspector, room - (panels.left ? sidebar : 0))
  const sizes = { sidebar, inspector, blueprint: preferred.blueprint }
  const maximum = {
    sidebar: Math.min(420, room - (panels.right ? inspector : 0)),
    inspector: Math.min(760, room - (panels.left ? sidebar : 0)),
    blueprint: .80,
  }
  function resize(pane: Pane, next: number) {
    const value = Math.min(maximum[pane], Math.max(minimum[pane], next))
    if (value === sizes[pane]) return
    // Pin the other visible pane during a drag, even after a viewport clamp.
    const base = pane !== 'blueprint' && panels.left && panels.right ? sizes : preferred
    setPreferred({ ...base, [pane]: value })
  }
  function reset(pane: Pane) {
    const next = { ...preferred, [pane]: initial[pane] }
    // A reset takes priority over a widened neighbor on small desktops.
    if (pane !== 'blueprint' && panels.left && panels.right) {
      const other = pane === 'sidebar' ? 'inspector' : 'sidebar'
      next[other] = Math.min(next[other], room - initial[pane])
    }
    setPreferred(next)
  }
  return { root, sizes, maximum, resize, reset }
}

const PaneContext = createContext<ReturnType<typeof usePaneSizes> | null>(null)
// Only the separators consume drag state. The (potentially large) Lean and
// worklog trees can stay mounted without re-rendering on every pointer move.
export function PaneLayout({ panels, children }: { panels: Panels; children: ReactNode }) {
  const layout = usePaneSizes(panels)
  const { sidebar, inspector, blueprint } = layout.sizes
  const style = {
    '--sidebar-width': `${sidebar}px`, '--inspector-width': `${inspector}px`,
    '--blueprint-share': `${blueprint}fr`, '--worklog-share': `${1 - blueprint}fr`,
  } as CSSProperties
  return <PaneContext.Provider value={layout}>
    <div ref={layout.root} className="studio" style={panels.compact ? undefined : style}>{children}</div>
  </PaneContext.Provider>
}

export function Splitter({ pane }: { pane: Pane }) {
  const { sizes, maximum, resize, reset } = useContext(PaneContext)!
  const row = pane === 'blueprint', sign = pane === 'inspector' ? -1 : 1
  const value = sizes[pane]
  const drag = useRef<{ id: number; origin: number; start: number; scale: number } | null>(null)
  function stop() {
    if (!drag.current) return
    drag.current = null
    delete document.body.dataset.resizing
  }
  useEffect(() => {
    window.addEventListener('blur', stop)
    return () => { window.removeEventListener('blur', stop); stop() }
  }, [])
  function end(event: PointerEvent<HTMLDivElement>) {
    if (drag.current?.id === event.pointerId) stop()
  }
  const displayValue = (n: number) => row ? Math.round(n * 100) : n
  return <div className="splitter" role="separator" tabIndex={0} aria-label={labels[pane]}
    aria-orientation={row ? 'horizontal' : 'vertical'} aria-valuemin={displayValue(minimum[pane])}
    aria-valuemax={displayValue(maximum[pane])} aria-valuenow={displayValue(value)}
    aria-valuetext={`${displayValue(value)}${row ? '%' : ' px'}`} onDoubleClick={() => reset(pane)}
    onKeyDown={event => {
      const { key } = event
      const decrease = row ? 'ArrowUp' : 'ArrowLeft', increase = row ? 'ArrowDown' : 'ArrowRight'
      if (key !== 'Home' && key !== decrease && key !== increase) return
      event.preventDefault()
      if (key === 'Home') reset(pane)
      else resize(pane, value + (key === increase ? 1 : -1) * sign * (row ? .03 : 16))
    }}
    onPointerDown={event => {
      if (event.button !== 0 || !event.isPrimary || document.body.dataset.resizing) return
      const handle = event.currentTarget
      // Measure just the two content tracks, excluding the workspace toolbar.
      const span = row ? handle.parentElement!.getBoundingClientRect().bottom - handle.previousElementSibling!.getBoundingClientRect().top : 1
      handle.setPointerCapture(event.pointerId)
      drag.current = { id: event.pointerId, origin: row ? event.clientY : event.clientX, start: value, scale: sign / Math.max(1, span) }
      document.body.dataset.resizing = row ? 'row' : 'col'
    }}
    onPointerMove={event => {
      const active = drag.current
      if (active?.id !== event.pointerId) return
      const next = active.start + ((row ? event.clientY : event.clientX) - active.origin) * active.scale
      resize(pane, row ? next : Math.round(next))
    }}
    onPointerUp={end} onPointerCancel={end} onLostPointerCapture={end} />
}

interface WorkspaceProps {
  id: string; list: RunList; panels: Panels; sessions: Sessions; choose: (id: string) => void
  mode: Mode; setMode: (mode: Mode) => void; overlay: Overlay; open: Open
}

function Metrics() {
  const { run, read } = useStudy()
  const label = progress(run)
  const barrier = run.stages[3] === 'barrier' && run.files['04_proof/BARRIER_REPORT.md']
  const proofGaps = run.stages[4] !== 'invalid' && gaps(run.audit?.sorry_count)
  const limit = run.effective_budget.max_wall_minutes
  const summary = `${label} · ${completed(run)}/${stages.length} stages with complete evidence`
  return <div className="metrics" title={summary}>
    <span className="run-status" aria-label={summary}>
      {run.running === true && <StatusMark state="running" />}{label}
      {barrier && <>· <button className="link" onClick={() => read('BARRIER_REPORT.md')}>View barrier</button></>}
    </span>
    {proofGaps && <span className="gaps">{proofGaps}</span>}
    {run.waves_display > 0 && <span>Wave {run.waves_display}</span>}
    {run.meta?.wall_minutes != null && <span>{run.wall_minutes} min used</span>}
    {limit > 0 && <span className="next-limit">Next limit: {limit} min</span>}
  </div>
}
function StageRail({ selected, reveal }: { selected?: number; reveal: (index: number) => void }) {
  const { run } = useStudy()
  const [preview, hover] = useState<number>()
  return <section className="stage-rail" onKeyDown={e => { if (e.key === 'Escape') hover(undefined) }}>
    <nav aria-label="Research stages">{stages.map((name, i) => {
      const state = outcome(run, i)
      const caption = `${two(i + 1)} ${name} · ${outcomeLabel(run, i)}`
      const active = i === selected
      return <button key={name} className={state} aria-label={caption} title={caption} aria-pressed={active} aria-expanded={active}
        onPointerEnter={() => hover(i)} onPointerLeave={() => hover(undefined)} onFocus={() => hover(i)} onBlur={() => hover(undefined)}
        onClick={() => { hover(undefined); reveal(i) }}>
        <StatusMark state={state} /><span>{two(i + 1)}</span><span>{name}</span>
        {preview === i && selected == null && <StagePreview index={i} />}
      </button>
    })}</nav>
    <Metrics />
  </section>
}
function Search({ list, open, choose, setMode }: WorkspaceProps) {
  const { user } = useLive()
  const { run, lean, jump, inspect, selectClaim, focus, setFocus, canGoBack, travel } = useStudy()
  const [query, setQuery] = useState('')
  const [cursor, move] = useState(0)
  const actions = [
    ...list.runs.map(r => ({ name: `${code(r)} · ${r.title || r.id}`, kind: 'Run', go: () => choose(r.id) })),
    ...(['Inbox', 'Settings', ...(user.role === 'owner' ? ['Run controls'] : [])] as const)
      .map(name => ({ name, kind: 'Open', go: () => open(name as Overlay) })),
    { name: 'Toggle Focus', kind: 'View', go: () => setFocus(!focus) },
    { name: 'Navigate Back', kind: 'History', go: () => travel('back'), disabled: !canGoBack },
    ...modes.map(mode => ({ name: `${mode} view`, kind: 'View', go: () => { setFocus(false); setMode(mode) } })),
    ...run.claims.map(c => ({ name: c.title, kind: 'Claim', detail: c.tex_label, go: () => selectClaim(c) })),
    ...tabs.map(tab => ({ name: tab, kind: 'Inspector', go: () => inspect({ tab }) })),
    ...lean.nodes.map(n => ({ name: n.id, kind: n.kind, go: () => jump(n.id) })),
  ].filter(a => `${a.kind} ${a.name} ${'detail' in a ? a.detail : ''}`.toLowerCase().includes(query.trim().toLowerCase()))
  function pick(i: number) {
    const action = actions[i]
    if (!action || ('disabled' in action && action.disabled)) return
    open(null)
    action.go()
  }
  return <div className="commands">
    <small>{list.runs.length} runs</small>
    <input type="search" data-focus value={query} aria-label="Search commands" placeholder="Find a run, declaration, claim or command…"
      onChange={e => { setQuery(e.target.value); move(0) }} onKeyDown={e => {
        if (e.key === 'Enter') pick(cursor)
        if (!['ArrowDown','ArrowUp'].includes(e.key) || !actions.length) return
        e.preventDefault()
        const next = (cursor + (e.key === 'ArrowDown' ? 1 : -1) + actions.length) % actions.length
        move(next)
        e.currentTarget.parentElement?.querySelectorAll('button')[next]?.scrollIntoView({ block: 'nearest' })
      }} />
    <div className="scroll">{actions.map((a, i) => <button key={i} disabled={'disabled' in a && a.disabled} aria-current={i === cursor} onClick={() => pick(i)}>
      <span>{display(a.name)}</span><small>{a.kind}</small>
    </button>)}{!actions.length && <p>No matches</p>}</div>
  </div>
}
function OpenProverCard() {
  const { run } = useStudy()
  const summary = run.open_prover_summary
  if (!summary?.models?.length) return null
  return <details className="dependencies">
    <summary>Open prover · {formatMetric(summary.total_colab_cu)} Colab CU</summary>
    <div>{summary.colab_calls} calls · {summary.colab_verified_leaves} verified leaves</div>
    {summary.models.map((m, i) => <div className="entry" key={`${m.model_id}:${m.model_revision_sha}:${i}`}>
      <strong title={display(m.model_revision_sha)}>{display(m.model_id)}</strong>
      <small>{display(m.gpu)} · {display(m.effective_dtype)} · {formatMetric(m.cumulative_cu)} CU</small>
      <small>{m.calls} calls · {m.verified_leaves} verified leaves</small>
    </div>)}
  </details>
}
function Inspector({ close }: { close: () => void }) {
  const { view, inspect, focus, setFocus, travel, canGoBack, loadingLean } = useStudy()
  return <aside className={`inspector${focus ? ' focused' : ''}`} aria-label="Inspector">
    <div className="bar">
      {canGoBack && <Icon label="Back" aria-keyshortcuts="Alt+ArrowLeft" onClick={() => travel('back')}><ArrowLeft /></Icon>}
      <nav className="inspector-tabs" aria-label="Inspector tabs">
        {tabs.map(tab => <button key={tab} aria-pressed={tab === view.tab} onClick={() => inspect({ tab })}>{tab}</button>)}
      </nav>
      <Icon label={focus ? 'Exit focus' : `Focus ${view.tab}`} aria-pressed={focus} onClick={() => setFocus(!focus)}>{focus ? <Shrink /> : <Expand />}</Icon>
      <Icon label="Collapse inspector" onClick={close}><PanelRight /></Icon>
    </div>
    {view.tab === 'Lean' && (loadingLean ? <Pending /> : <Lean />)}
    {view.tab === 'Verify' && <Verify />}
    {(view.tab === 'Lean' || view.tab === 'Verify') && <OpenProverCard />}
    {view.tab === 'Paper' && <Reader />}
    {view.tab === 'Notes' && (loadingLean ? <Pending /> : <Notes />)}
  </aside>
}

const blank: LeanIndex = { nodes: [], claims: [], sources: {} }
export function Workspace(props: WorkspaceProps) {
  const snapshot = useData<Run>(runPath(props.id), 'runs')
  return snapshot.data ? <Desk {...props} run={snapshot.data} retry={snapshot.retry} /> : <Pending {...snapshot} />
}

function useShortcuts(study: Study, detail: boolean, dismiss: () => void) {
  useEffect(() => {
    function handle(e: KeyboardEvent) {
      if (e.defaultPrevented || e.isComposing || e.repeat || e.ctrlKey || e.metaKey || document.querySelector('dialog[open]:not(.drawer), :popover-open')) return
      if (e.key === 'Escape' && (detail || study.popover || study.focus)) {
        e.preventDefault()
        if (detail || study.popover) dismiss()
        else study.setFocus(false)
        return
      }
      if (e.target instanceof Element && e.target.closest('input,textarea,[contenteditable],[role=combobox][aria-expanded=true]')) return
      if (e.altKey && ['ArrowLeft', 'ArrowRight'].includes(e.key)) {
        e.preventDefault()
        study.travel(e.key === 'ArrowLeft' ? 'back' : 'forward')
      }
      if (e.shiftKey && e.key === 'Enter' && study.node) {
        e.preventDefault()
        study.jump(study.node.id)
        study.setFocus(true)
      }
      if (/^[123]$/.test(e.key)) study.setFocus(false)
    }
    window.addEventListener('keydown', handle)
    return () => window.removeEventListener('keydown', handle)
  })
}

function Desk(props: WorkspaceProps & { run: Run; retry: () => void }) {
  const { id, run, list, mode, setMode, panels, open, overlay, choose } = props
  const { user } = useLive()
  const path = runPath(id)
  const unsafe = [0,3,4].some(i => run.stages[i] === 'invalid')
  const index = useData<LeanIndex>(unsafe ? '' : `${path}/lean`, 'runs')
  const history = useData<WorkEvent[]>(`${path}/worklog`, 'hints')
  const hints = useData<Hint[]>(`${path}/hints`, 'hints')
  const execution = useTask()
  const [filter, setFilter] = useState<Filter>('All')
  const [focus, focusInspector] = useState(false)
  const [preview, setPreview] = useState('')
  const [popover, setPopover] = useState(false)
  const [detail, setDetail] = useState(false)
  const [reveal, setReveal] = useState<{ stage: number }>()
  const dismiss = () => { setDetail(false); setPopover(false) }
  const lean = index.data ?? blank
  const navigation = useNavigation(run, lean, props.sessions, () => { dismiss(); panels.showRight() })
  const study: Study = {
    ...navigation, run, lean, execution, caps: list.capabilities, retryLean: index.retry, events: history.data ?? [],
    loadingLean: !unsafe && !index.data && !index.error,
    hints: hints.data ?? [], hintsError: hints.error, retryHints: hints.retry,
    leanError: unsafe ? 'Source unavailable: check artifact integrity in Verify.' : index.error,
    refresh: () => { props.retry(); index.retry() },
    focus, setFocus: active => { dismiss(); if (active) panels.showRight(); focusInspector(active) },
    preview, setPreview, popover, setPopover,
    explore: target => { focusInspector(false); if (mode === 'Activity') setMode('Split'); navigation.jump(target.id, false, 'Partial') },
  }
  useEffect(() => { if (!panels.right) focusInspector(false) }, [panels.right])
  useEffect(() => { setPopover(false) }, [mode])
  useShortcuts(study, detail, dismiss)
  const stage = navigation.selection.stage
  function showActivity(value: number) {
    dismiss()
    focusInspector(false)
    if (mode === 'Graph') setMode('Split')
    setFilter('All')
    setReveal({ stage: value })
  }
  const filterMenu = <Select<Filter> label="Activity filter" value={filter} onChange={setFilter}
    options={filters.map(value => ({ value, label: value }))} />
  const switcher = <><span className="grow" />
    <nav className="modes" aria-label="Workspace view">{modes.map((item, i) => <button key={item} title={`${item} · ${i + 1}`}
      aria-pressed={item === mode} onClick={() => setMode(item)}>{item}</button>)}</nav></>
  return <StudyContext.Provider value={study}>
    <StageRail selected={detail && stage ? stage - 1 : undefined} reveal={index => {
      setPopover(false); setDetail(!detail || stage !== index + 1); navigation.selectStage(index + 1)
    }} />
    <div className="desk">
      {detail && stage && <StageDetail key={stage} stage={stage} dismiss={dismiss} showActivity={showActivity} choose={choose} />}
      <main className={`workspace ${mode === 'Activity' ? 'worklog' : mode.toLowerCase()}`}>
        {mode !== 'Activity' && lean.nodes.length > 0 ? <Blueprint>{switcher}</Blueprint> : <>
          <div className="bar tools">{mode === 'Activity' && filterMenu}{switcher}</div>
          {mode !== 'Activity' && (!index.data ? <Pending error={study.leanError} retry={index.retry} />
            : <div className="empty">No indexed declarations yet. Check Lean for available source files.</div>)}
        </>}
        {mode === 'Split' && !panels.compact && <Splitter pane="blueprint" />}
        {mode !== 'Graph' && <section className="journal">
          {mode === 'Split' && <div className="bar log-head"><h2>Activity</h2><span className="grow" />{filterMenu}
            <Icon label="Focus worklog" onClick={() => setMode('Activity')}><Expand /></Icon>
            <Icon label="Collapse worklog" onClick={() => setMode('Graph')}><ChevronDown /></Icon>
          </div>}
          {history.data ? <Worklog filter={filter} reveal={reveal} /> : <Pending {...history} />}
        </section>}
      </main>
      {panels.right && !panels.compact && <Splitter pane="inspector" />}
      {panels.right && <Panel compact={panels.compact} close={panels.dismiss} title="Inspector">
        <Inspector close={panels.toggleRight} />
      </Panel>}
    </div>
    {overlay === 'Search' && <Dialog title="Search" close={() => open(null)}><Search {...props} /></Dialog>}
    {overlay === 'Run controls' && user.role === 'owner' && <Dialog title={overlay} close={() => open(null)}>
      <Controls run={run} caps={list.capabilities} choose={choose} refresh={study.refresh} />
    </Dialog>}
  </StudyContext.Provider>
}
