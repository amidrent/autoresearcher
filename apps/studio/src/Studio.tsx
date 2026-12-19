import { useEffect, useState, type ReactNode } from 'react'
import { ChevronDown, Copy, Inbox, Minus, PanelLeft, PanelRight, SettingsIcon, SlidersHorizontal, Square, UserRound, X } from 'lucide-react'
import { isDesktop, resizeDirections, windowCommand, type ResizeDirection } from './api'
import { useData, useLive } from './live'
import { code, completed, modes, stageNumber, status, two, type Mode, type Proposal, type RunList, type Summary } from './model'
import { display } from './safety'
import { Brand, Dialog, Icon, Panel, Pending } from './ui'
import { Proposals, Settings, useAppearance, type ServerSettings } from './Dialogs'
import { PaneLayout, Splitter, Workspace } from './Workspace'
import type { Sessions } from './study'
import { DraftProvider } from './Notes'

export type Overlay = 'Account' | 'Settings' | 'Inbox' | 'Run controls' | 'Search' | null
export type Open = (overlay: Overlay) => void
const narrow = window.matchMedia('(max-width: 1000px)')
const dragRegion = isDesktop() ? 'true' : undefined

function usePanels() {
  const [compact, setCompact] = useState(narrow.matches)
  const [left, setLeft] = useState(true)
  const [right, setRight] = useState(true)
  const [drawer, setDrawer] = useState<'left' | 'right' | null>(null)
  useEffect(() => {
    const resize = () => { setCompact(narrow.matches); setDrawer(null) }
    narrow.addEventListener('change', resize)
    return () => narrow.removeEventListener('change', resize)
  }, [])
  return {
    compact, left: compact ? drawer === 'left' : left, right: compact ? drawer === 'right' : right,
    toggleLeft: () => compact ? setDrawer(d => d === 'left' ? null : 'left') : setLeft(v => !v),
    toggleRight: () => compact ? setDrawer(d => d === 'right' ? null : 'right') : setRight(v => !v),
    showRight: () => compact ? setDrawer('right') : setRight(true),
    dismiss: () => setDrawer(null),
  }
}
export type Panels = ReturnType<typeof usePanels>

function Sidebar({ runs, selected, choose, panels, open }: {
  runs: Summary[]; selected?: Summary; choose: (id: string) => void; panels: Panels; open: Open
}) {
  const { online } = useLive()
  const tracks = [...new Set(runs.map(r => r.track))].sort((a, b) => a.localeCompare(b, 'en', { numeric: true }))
  return <aside className="sidebar" aria-label="Runs">
    <div className="bar" data-tauri-drag-region={dragRegion}>
      <Brand dragRegion={dragRegion} /><span className="grow" data-tauri-drag-region={dragRegion} />
      <Icon label="Collapse sidebar" onClick={panels.toggleLeft}><PanelLeft /></Icon>
    </div>
    <div className="scroll run-list">
      {tracks.map(track => <details key={track} open>
        <summary><ChevronDown />{display(track.replace(/^track(\d+)/i, 'Track $1') || 'Unassigned')}</summary>
        {runs.filter(r => r.track === track).map(run => <button key={run.id} className="run-row" aria-current={run.id === selected?.id}
          title={display(`${run.id} · ${run.title} · ${status(run)}`)} onClick={() => choose(run.id)}>
          <i className={`dot ${status(run).toLowerCase()}`} aria-label={status(run)} />
          <span className="run-caption" data-caption={display(run.title || run.id)}><strong>{display(code(run))}</strong><span>{display(run.title || run.id)}</span></span>
          <span className="fraction" title={`Latest evidence: Stage ${two(stageNumber(run))} · ${completed(run)} complete`}
            aria-label={`Latest evidence: Stage ${two(stageNumber(run))} · ${completed(run)} complete`}>{two(stageNumber(run))}/07</span>
        </button>)}
      </details>)}
      {!runs.length && <p className="pad">No runs yet</p>}
    </div>
    <footer className="connection"><i className={`dot ${online ? 'verified' : 'open'}`} /><span role="status">{online ? 'Connected' : 'Reconnecting · Results may be outdated'}</span>
      <span className="grow" />
      <Icon label="Settings" onClick={() => { panels.dismiss(); open('Settings') }}><SettingsIcon /></Icon>
    </footer>
  </aside>
}

function WindowResizeEdges({ onError }: { onError: () => void }) {
  function startResizeDragging(direction: ResizeDirection) {
    void windowCommand('start_resize_dragging', { value: direction }).catch(onError)
  }
  return resizeDirections.map(direction => <span key={direction} className="window-edge" data-direction={direction}
    aria-hidden="true" onMouseDown={event => {
      if (event.button !== 0) return
      event.preventDefault()
      startResizeDragging(direction)
    }} />)
}

function WindowHeader({ children, gateway = false }: { children?: ReactNode; gateway?: boolean }) {
  const [maximized, setMaximized] = useState(false)
  const [failed, setFailed] = useState(false)
  useEffect(() => {
    if (!isDesktop()) return
    const refresh = () => windowCommand('is_maximized').then(value => setMaximized(Boolean(value)), () => setFailed(true))
    void refresh()
    window.addEventListener('resize', refresh)
    window.addEventListener('focus', refresh)
    // Catch both title bars before Tauri's document listener. Single clicks
    // still use native dragging; double clicks use our public permission.
    function doubleClick(event: MouseEvent) {
      if (event.detail !== 2 || event.button !== 0 || !(event.target instanceof HTMLElement)) return
      if (event.target.dataset.tauriDragRegion !== 'true') return
      event.stopPropagation()
      event.preventDefault()
      void run('toggle_maximize')
    }
    window.addEventListener('mousedown', doubleClick, true)
    return () => {
      window.removeEventListener('mousedown', doubleClick, true)
      window.removeEventListener('resize', refresh)
      window.removeEventListener('focus', refresh)
    }
  }, [])
  async function run(command: 'minimize' | 'toggle_maximize' | 'close') {
    setFailed(false)
    try {
      await windowCommand(command)
      if (command === 'toggle_maximize') setMaximized(Boolean(await windowCommand('is_maximized')))
    } catch { setFailed(true) }
  }
  if (!isDesktop()) return <header className="bar mast">{children}</header>
  return <>
    <header className={`bar mast${gateway ? ' gateway-header' : ''}`} data-tauri-drag-region="true">
      {children}
      <div className="window-controls" data-tauri-drag-region="true">
        {failed && <small role="alert">Window command failed</small>}
        <Icon label="Minimize" onClick={() => run('minimize')}><Minus /></Icon>
        <Icon label={maximized ? 'Restore' : 'Maximize'} onClick={() => run('toggle_maximize')}>{maximized ? <Copy /> : <Square />}</Icon>
        <Icon label="Close window" onClick={() => run('close')}><X /></Icon>
      </div>
    </header>
    {!maximized && <WindowResizeEdges onError={() => setFailed(true)} />}
  </>
}

export function GatewayHeader() {
  return isDesktop() ? <WindowHeader gateway /> : null
}

function Header({ run, open, panels, count }: { run?: Summary; open: Open; panels: Panels; count: number }) {
  const { user } = useLive()
  const role = user.login.toLowerCase() === user.role ? '' : user.role
  return <WindowHeader>
    {!panels.left && <Icon label="Open sidebar" onClick={panels.toggleLeft}><PanelLeft /></Icon>}
    <button className="run-name" onClick={() => open('Search')} aria-label="Search runs and commands" aria-keyshortcuts="Control+k Meta+k"
      title={display(run?.title || 'Choose run')}>
      <strong>{run ? display(code(run)) : 'Research Studio'}</strong><ChevronDown />
      <kbd>{/Mac|iPhone|iPad/.test(navigator.platform) ? '⌘K' : 'Ctrl K'}</kbd>
    </button>
    <h1 data-tauri-drag-region={dragRegion}>{display(run?.title ?? '')}</h1>
    <Icon label="Inbox" onClick={() => open('Inbox')}><Inbox />{count > 0 && <i className="dot open" />}</Icon>
    {user.role === 'owner' && run && <button className="control" aria-label="Run controls" onClick={() => open('Run controls')}><SlidersHorizontal /><span>Run actions…</span></button>}
    <button className="account" aria-label="Account" title={display(role ? `${user.login} · ${role}` : user.login)} onClick={() => open('Account')}>
      <UserRound /><strong>{display(user.login)}</strong>{role && <span>{role}</span>}<ChevronDown />
    </button>
    {!panels.right && <Icon label="Open inspector" onClick={panels.toggleRight}><PanelRight /></Icon>}
  </WindowHeader>
}

export function Studio({ server }: { server: ServerSettings }) {
  const list = useData<RunList>('/runs', 'runs')
  const proposals = useData<Proposal[]>('/proposals', 'proposals')
  const theme = useAppearance()
  const panels = usePanels()
  const [overlay, open] = useState<Overlay>(null)
  const [layouts, setLayouts] = useState(() => new Map<string, Mode>())
  const [id, select] = useState('')
  const [sessions] = useState<Sessions>(() => new Map())
  const runs = list.data?.runs ?? []
  const selected = runs.find(r => r.id === id) ?? runs[0]
  const mode = layouts.get(selected?.id) ?? 'Split'
  function setMode(next: Mode) {
    if (selected) setLayouts(old => new Map(old).set(selected.id, next))
  }
  const close = () => open(null)
  function choose(next: string) {
    select(next)
    panels.dismiss()
    close()
  }
  useEffect(() => {
    function action(e: KeyboardEvent) {
      if (e.defaultPrevented || e.altKey || e.isComposing || e.repeat) return
      if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === 'k') {
        e.preventDefault()
        if (!document.querySelector('dialog[open]:not(.drawer)')) { panels.dismiss(); open('Search') }
        else if (overlay === 'Search') close()
        return
      }
      if (e.ctrlKey || e.metaKey || overlay || document.querySelector('dialog[open]:not(.drawer)')) return
      if (e.target instanceof Element && e.target.closest('input,textarea,[contenteditable],[role=combobox][aria-expanded=true]')) return
      if (e.key === '[') panels.toggleLeft()
      if (e.key === ']') panels.toggleRight()
      if (/^[123]$/.test(e.key)) { panels.dismiss(); setMode(modes[Number(e.key) - 1]) }
    }
    window.addEventListener('keydown', action)
    return () => window.removeEventListener('keydown', action)
  })
  return <DraftProvider><PaneLayout panels={panels}>
    {panels.left && <Panel compact={panels.compact} close={panels.dismiss} title="Runs">
      <Sidebar runs={runs} selected={selected} choose={choose} panels={panels} open={open} />
    </Panel>}
    {panels.left && !panels.compact && <Splitter pane="sidebar" />}
    <div className="harness">
      <Header run={selected} open={open} panels={panels} count={proposals.data?.filter(p => !p.promoted).length ?? 0} />
      {!list.data ? <Pending {...list} /> : selected ? <Workspace key={selected.id} id={selected.id} list={list.data} sessions={sessions}
        panels={panels} choose={choose} mode={mode} setMode={setMode} overlay={overlay} open={open} />
        : <div className="empty">No research runs yet. <button className="link" onClick={() => open('Inbox')}>Propose an idea</button></div>}
    </div>
    {(overlay === 'Settings' || overlay === 'Account') && <Dialog title="Settings" className="settings" close={close}>
      <Settings initial={overlay === 'Account' ? 'Account' : 'Appearance'} state={theme} server={server} />
    </Dialog>}
    {overlay === 'Inbox' && <Dialog title={overlay} close={close}>
      {proposals.data ? <Proposals items={proposals.data} /> : <Pending {...proposals} />}
    </Dialog>}
    {overlay === 'Search' && !selected && <Dialog title="Search" close={close}><button onClick={() => open('Inbox')}>Inbox</button></Dialog>}
  </PaneLayout></DraftProvider>
}
