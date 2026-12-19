import { createContext, useContext, useLayoutEffect, useRef, useState, type RefObject } from 'react'
import { documents, paperPath, related, type Capabilities, type Claim, type Declaration, type Hint, type LeanIndex, type Paper, type Run, type Tab, type WorkEvent } from './model.ts'
import { scoped, type GraphView, type Scope } from './graph.ts'
import type { Intent, Target } from './drafts.ts'
import type { useTask } from './live'

export type Location = { start?: number; end?: number; section?: string }
export type ResearchSelection = {
  runId: string; stage?: number; declarationId?: string; claimId?: string
  document?: Paper; location?: Location; revision?: string
}
export type View = {
  tab: Tab; file?: string; fullFile?: string; wrap?: boolean; intent?: Intent; anchor?: Target; verdictStage?: number
}
type Scroll = { top: number; left: number; line?: string; offset?: number }
type Visit = { selection: ResearchSelection; view: View; graph: GraphView; positions: Map<string, Scroll> }
type Trail = { past: Visit[]; current: Visit; future: Visit[] }
export type Sessions = Map<string, Trail>

export function landing(run: Run): Visit {
  const barrier = run.stages[3] === 'barrier' && run.files[paperPath('BARRIER_REPORT.md')]
  const document = barrier ? 'BARRIER_REPORT.md' : undefined
  return {
    selection: { runId: run.id, document, stage: barrier ? 4 : undefined, revision: barrier || undefined },
    view: { tab: barrier ? 'Paper' : 'Lean' }, graph: { scope: 'Overview' }, positions: new Map(),
  }
}
export function resolveSelection(run: Run, lean: LeanIndex, selected: ResearchSelection) {
  const find = (id?: string) => lean.nodes.find(n => n.id === id)
  const goal = find(run.problem?.target_decl) ?? find(run.problem?.challenge_decl)
  const early = run.stages[3] !== 'complete' && run.running !== true
  const node = find(selected.declarationId) ?? (early ? find(run.problem?.challenge_decl) : undefined) ?? goal ?? lean.nodes[0]
  const chosen = run.claims.find(c => c.tex_label === selected.claimId)
  const claim = chosen ?? (node && related(lean.nodes, run.claims, node.id)[0]) ?? run.claims[0]
  const available = documents(run)
  const document = selected.document && available.includes(selected.document) ? selected.document : available[0]
  return { goal, node, claim, document }
}

export function useNavigation(run: Run, lean: LeanIndex, sessions: Sessions, show: () => void) {
  const [trail, set] = useState<Trail>(() => sessions.get(run.id) ?? { past: [], current: landing(run), future: [] })
  useLayoutEffect(() => { sessions.set(run.id, trail) }, [run.id, sessions, trail])
  const { current, past, future } = trail
  const { view, positions, graph } = current
  const { node, goal, claim, document } = resolveSelection(run, lean, current.selection)
  const file = view.file || node?.file
  const revision = view.tab === 'Paper' && document ? run.files[paperPath(document)] : file && lean.file_digests?.[file]
  const selection = { ...current.selection, declarationId: node?.id, document, revision,
    location: document === current.selection.document ? current.selection.location : undefined }
  const snapshot = () => ({ ...current, selection, graph: { ...graph }, positions: new Map(positions) })
  function inspect(patch: Partial<View>) {
    show()
    set(old => ({ ...old, current: { ...old.current, view: { ...old.current.view, ...patch } } }))
  }
  function visit(next: Partial<ResearchSelection>, patch: Partial<View>, reset?: Tab, nextGraph = graph) {
    const location = new Map(positions)
    if (reset) { location.delete(reset); location.delete(`${reset}:focus`) }
    const destination = { selection: { ...selection, ...next }, view: { ...view, ...patch }, positions: location, graph: nextGraph }
    set({ past: [...past.slice(-99), snapshot()], current: destination, future: [] })
  }
  function travel(direction: 'back' | 'forward') {
    const back = direction === 'back'
    const next = (back ? past : future).at(-1)
    if (!next) return
    show()
    const here = snapshot()
    set(back ? { past: past.slice(0, -1), current: next, future: [...future, here] }
      : { past: [...past, here], current: next, future: future.slice(0, -1) })
  }
  function jump(id: string, keepTab = false, scope?: Scope) {
    const target = lean.nodes.find(n => n.id === id)
    if (!target) return
    if (!keepTab) show()
    if (id === node?.id && !scope) {
      if (!keepTab && (view.tab !== 'Lean' || view.file)) visit({}, { tab: 'Lean', file: undefined, anchor: undefined })
      return
    }
    const inScope = scoped(lean.nodes, goal, target, graph.scope).includes(target)
    const nextGraph = keepTab && !scope ? graph : { scope: scope ?? (inScope ? graph.scope : 'Neighbors'), center: id }
    visit({ declarationId: id, revision: lean.file_digests?.[target.file] },
      { tab: keepTab ? view.tab : 'Lean', file: undefined, anchor: undefined }, 'Lean', nextGraph)
  }
  function read(file: Paper, focus?: Claim, location?: Location) {
    show()
    visit({ document: file, revision: run.files[paperPath(file)], claimId: focus?.tex_label ?? selection.claimId,
      location: focus ? { start: focus.start, end: focus.end } : location }, { tab: 'Paper' }, 'Paper')
  }
  function selectClaim(c: Claim) {
    show()
    visit({ claimId: c.tex_label }, { tab: 'Verify' }, 'Verify')
  }
  function compose(intent: Intent, anchor?: Target, verdictStage?: number) {
    show()
    visit({}, { tab: 'Notes', intent, anchor, verdictStage }, 'Notes')
  }
  function setScope(scope: Scope, center = node?.id) {
    set(old => ({ ...old, current: { ...old.current, graph: { scope, center } } }))
  }
  function selectStage(stage: number) {
    set(old => ({ ...old, current: { ...old.current, selection: { ...old.current.selection, stage } } }))
  }
  return { node, goal, claim, selection, graph, positions, view, jump, read, selectClaim, compose, inspect, travel, setScope, selectStage,
    canGoBack: Boolean(past.length), canGoForward: Boolean(future.length) }
}

export interface Study extends ReturnType<typeof useNavigation> {
  run: Run; lean: LeanIndex; caps: Capabilities; events: WorkEvent[]; hints: Hint[]; hintsError?: string
  loadingLean: boolean; leanError?: string; retryLean: () => void; retryHints: () => void; refresh: () => void
  execution: ReturnType<typeof useTask>
  focus: boolean; setFocus: (active: boolean) => void
  preview: string; setPreview: (id: string) => void
  popover: boolean; setPopover: (open: boolean) => void
  explore: (node: Declaration) => void
}
export const StudyContext = createContext<Study | null>(null)
export function useStudy() {
  const study = useContext(StudyContext)
  if (!study) throw new Error('Run required')
  return study
}

// A narrow wrapped proof and its Focus rendering have different line heights.
// Save a physical line for crossing geometries and exact pixels for returning.
function readingPoint(el: HTMLElement): Scroll {
  const position = { top: el.scrollTop, left: el.scrollLeft }
  const rows = el.firstElementChild?.children
  if (!rows?.length || !position.top) return position
  const top = el.getBoundingClientRect().top
  let first = 0, last = rows.length - 1
  while (first < last) {
    const mid = Math.floor((first + last) / 2)
    if (rows[mid].getBoundingClientRect().bottom <= top) first = mid + 1
    else last = mid
  }
  const row = rows[first]
  const line = row.getAttribute('data-line')
  return line ? { ...position, line, offset: top - row.getBoundingClientRect().top } : position
}

// Each visit owns its scroll coordinates. Keep focus and preview separate:
// reflow can clamp scrollTop in a wider pane before the user presses Escape.
export function useReadingPosition(tab: Tab, ready = true, initial?: RefObject<HTMLElement | null>, layout?: string) {
  const { positions, focus } = useStudy()
  const ref = useRef<HTMLDivElement>(null)
  useLayoutEffect(() => {
    const el = ref.current
    if (!el || !ready) return
    const key = focus ? `${tab}:focus` : tab
    const saved = positions.get(key)
    const other = positions.get(focus ? tab : `${tab}:focus`)
    const line = other?.line && el.querySelector(`[data-line="${other.line}"]`)
    const start = line || initial?.current
    const top = start ? start.getBoundingClientRect().top - el.getBoundingClientRect().top + el.scrollTop : 0
    const aligned = line ? top + (other?.offset ?? 0) : other?.top ?? top
    el.scrollTo({ top: saved?.top ?? aligned, left: saved?.left ?? other?.left ?? 0, behavior: 'instant' })
    const remember = () => {
      positions.set(key, readingPoint(el))
      if (!focus) positions.delete(`${tab}:focus`)
    }
    remember()
    el.addEventListener('scroll', remember, { passive: true })
    return () => el.removeEventListener('scroll', remember)
  }, [positions, tab, ready, focus, initial, layout])
  return ref
}
