import { useCallback, useEffect, useId, useLayoutEffect, useMemo, useRef, useState, type PointerEvent, type ReactNode } from 'react'
import { CircleHelp, Minus, Plus, X } from 'lucide-react'
import { layout, partialResult, paths, scoped, type GraphView, type Scope } from './graph'
import { adjacency, currentSource, nodeEvidence, pretty, range, theorem, type Declaration } from './model'
import { sourceTarget } from './drafts'
import { referencedResults } from './evidence'
import { display } from './safety'
import { useStudy } from './study'
import { Icon, Select, StatusMark } from './ui'

type Point = { x: number; y: number }
const initial = { x: 0, y: 0, scale: 1 }
const evidence = {
  'Included in verified solution': 'complete', 'Frozen definition': 'missing',
  'Unverified source': 'unverified', 'Contains sorry': 'partial', Barrier: 'barrier',
} as const
const scopes: { value: Scope; label: string }[] = [
  { value: 'Overview', label: 'Key steps' }, { value: 'Neighbors', label: 'Neighborhood' },
  { value: 'Path', label: 'Path to target' }, { value: 'All', label: 'All declarations' },
]
function GraphKey({ count }: { count: string }) {
  const id = useId()
  return <>
    <Icon label="Graph key" popoverTarget={id} onClick={e => {
      const rect = e.currentTarget.getBoundingClientRect()
      const key = document.getElementById(id)!
      key.style.top = `${rect.bottom + 4}px`
      key.style.left = `${Math.max(8, Math.min(innerWidth - 276, rect.left))}px`
    }}><CircleHelp /></Icon>
    <div className="graph-key" popover="auto" id={id}>
      <strong>{count}</strong>
      <p>Arrows show explicit source references, not elaborator dependencies. Key steps omits some declarations and edges.</p>
      <p>Bold inputs · solid ancestors · dashed dependents</p>
      <div className="row"><span className="legend definition">Definition</span><span className="legend theorem">Theorem</span></div>
      {Object.entries(evidence).map(([label, state]) => <span className="legend" key={label}><StatusMark state={state} />{label}</span>)}
    </div>
  </>
}
const distance = (a: Point, b: Point) => Math.hypot(a.x - b.x, a.y - b.y)
function useCamera(frame: GraphView, large: boolean) {
  const ref = useRef<SVGSVGElement>(null)
  const [size, resize] = useState({ width: 0, height: 0 })
  // Pan locally without re-rendering the source, composer and activity tree.
  const [position, update] = useState({ frame, value: frame.camera ?? initial })
  const view = position.frame === frame ? position.value : frame.camera ?? initial
  useLayoutEffect(() => { frame.camera = view }, [frame, view])
  const set = useCallback((change: (old: typeof initial) => typeof initial) => {
    update(old => ({ frame, value: change(old.frame === frame ? old.value : frame.camera ?? initial) }))
  }, [frame])
  const pointers = useRef(new Map<number, Point>())
  const dragged = useRef(false)
  const zoom = useCallback((factor: number, pivot: Point = initial) => {
    set(old => {
      const scale = Math.min(12, Math.max(large ? 1 : .35, old.scale * factor))
      const at = (k: 'x' | 'y') => pivot[k] + (old[k] - pivot[k]) * scale / old.scale
      return { scale, x: at('x'), y: at('y') }
    })
  }, [set, large])
  useEffect(() => {
    const svg = ref.current
    if (!svg) return
    const observer = new ResizeObserver(([{ contentRect }]) => resize(contentRect))
    observer.observe(svg)
    function wheel(event: WheelEvent) {
      event.preventDefault()
      if (event.ctrlKey) event.stopPropagation()
      const rect = svg!.getBoundingClientRect()
      zoom(Math.exp(-event.deltaY * .002), { x: event.clientX - rect.left - rect.width / 2, y: event.clientY - rect.top - rect.height / 2 })
    }
    svg.addEventListener('wheel', wheel, { passive: false })
    return () => { observer.disconnect(); svg.removeEventListener('wheel', wheel) }
  }, [zoom])
  function start(e: PointerEvent<SVGSVGElement>) {
    if (e.button !== 0) return
    if (!pointers.current.size) dragged.current = false
    pointers.current.set(e.pointerId, { x: e.clientX, y: e.clientY })
  }
  function move(e: PointerEvent<SVGSVGElement>) {
    const before = pointers.current.get(e.pointerId)
    if (!before) return
    const after = { x: e.clientX, y: e.clientY }
    if (!dragged.current && distance(before, after) < 4) return
    e.currentTarget.setPointerCapture(e.pointerId)
    dragged.current = true
    pointers.current.set(e.pointerId, after)
    const other = [...pointers.current.values()].find(point => point !== after)
    if (other) zoom(distance(other, after) / Math.max(1, distance(other, before)))
    else set(v => ({ ...v, x: v.x + after.x - before.x, y: v.y + after.y - before.y }))
  }
  function end(e: PointerEvent<SVGSVGElement>) { pointers.current.delete(e.pointerId) }
  const reset = () => set(() => initial)
  const pan = (x: number, y: number) => set(old => ({ ...old, x, y }))
  return { ref, size, view, zoom, dragged, reset, start, move, end, pan }
}

function NodePopover({ node, at, keyboard, index }: {
  node: Declaration; at: Point & { half: number; height: number }; keyboard: boolean; index: ReturnType<typeof adjacency>
}) {
  const { lean, run, setPopover, setScope, jump, compose, caps } = useStudy()
  const ref = useRef<HTMLDivElement>(null)
  // On a narrow canvas, borrow space over Activity rather than putting an
  // action directly under the pointer (and intercepting a second click).
  useLayoutEffect(() => {
    const popup = ref.current!
    const canvas = popup.parentElement!
    function position() {
      const bounds = canvas.getBoundingClientRect()
      const { width, height } = popup.getBoundingClientRect()
      const x = bounds.left + at.x, y = bounds.top + at.y
      const beside = x + at.half + width + 18 < bounds.right || x - at.half - width - 18 > bounds.left
      const right = x + at.half + 10
      const left = beside ? (right + width < bounds.right - 8 ? right : x - at.half - width - 10) : x - width / 2
      const below = y + at.height / 2 + 9
      const top = beside ? y - height / 2 : below + height < innerHeight - 8 ? below : y - at.height / 2 - height - 9
      popup.style.left = `${Math.max(8, Math.min(innerWidth - width - 8, left))}px`
      popup.style.top = `${Math.max(52, Math.min(innerHeight - height - 8, top))}px`
    }
    position()
    const observer = new ResizeObserver(position)
    observer.observe(popup)
    observer.observe(canvas)
    return () => observer.disconnect()
  }, [at.x, at.y, at.half, at.height])
  useLayoutEffect(() => {
    if (keyboard) ref.current?.querySelector<HTMLButtonElement>('.link')?.focus({ preventScroll: true })
    const outside = (e: Event) => {
      if (e.target instanceof Element && !e.target.closest('.node-popover,.vertex')) setPopover(false)
    }
    document.addEventListener('pointerdown', outside)
    return () => document.removeEventListener('pointerdown', outside)
  }, [keyboard, setPopover])
  const target = sourceTarget(lean, node.file, node)
  const revision = currentSource(run, lean, node.file)
  const consumers = index.outputs.get(node.id)?.length ?? 0
  const proof = paths(index, node.id).descendants
  const claims = run.claims.filter(c => proof.has(c.lean_decl))
  const direct = claims.filter(c => c.lean_decl === node.id)
  const count = direct.length || claims.length
  return <div role="group" aria-label="Declaration actions" className="node-popover scroll" ref={ref} onKeyDown={e => {
    if (e.key !== 'Escape') return
    e.preventDefault()
    ref.current?.parentElement?.querySelector<SVGGElement>('.vertex[aria-pressed=true]')?.focus({ preventScroll: true })
    setPopover(false)
  }}>
    <div className="row"><strong title={display(node.id)}>{display(node.name)}</strong><span className="grow" />
      <small>{theorem(node) ? pretty(node.kind) : 'Definition'}</small>
      <Icon label="Close declaration actions" onClick={() => setPopover(false)}><X /></Icon>
    </div>
    <div>{display(node.file.split('/').at(-1)!)} · Lines {node.start}–{node.end}</div>
    <div>{node.deps.length} direct dependenc{node.deps.length === 1 ? 'y' : 'ies'} · {consumers} direct consumer{consumers === 1 ? '' : 's'}</div>
    <div>{direct.length ? 'Directly proves' : 'Supports'} {count} paper claim{count === 1 ? '' : 's'}</div>
    <div className="node-actions">
      <button className="link" onClick={() => jump(node.id)}>Open Lean</button>
      <button className="link" onClick={() => { setPopover(false); setScope('Neighbors') }}>Trace dependencies</button>
      <button className="link" disabled={!revision} onClick={() => compose('Note', target)}>Add note</button>
      <button className="link" disabled={!revision || !caps.hint_writes} title={caps.hint_writes ? undefined : 'Hint queue is read-only'}
        onClick={() => compose('Hint', target)}>Send hint…</button>
    </div>
  </div>
}

function useGraph() {
  const { graph: frame, lean, goal, node, run, events, setScope, jump, setPopover } = useStudy()
  const index = useMemo(() => adjacency(lean.nodes), [lean])
  const options = [...scopes]
  if (lean.nodes.some(n => n.has_sorry)) options.push({ value: 'Sorry', label: 'Contains sorry' })
  if (run.stages[3] === 'barrier' && lean.nodes.some(partialResult)) options.push({ value: 'Partial', label: 'Partial results' })
  const scope = options.some(o => o.value === frame.scope) ? frame.scope : 'Overview'
  const visible = useMemo(() => node ? scoped(lean.nodes, goal, node, scope) : [], [lean, goal, node, scope])
  const large = visible.length > 25
  const camera = useCamera(frame, large)
  const { size, view } = camera
  const narrow = size.width < 500
  const graph = useMemo(() => node && layout(lean.nodes, goal, node, scope, narrow), [lean, node, goal, scope, narrow])
  const selected = graph?.vertices.find(v => v.node === node)
  const center = graph?.vertices.find(v => v.node.id === frame.center) ?? selected
  function change(next: Scope) {
    if (!node) return
    setPopover(false)
    const choices = scoped(lean.nodes, goal, node, next)
    if (choices.includes(node)) return setScope(next)
    const report = events.find(e => e.kind === 'barrier')?.detail ?? ''
    const cited = next === 'Partial' && referencedResults(report, lean.nodes)[0]
    const first = cited || choices[0]
    if (first) jump(first.id, true, next)
  }
  const height = narrow && size.height > 170 ? size.height - 48 : size.height
  const fit = graph ? Math.min(size.width / graph.width, height / graph.height, 1) : 1
  const scale = Math.max(large ? .88 : 0, fit) * view.scale
  const x = size.width / 2 - (large && center ? center.x : (graph?.width ?? 0) / 2) * scale + view.x
  const y = height / 2 - (large && center ? center.y : (graph?.height ?? 0) / 2) * scale + view.y
  return { graph, index, camera, selected, options, change, scope, x, y, scale }
}

export function Blueprint({ children }: { children: ReactNode }) {
  const { node, lean, run, jump, preview, popover, setPopover, setFocus, setScope } = useStudy()
  const [hover, setHover] = useState('')
  const [keyboard, setKeyboard] = useState(false)
  const { graph, index, camera, selected, options, change, scope, x, y, scale } = useGraph()
  if (!graph || !node) return null
  const { view, size } = camera
  const transform = `translate(${x} ${y}) scale(${scale})`
  const active = preview || (index.inputs.has(hover) ? hover : node.id)
  const trace = paths(index, active)
  const shown = new Set(graph.vertices.map(v => v.node.id))
  const hidden = [...trace.ancestors].filter(id => !shown.has(id)).length
  const count = `${graph.vertices.length} shown · ${lean.nodes.length} total`
  const percent = Math.round(view.scale * 100)
  function focusNode(offset: number) {
    const vertices = graph!.vertices
    const current = vertices.findIndex(v => v.node.id === active)
    const i = (current + offset + vertices.length) % vertices.length
    const next = vertices[i]
    camera.ref.current?.querySelectorAll<SVGGElement>('.vertex')[i]?.focus({ preventScroll: true })
    const px = x + next.x * scale, py = y + next.y * scale
    if (px < next.width / 2 || px > size.width - next.width / 2 || py < 20 || py > size.height - 20) {
      camera.pan(view.x + size.width / 2 - px, view.y + size.height / 2 - py)
    }
  }
  return <>
    <div className="bar tools">
      <Select<Scope> label="Graph scope" title={count} value={scope} options={options} onChange={change} />
      <GraphKey count={count} />{children}
    </div>
    <section className="blueprint" aria-label="Blueprint">
    <svg className="map" ref={camera.ref} aria-label="Theorem dependency graph" onPointerDown={camera.start} onPointerMove={camera.move}
      onPointerUp={camera.end} onPointerCancel={camera.end} onPointerLeave={camera.end}>
      <defs>
        <pattern id="blueprint-grid" patternUnits="userSpaceOnUse" width="24" height="24" patternTransform={transform}>
          <circle cx="12" cy="12" r={1 / Math.max(1, scale)} />
        </pattern>
        {['direct','ancestor','downstream','unrelated'].map(key => <marker id={`${key}-tip`} key={key} markerWidth="8" markerHeight="8" refX="7" refY="4" orient="auto" markerUnits="userSpaceOnUse">
          <path className={`edge ${key}`} d="M1 1L7 4L1 7" />
        </marker>)}
      </defs>
      <rect width="100%" height="100%" fill="url(#blueprint-grid)" pointerEvents="none" />
      <g transform={transform}>
        {graph.edges.map(({ from, to, path }) => {
          const kind = trace.edge(from.node.id, to.node.id)
          return <path key={`${from.node.id}:${to.node.id}`} className={`edge ${kind}`} d={path} markerEnd={`url(#${kind}-tip)`} />
        })}
        {/* Opaque backplates keep dense crossing paths out of dimmed labels. */}
        {graph.vertices.map(v => <rect key={`mask:${v.node.id}`} fill="var(--canvas)" pointerEvents="none"
          x={v.x - v.width / 2} y={v.y - v.height / 2} width={v.width} height={v.height} rx={theorem(v.node) || v.main ? 8 : 3} />)}
        {graph.vertices.map(v => {
          const n = v.node
          const description = nodeEvidence(run, lean, n)
          const label = display(`${n.id} · ${n.file} ${range(n)} · ${description}`)
          const pick = (keys: boolean) => { setKeyboard(keys); jump(n.id, true); setPopover(true) }
          const focus = () => { jump(n.id); setFocus(true) }
          const relation = active === n.id ? 'traced' : trace.ancestors.has(n.id) ? 'ancestor' : trace.descendants.has(n.id) ? 'downstream' : 'unrelated'
          const state = evidence[description]
          const kind = v.main ? 'target' : theorem(n) ? 'theorem' : 'definition'
          return <g key={n.id} role="button" tabIndex={v === (selected ?? graph.vertices[0]) ? 0 : -1}
            className={`vertex ${state} ${kind} ${relation}`} aria-label={label} aria-pressed={node.id === n.id}
            transform={`translate(${v.x} ${v.y})`} onPointerEnter={() => setHover(n.id)} onPointerLeave={() => setHover('')}
            onFocus={() => setHover(n.id)} onBlur={() => setHover('')}
            onClick={() => { if (!camera.dragged.current) pick(false) }} onDoubleClick={focus} onKeyDown={e => {
              if (e.altKey) return
              if (e.key.startsWith('Arrow')) { e.preventDefault(); focusNode(['ArrowDown','ArrowRight'].includes(e.key) ? 1 : -1) }
              if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); if (e.shiftKey) focus(); else pick(true) }
            }}>
            <title>{label}</title>
            <rect width={v.width} height={v.height} x={-v.width / 2} y={-v.height / 2} rx={kind === 'definition' ? 3 : 8} />
            <g transform={`translate(${-v.width / 2 + 8} -7)`}><StatusMark state={state} /></g>
            {v.main && <text className="target-caption" textAnchor="middle" x="6" y="-3">{theorem(n) ? 'Main theorem' : 'Main target'}</text>}
            <text textAnchor="middle" x="6" y={v.main ? 13 : 4.6}>{display(v.label)}</text>
          </g>
        })}
      </g>
    </svg>
    {hidden > 0 && <button className="hidden-inputs" onClick={() => setScope('All', active)}>
      {preview && !shown.has(preview) ? `Hidden: ${display(preview)}` : `${hidden} hidden dependenc${hidden === 1 ? 'y' : 'ies'}`}
    </button>}
    {scope === 'Path' && graph.vertices.length === 1 && node.id !== run.problem?.target_decl && <small className="path-empty">No indexed path to target</small>}
    {popover && selected && <NodePopover node={node} keyboard={keyboard} index={index}
      at={{ x: x + selected.x * scale, y: y + selected.y * scale, half: selected.width * scale / 2, height: selected.height * scale }} />}
    <div className="zoom">
      {percent !== 100 && <output>{percent}% of fit</output>}
      <Icon label="Zoom out" onClick={() => camera.zoom(.8)}><Minus /></Icon>
      <button onClick={() => graph.vertices.length > 25 ? change(scope) : camera.reset()} aria-label="Fit canvas">Fit</button>
      <Icon label="Zoom in" onClick={() => camera.zoom(1.25)}><Plus /></Icon>
    </div>
    </section>
  </>
}
