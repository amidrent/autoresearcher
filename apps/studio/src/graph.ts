import { adjacency, reachable, theorem, type Declaration } from './model.ts'

export type Scope = 'Overview' | 'Neighbors' | 'Path' | 'All' | 'Sorry' | 'Partial'
export type GraphView = { scope: Scope; center?: string; camera?: { x: number; y: number; scale: number } }
export function paths(index: ReturnType<typeof adjacency>, id: string) {
  const ancestors = reachable(index.inputs, id)
  const descendants = reachable(index.outputs, id)
  function edge(from: string, to: string) {
    if (to === id) return 'direct'
    if (ancestors.has(to)) return 'ancestor'
    if (descendants.has(from)) return 'downstream'
    return 'unrelated'
  }
  return { ancestors, descendants, edge }
}
export function partialResult(n: Declaration) {
  return theorem(n) && n.file.startsWith('Solution/') && !n.has_sorry
}
export function scoped(nodes: Declaration[], goal: Declaration | undefined, selected: Declaration, scope: Scope) {
  switch (scope) {
    case 'Overview': return overview(nodes, goal ?? selected)
    case 'Neighbors': return nodes.filter(n => n === selected || selected.deps.includes(n.id) || n.deps.includes(selected.id))
    case 'Sorry': return nodes.filter(n => n.has_sorry)
    case 'Partial': return nodes.filter(partialResult)
    case 'Path': {
      if (!goal) return [selected]
      const index = adjacency(nodes)
      const toGoal = reachable(index.inputs, goal.id)
      const fromSelection = reachable(index.outputs, selected.id)
      return nodes.filter(n => n === selected || (toGoal.has(n.id) && (selected === goal || fromSelection.has(n.id))))
    }
    case 'All': return nodes
  }
}
type Vertex = { node: Declaration; label: string; x: number; y: number; width: number; height: number; main: boolean }
type Edge = { from: Vertex; to: Vertex; path: string }

// The index is in declaration order. Summarize the closing argument and its
// most frequently cited inputs without inserting edges across omitted nodes.
function overview(nodes: Declaration[], root: Declaration) {
  if (nodes.length <= 8) return nodes
  const ancestors = new Set([root.id])
  for (const node of nodes.toReversed()) {
    if (ancestors.has(node.id)) for (const dep of node.deps) ancestors.add(dep)
  }
  const steps = nodes.filter(n => n !== root && ancestors.has(n.id) && theorem(n)).slice(-4)
  const visible = new Set([root.id, ...steps.map(n => n.id)])
  const votes = new Map<string, number>()
  for (const n of [...steps, root]) {
    for (const id of n.deps) if (!visible.has(id)) votes.set(id, (votes.get(id) ?? 0) + 1)
  }
  for (const [id] of [...votes].sort((a, b) => b[1] - a[1]).slice(0, 8 - visible.size)) visible.add(id)
  return nodes.filter(n => visible.has(n.id))
}
function rowsFor(nodes: Declaration[], compact: boolean) {
  const ranks = new Map<string, number>()
  const rows: Declaration[][] = []
  for (const n of nodes) {
    let rank = 0
    for (const dep of n.deps) rank = Math.max(rank, (ranks.get(dep) ?? -1) + 1)
    if (compact && !theorem(n) && n !== nodes.at(-1)) rank = 0
    while ((rows[rank]?.length ?? 0) >= (compact ? 3 : 7)) rank++
    ranks.set(n.id, rank)
    ;(rows[rank] ??= []).push(n)
  }
  return rows
}
function route(from: Vertex, to: Vertex, port: number) {
  if (from.y === to.y) return `M${from.x + from.width / 2},${from.y} H${to.x - to.width / 2}`
  const y = from.y + from.height / 2
  const end = to.y - to.height / 2
  const mid = (end + y) / 2
  const x = to.x + port
  return `M${from.x},${y} C${from.x},${mid} ${x},${mid} ${x},${end}`
}
function links(vertices: Vertex[], reduce: boolean) {
  const lookup = new Map(vertices.map(v => [v.node.id, v]))
  const upstream = new Map<string, Set<string>>()
  const edges: Edge[] = []
  for (const to of vertices) {
    const parents = to.node.deps.flatMap(id => lookup.get(id) ?? [])
    const indirect = new Set<string>()
    if (reduce) {
      for (const parent of parents) upstream.get(parent.node.id)?.forEach(id => indirect.add(id))
      upstream.set(to.node.id, new Set([...indirect, ...parents.map(p => p.node.id)]))
    }
    const direct = parents.filter(p => !indirect.has(p.node.id)).sort((a, b) => a.x - b.x)
    const gap = Math.min(16, (to.width - 46) / Math.max(direct.length, 1))
    direct.forEach((from, i) => {
      const offset = (i - (direct.length - 1) / 2) * gap
      edges.push({ from, to, path: route(from, to, offset) })
    })
  }
  return edges
}
export function layout(nodes: Declaration[], goal: Declaration | undefined, selected: Declaration, scope: Scope, narrow: boolean) {
  const visible = scoped(nodes, goal, selected, scope)
  const rows = rowsFor(visible, scope === 'Overview')
  const step = narrow ? 70 : scope === 'Overview' ? 94 : 78
  let width = 0
  const vertices: Vertex[] = []
  rows.forEach((row, i) => {
    const gap = narrow ? 16 : scope === 'Overview' ? (row.length === 2 ? 128 : 100) : 46
    const items: Vertex[] = row.map(node => {
      const main = node === goal
      const limit = main ? (narrow ? 18 : 24) : narrow ? (row.length > 2 ? 10 : 16) : 25
      const label = node.name.length <= limit ? node.name : `${node.name.slice(0, limit - 5)}…${node.name.slice(-4)}`
      const height = main ? 42 : theorem(node) ? 32 : 30
      const width = Math.max(main ? 134 : 88, label.length * 8 + 38)
      return { node, label, main, x: 0, y: i * step + 33, width, height }
    })
    const span = items.reduce((sum, v) => sum + v.width + gap, -gap)
    width = Math.max(width, span + 22)
    let left = -span / 2
    for (const v of items) { v.x = left + v.width / 2; left += v.width + gap; vertices.push(v) }
  })
  for (const v of vertices) v.x += width / 2
  return { vertices, edges: links(vertices, scope === 'Overview'), width, height: (rows.length - 1) * step + 66 }
}
