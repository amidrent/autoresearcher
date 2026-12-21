import type { HintContext, LeanNode, LeanSnapshot, RefereeStatus } from './api.ts'

export type Role = 'owner' | 'advisor'
export type User = { id: number; login: string; role: Role; disabled: boolean }
export type Session = { user: User; csrf_token: string }
export type Budget = { max_waves: number; max_wall_minutes: number }
export type Capabilities = { mode: string; stages: string[]; hint_writes: boolean }
export type Stage = 'missing' | 'partial' | 'complete' | 'invalid' | 'barrier'
export type RunList = { runs: Summary[]; capabilities: Capabilities }
export interface Summary {
  id: string; title: string; track: string; stages: Stage[]; running: boolean; parent_run_id?: string
  referee_status?: RefereeStatus
  waves_display: number; wall_minutes: number; sorry_count: number; budget_cap: Budget; effective_budget: Budget
  historical_complete: boolean; integrity_ok: boolean; integrity_issues: string[]; eligible_for_new_compute: boolean
}
export type Span = { start: number; end: number }
export type Declaration = LeanNode
export type Claim = Span & { paper_claim_id: string; title: string; tex_label: string; lean_decl: string; audit_receipt_sha256: string }
export type LeanIndex = LeanSnapshot & { claims: Claim[] }
export interface FalsifyWarningProjection {
  warning_id: string; branch_id: string; node_id: string; node_revision: number; lean_statement_sha256: string
  defect_class: string; normalized_margin: number; detail: string; mapped_decl: string
}
export interface CriticReviewProjection {
  wave_epoch: number; branch_id: string; revision: number; verdict: string; critic_family: string
  finding_count: number; summary: string
}
export interface OpenProverModelProjection {
  model_id: string; model_revision_sha: string; gpu: string; effective_dtype: string
  calls: number; verified_leaves: number; cumulative_cu: number
}
export interface OpenProverSummary {
  models: OpenProverModelProjection[]; total_colab_cu: number; colab_calls: number; colab_verified_leaves: number
}
export interface Run extends Summary {
  files: Record<string, string>; fingerprints: Record<number, string>; claims: Claim[]
  falsify_warnings?: FalsifyWarningProjection[]
  critic_reviews?: CriticReviewProjection[]
  open_prover_summary?: OpenProverSummary
  optional_projection_warnings?: string[]
  problem: { challenge_decl: string; target_decl: string; statement: string } | null
  novelty: { verdict: string; checked_at: string; search: string; comparison: string } | null
  score: { verdict: string; sum: number } | null
  falsify: { checked_points: number; counterexamples_found: number; self_test_refuted: boolean; executed_at: string } | null
  meta: { status: string; wall_minutes?: number } | null
  audit: {
    status: string; comparator_pass: boolean; leanchecker_pass: boolean; axioms: string[]; elapsed_ms: number
    sorry_count?: number; lean_version: string; timestamp_utc: string; solution_files?: { path: string; sha256: string }[]
  } | null
  tables: {
    tables: { label: string; cells: { row_key: string; col: number; expected: string }[] }[]
    scalars: { name: string; value: string }[]
  } | null
  formalist: { verdict: string } | null
  referee: { verdict: string } | null
}
export type WorkEvent = {
  kind: string; stage?: number; summary: string; detail?: string; ts_utc?: string; hint_id?: string; wave?: number; declaration?: string
}
export type Hint = {
  hint_id: string; actor_login?: string; body?: string; status: 'queued' | 'delivered' | 'acknowledged'; wave: number; ts_utc: string
  context?: HintContext
}
type Entry = { id: number; actor_id: number; created_at: number; body: string }
export type Anchor = { anchor: string; revision_sha256: string }
export type Annotation = Entry & Anchor
export type Proposal = Entry & { title: string; promoted: boolean }
export type Verdict = Entry & { stage: number; decision: string; fingerprint: string; superseded: boolean }
export type Audit = { id: number; event: string; created_at: number; actor_id?: number; target_id?: number; run_id?: string; hint_id?: string }

export const modes = ['Split', 'Graph', 'Activity'] as const
export type Mode = typeof modes[number]
export const tabs = ['Lean', 'Verify', 'Paper', 'Notes'] as const
export type Tab = typeof tabs[number]
export const stages = ['Intake', 'Novelty', 'Falsify', 'Proof', 'Verify', 'Paper', 'Referee']
export const two = (n: number) => String(n).padStart(2, '0')
export const formatMetric = (n: number) => Number.isFinite(n) ? String(n) : '—'
export const stageNumber = (run: Summary) => run.stages.findLastIndex(s => s !== 'missing') + 1
export const range = (span: Span) => `L${span.start}–${span.end}`
export const excerpt = (source: string, span: Span) => source.split('\n').slice(span.start - 1, span.end).join('\n')
export const pretty = (s = '') => s.slice(0, 1).toUpperCase() + s.slice(1).toLowerCase().replaceAll('_', ' ').replace('arxiv', 'arXiv')
export const date = (seconds: number) => new Date(seconds * 1000).toISOString().slice(0, 16).replace('T', ' ') + ' UTC'
export const runPath = (id: string) => `/runs/${encodeURIComponent(id)}`
export const sourcePath = (file: string) => (file === 'Challenge.lean' ? '01_intake/' : '04_proof/') + file
export const theorem = (node: Declaration) => ['lemma', 'theorem'].includes(node.kind)
export const papers = {
  'DEFENSE_RU.md': '07_referee', 'paper.pdf': '06_paper', 'paper.tex': '06_paper',
  'FORMALIST_AUDIT.md': '07_referee', 'REFEREE_AUDIT.md': '07_referee', 'BARRIER_REPORT.md': '04_proof',
}
export type Paper = keyof typeof papers
export const paperNames: Record<Paper, string> = {
  'DEFENSE_RU.md': 'Defense brief · RU', 'paper.pdf': 'Manuscript', 'paper.tex': 'Paper source',
  'FORMALIST_AUDIT.md': 'Formal review', 'REFEREE_AUDIT.md': 'Referee report', 'BARRIER_REPORT.md': 'Proof barrier',
}
export const paperPath = (name: Paper) => `${papers[name]}/${name}`
export const documents = (run: Run) => (Object.keys(papers) as Paper[]).filter(name => run.files[paperPath(name)])

export function code(run: Pick<Summary, 'id'>) {
  const slug = run.id.replace(/^\d{4}-\d\d-/, '')
  const series = slug.match(/^([a-z]+)-t(\d+)(?:-|$)/i)
  const suffix = slug.match(/(?:-r\d+)+$/)?.[0] ?? ''
  if (series) return `${series[1].toUpperCase()} T-${series[2]}${suffix}`
  return slug.replace(/^(moonshot|wave\w+)-/, '').split('-').map(s => s.length === 2 ? s.toUpperCase() : pretty(s)).join(' ')
}

export const completed = (run: Summary) => run.stages.filter(s => s === 'complete').length
const stageLabel = {
  complete: 'Complete', partial: 'Incomplete', missing: 'No evidence', invalid: 'Integrity conflict', barrier: 'Barrier',
  review: 'Review recorded', running: 'Computation active', approved: 'Approved', exhausted: 'Budget exhausted',
}
export type Outcome = keyof typeof stageLabel

// Review artifacts can be complete without either reviewer endorsing the result.
export function reviewLabel(review?: RefereeStatus) {
  const verdicts = [review?.formalist_verdict, review?.referee_verdict]
  if (verdicts.some(v => v === 'REJECT' || v === 'REJECTED')) return 'Rejected'
  if (verdicts.includes('NEEDS_MAJOR_REVISION')) return 'Major revision requested'
  if (verdicts.includes('NEEDS_MINOR_REVISION')) return 'Minor revision requested'
  if (verdicts.some(v => v === 'REQUEST_CHANGES' || v === 'NEEDS_REVISION' || v === 'CHANGES_REQUESTED')) return 'Changes requested'
  if (review?.referee_verdict === 'READY_FOR_ARXIV') return 'Referee recommends submission'
  if (review?.approved !== true) return 'Review recorded'
  return review.referee_verdict === 'APPROVED_FOR_ARCHIVE' ? 'Approved for archive' : 'Approved'
}
// The scanner groups a documented obstruction and an exhausted budget under
// one artifact state. Only the detail payload can distinguish them.
type StageSnapshot = Summary & Partial<Pick<Run, 'meta' | 'files' | 'falsify'>>
export function outcome(run: StageSnapshot, index: number): Outcome {
  const stage = run.stages[index]
  if (index === 3 && stage === 'barrier' && !run.files?.['04_proof/BARRIER_REPORT.md'] &&
    (run.meta?.status === 'budget_exhausted' || run.meta?.status === 'exhausted')) return 'exhausted'
  if (index !== 6 || stage !== 'complete') return stage
  return run.referee_status?.approved === true ? 'approved' : 'review'
}
export function outcomeLabel(run: StageSnapshot, index: number) {
  const state = outcome(run, index)
  return state === 'review' ? reviewLabel(run.referee_status) : stageLabel[state]
}
export function status(run: Summary) {
  if (!run.integrity_ok) return 'Conflict'
  if (run.stages.includes('barrier')) return 'Blocked'
  if (run.running === true) return 'Running'
  if (run.stages.includes('partial')) return 'Incomplete'
  if (outcome(run, 6) === 'review') return 'Review'
  if (run.historical_complete) return 'Verified'
  return run.stages[2] === 'complete' ? 'Admitted' : 'Pending'
}
export function progress(run: StageSnapshot) {
  const at = (state: Stage) => stages[run.stages.indexOf(state)]
  if (!run.integrity_ok) return at('invalid') ? `Invalid at ${at('invalid')} · Check evidence` : 'Integrity conflict'
  if (outcome(run, 3) === 'exhausted') return stageLabel.exhausted
  if (at('barrier')) return `${at('barrier')} blocked`
  if (run.running === true) return 'Computation active'
  if (run.stages[2] === 'partial' && run.falsify === null) return 'Falsification receipt missing'
  if (at('partial')) return `${at('partial')} incomplete`
  if (outcome(run, 6) === 'review') return reviewLabel(run.referee_status)
  if (run.historical_complete) return 'Kernel verified'
  if (run.stages[2] === 'complete' && run.stages[3] === 'missing') return 'Awaiting proof · Admitted'
  return at('missing') ? `Awaiting ${at('missing')}` : `${completed(run)}/${stages.length} stages complete`
}

export function gaps(count?: number) {
  if (count == null || !Number.isInteger(count) || count < 0) return ''
  return count === 0 ? 'No proof gaps' : `${count} proof gap${count === 1 ? '' : 's'}`
}
export function receiptPassed(run: Run) {
  const a = run.audit
  return run.stages[4] === 'complete' && a?.status === 'verified'
    && a.comparator_pass === true && a.leanchecker_pass === true && a.sorry_count === 0
}
export function verified(run: Run) {
  return run.integrity_ok && run.historical_complete && receiptPassed(run)
}
export function currentSource(run: Run, lean: LeanIndex, file: string) {
  const digest = lean.file_digests?.[file]
  const path = sourcePath(file)
  return digest && digest === run.files[path] && !run.integrity_issues.includes(path) ? digest : undefined
}
// The scanner only maps the current graph revision. Never infer a link from
// the historical node_id, or from a short name shared by two declarations.
export function warningDeclaration(lean: LeanIndex, { mapped_decl }: FalsifyWarningProjection) {
  if (!mapped_decl) return
  const exact = lean.nodes.find(n => n.id === mapped_decl)
  if (exact) return exact
  const matches = lean.nodes.filter(n => n.name === mapped_decl)
  if (matches.length === 1) return matches[0]
}
export function nodeEvidence(run: Run, lean: LeanIndex, node: Declaration) {
  const digest = currentSource(run, lean, node.file)
  if (node.has_sorry) return 'Contains sorry'
  if (!digest) return 'Unverified source'
  if (outcome(run, 3) === 'barrier') {
    const target = run.problem?.target_decl
    if (node.id === target || (node.id === run.problem?.challenge_decl && !lean.nodes.some(n => n.id === target))) return 'Barrier'
  }
  if (node.file === 'Challenge.lean' && run.stages[0] === 'complete') return 'Frozen definition'
  if (verified(run) && run.audit?.solution_files?.some(f => f.path === node.file && f.sha256 === digest)) return 'Included in verified solution'
  return 'Unverified source'
}
export function restartMessage(running: boolean, existing: boolean) {
  const stop = running === true ? 'Restart will interrupt the active computation. ' : ''
  return stop + (existing ? 'The current evidence will be preserved. Restart creates a child run requiring a new admission.'
    : 'The selected stage will start if the intake is still fresh. Otherwise a child run will be created requiring admission.')
}

// An upstream lemma supports a mapped declaration; it isn't itself a paper claim.
export function adjacency(nodes: Declaration[]) {
  const inputs = new Map(nodes.map(n => [n.id, n.deps]))
  const outputs = new Map(nodes.map(n => [n.id, [] as string[]]))
  for (const n of nodes) for (const dep of n.deps) outputs.get(dep)?.push(n.id)
  return { inputs, outputs }
}
export function reachable(edges: Map<string, string[]>, id: string) {
  const reached = new Set([id])
  for (const key of reached) for (const next of edges.get(key) ?? []) reached.add(next)
  return reached
}
export function consumers(nodes: Declaration[], id: string) {
  return reachable(adjacency(nodes).outputs, id)
}
export function relationship(nodes: Declaration[], id: string, claim: Claim) {
  if (!nodes.some(n => n.id === id)) return 'No indexed dependency path'
  if (claim.lean_decl === id) return 'Directly proves'
  return consumers(nodes, id).has(claim.lean_decl) ? 'Used by the proof of' : 'No indexed dependency path'
}
export function related(nodes: Declaration[], claims: Claim[], id: string) {
  const reached = consumers(nodes, id)
  // Prefer a topical title only among actual mapped proofs. This affects
  // reading order, never the binding or reachability of a paper claim.
  const terms = id.split('.').at(-1)!.split(/_|(?=[A-Z])/).filter(w => w.length > 3)
  const relevant = (c: Claim) => terms.some(w => c.title.toLowerCase().includes(w.toLowerCase()))
  return claims.filter(c => reached.has(c.lean_decl)).sort((a, b) => Number(relevant(b)) - Number(relevant(a)))
}

export function isStale(run: Run, note: Anchor) {
  const [path] = note.anchor.split('#')
  if (/^0[1-7]_/.test(path)) return run.files[path] !== note.revision_sha256 || run.integrity_issues.includes(path)
  return ![...Object.values(run.files), ...Object.values(run.fingerprints)].includes(note.revision_sha256)
}
