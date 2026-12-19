import { partialResult } from './graph.ts'
import { outcome, receiptPassed, two, type Capabilities, type Declaration, type Hint, type Run } from './model.ts'

export const filters = ['All', 'Needs attention', 'Evidence'] as const
export type Filter = typeof filters[number]

export function prerequisites(run: Run) {
  const has = (file: string) => Boolean(run.files[file]) && !run.integrity_issues.includes(file)
  return [
    { label: 'Frozen statement', ready: run.stages[0] === 'complete' && has('01_intake/Challenge.lean') },
    { label: 'Novelty clearance', ready: run.stages[1] === 'complete' && has('02_novelty/novelty-clearance.json') },
    { label: 'Falsification receipt', ready: Boolean(run.falsify) && has('03_falsify/falsification_receipt.json') },
    { label: 'Admission decision', ready: Boolean(run.score) && has('03_falsify/admission_scorecard.json') },
  ]
}

// One-based evidence stages. Zero denotes a run-level computation, never a
// guessed active stage: the server supplies a boolean, not an execution cursor.
export function primaryActivity(run: Run) {
  const conflict = run.stages.indexOf('invalid')
  if (conflict >= 0) return conflict + 1
  if (run.stages[3] === 'barrier') return 4
  if (run.audit && !receiptPassed(run)) return 5
  if (run.running === true) return 0
  const partial = run.stages.indexOf('partial')
  return partial < 0 ? run.stages.lastIndexOf('complete') + 1 : partial + 1
}
export function needsAttention(run: Run, stage: number) {
  if (['invalid', 'barrier', 'partial'].includes(run.stages[stage - 1])) return true
  if (stage === 5 && run.audit) return !receiptPassed(run)
  if (stage === 7 && outcome(run, 6) === 'review') return true
  return run.stages.indexOf('missing') + 1 === stage && !run.stages.includes('barrier')
}
export function stageFiles(run: Run, stage: number) {
  return Object.entries(run.files).filter(([path]) => path.startsWith(`${two(stage)}_`))
}

export function hintThreads(events: Hint[]) {
  const history = new Map<string, Hint[]>()
  for (const event of events) {
    const thread = history.get(event.hint_id) ?? []
    thread.push(event)
    history.set(event.hint_id, thread)
  }
  return Array.from(history, ([id, entries]) => ({ id, entries, first: entries[0], last: entries.at(-1)! })).reverse()
}
export type Thread = ReturnType<typeof hintThreads>[number]

// Only link actual inline references in the report, never an inferred or
// ambiguous name. Keep report order so the opening result is easy to find.
export function referencedResults(report: string, nodes: Declaration[]) {
  const matches = new Set<Declaration>()
  for (const [, name] of report.matchAll(/`([^`\n]+)`/g)) {
    const candidates = nodes.filter(n => n.id === name || n.name === name)
    if (candidates.length === 1 && partialResult(candidates[0])) matches.add(candidates[0])
  }
  return [...matches]
}

export const stageNames: Record<string, string> = { admit: 'Evaluate admission', 'proof-run': 'Start proof', 'paper-run': 'Build paper' }
export function availability(run: Run, caps: Capabilities, stage: string) {
  const existing = ['04_proof/wave_state.json', '04_proof/run_meta.json', '04_proof/guard_state.json', '05_verify/audit-receipt.json'].some(path => run.files[path])
  const unavailable = caps.mode === 'readonly' ? 'Read-only runner.' : ''
  const invalid = !run.integrity_ok ? 'Resolve the integrity conflict first.' : run.stages[0] !== 'complete' ? 'Frozen intake required.' : ''
  const proof = stage === 'proof-run' && !run.eligible_for_new_compute
    ? existing ? 'Existing proof output. Restart creates a child run.' : run.stages[2] !== 'complete' ? 'Admission required.' : 'Check clearance and eligibility.' : ''
  const admission = stage === 'admit' && (run.stages[1] !== 'complete' || !run.falsify) ? 'Novelty clearance and falsification receipt required.' : ''
  const paper = stage === 'paper-run' && !receiptPassed(run) ? 'Passing verification required.' : ''
  const blocked = unavailable || invalid || proof || admission || paper || (!caps.stages.includes(stage) ? 'Stage unavailable on this runner.' : '')
  return {
    existing,
    start: blocked || (run.running ? 'Computation already active.' : ''),
    stop: unavailable || (!run.running ? 'No active computation.' : ''),
    restart: existing ? unavailable || invalid : blocked,
  }
}

export function confirmationKey(run: Run, caps: Capabilities, stage: string, action: string) {
  const policy = availability(run, caps, stage)
  return JSON.stringify([run.id, stage, action, run.running, policy, run.effective_budget, run.fingerprints])
}
