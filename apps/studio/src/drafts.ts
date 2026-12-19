import { message, RequestError, type HintContext } from './api.ts'
import { currentSource, sourcePath, type Anchor, type Declaration, type LeanIndex, type Run } from './model.ts'

export const intents = ['Note', 'Hint', 'Verdict'] as const
export type Intent = typeof intents[number]
export function defaultIntent(run: Pick<Run, 'running'>): Intent {
  return run.running === true ? 'Hint' : 'Note'
}
export function delivery(run: Pick<Run, 'running'>, writable: boolean) {
  if (!writable) return 'This collection is read-only.'
  return run.running === true ? 'Delivered at the next proof boundary'
    : 'No active proof — hint will only be delivered if computation resumes on this run, not on restarted children.'
}
export type Target = Anchor & { stage: number; declaration_id?: string }
export type Draft = {
  runId: string; intent: Intent; target: Target; body: string; decision?: string
  idempotencyKey?: string; busy?: boolean; error?: string; conflict?: 'source' | 'verdict'; keptFor?: string
}
export function sourceTarget(lean: LeanIndex, file: string, node?: Declaration): Target {
  const anchor = sourcePath(file) + (node ? `#${node.id}` : '')
  return { stage: file === 'Challenge.lean' ? 1 : 4, declaration_id: node?.id, anchor, revision_sha256: lean.file_digests?.[file] ?? '' }
}
export function artifactTarget(run: Run, anchor: string): Target {
  const [path] = anchor.split('#')
  return { stage: Number(path.slice(0, 2)), anchor, revision_sha256: run.files[path] ?? '' }
}
export function verdictTarget(run: Run, stage: number): Target {
  return { stage, anchor: `stage:${stage}`, revision_sha256: run.fingerprints[stage] ?? '' }
}
export function currentTarget(run: Run, lean: LeanIndex, target: Target): Target | undefined {
  const { stage, anchor, declaration_id } = target
  if (run.stages[stage - 1] === 'invalid') return
  if (anchor === `stage:${stage}`) {
    if (run.stages[stage - 1] === 'complete' && run.fingerprints[stage]) return verdictTarget(run, stage)
    return
  }
  const [path] = anchor.split('#')
  if (!path || !run.files[path] || run.integrity_issues.includes(path)) return
  if (!path.endsWith('.lean')) return artifactTarget(run, anchor)
  const file = path.slice(path.indexOf('/') + 1)
  const node = lean.nodes.find(n => n.id === declaration_id && n.file === file)
  if (declaration_id && !node) return
  if (currentSource(run, lean, file) && Object.hasOwn(lean.sources, file)) return sourceTarget(lean, file, node)
}
export function hintContext(target: Target): HintContext {
  if (!target.anchor) return { stage: target.stage }
  if (!target.revision_sha256) throw new Error('Missing source revision')
  return target
}
export function draftKey({ runId, intent, target }: Draft) {
  return JSON.stringify([runId, intent, target.stage, target.anchor, target.declaration_id, target.revision_sha256])
}
export const draftGroup = (runId: string, intent: Intent) => JSON.stringify([runId, intent])
export function editDraft(draft: Draft, body: string): Draft {
  return body === draft.body ? draft : { ...draft, body, idempotencyKey: undefined, error: undefined }
}
export function failedDraft(draft: Draft, error: unknown): Draft {
  const failed: Draft = { ...draft, busy: false, conflict: undefined, error: message(error) }
  if (!(error instanceof RequestError) || error.status !== 409) return failed
  // Only a confirmed collision should rotate the key. A lost response may
  // have followed a successful write and must replay the original request.
  if (error.code === 'idempotency_conflict') return { ...failed, idempotencyKey: undefined }
  if (draft.intent === 'Verdict' && (error.code === 'stale_revision' || error.code === 'integrity_conflict')) {
    return { ...failed, conflict: 'verdict', error: error.code === 'integrity_conflict' ? 'Artifact conflict.' : undefined }
  }
  if (error.code !== 'stale_revision') return failed
  if (!draft.target.anchor || !draft.target.revision_sha256) {
    return { ...failed, error: 'Hint rejected. Check the stage and retry.' }
  }
  return { ...failed, conflict: 'source', error: undefined }
}
export function rebindDraft(draft: Draft, target: Target): Draft {
  const next = { ...draft, target, conflict: undefined, error: undefined, keptFor: undefined }
  if (draftKey(next) !== draftKey(draft)) next.idempotencyKey = undefined
  return next
}

// The active pointer is independent of the current research selection. Picking
// a different anchor parks (rather than edits or discards) the previous draft.
export type DraftBook = { entries: Map<string, Draft>; active: Map<string, string> }
export type Change = { draft: Draft; action: 'save' | 'activate' | 'settle' | 'clear'; replace?: Draft }
export function updateDrafts(book: DraftBook, { draft, action, replace }: Change): DraftBook {
  const entries = new Map(book.entries), active = new Map(book.active)
  const key = draftKey(draft), group = draftGroup(draft.runId, draft.intent)
  if (replace) entries.delete(draftKey(replace))
  if (action === 'clear' || (action === 'save' && !draft.body && !draft.decision && !draft.conflict)) {
    entries.delete(key)
    if (key === active.get(group)) active.delete(group)
  } else {
    if (action !== 'activate') entries.set(key, draft)
    // A response from an inactive tab must not steal the current draft.
    if (action !== 'settle') active.set(group, key)
  }
  return { entries, active }
}
