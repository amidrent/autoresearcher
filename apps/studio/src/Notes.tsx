import { createContext, useContext, useEffect, useReducer, useState, type ReactNode } from 'react'
import { publishingLock } from './api'
import {
  artifactTarget, currentTarget, defaultIntent, delivery, draftGroup, draftKey, editDraft, failedDraft, hintContext, intents, rebindDraft, sourceTarget,
  updateDrafts, verdictTarget, type Change, type Draft, type DraftBook, type Intent, type Target,
} from './drafts'
import { hintThreads, stageFiles } from './evidence'
import { useArtifact, useData, useLive } from './live'
import { date, documents, excerpt, isStale, outcomeLabel, paperNames, paperPath, pretty, runPath, stages, two, type Annotation, type Verdict } from './model'
import { display } from './safety'
import { useReadingPosition, useStudy } from './study'
import { Failure, Pending, Raw, Select } from './ui'

const DraftContext = createContext<[DraftBook, (change: Change) => void] | null>(null)
export function DraftProvider({ children }: { children: ReactNode }) {
  const state = useReducer(updateDrafts, { entries: new Map(), active: new Map() })
  return <DraftContext.Provider value={state}>{children}</DraftContext.Provider>
}

function useTargets(intent: Intent) {
  const { run, lean, node, view } = useStudy()
  const targets = new Map<string, { target: Target; label: string }>()
  function add(target: Target, label: string) {
    targets.set(target.anchor, { target, label: display(label) })
  }
  if (intent === 'Verdict') {
    for (const stage of [7, 6]) if (run.stages[stage - 1] === 'complete' && run.fingerprints[stage]) {
      add(verdictTarget(run, stage), `Stage ${two(stage)} · ${stages[stage - 1]}`)
    }
    const desired = targets.get(`stage:${view.verdictStage}`)?.target ?? targets.values().next().value?.target
    return { targets, desired }
  }
  for (const n of lean.nodes) add(sourceTarget(lean, n.file, n), `${n.file.split('/').at(-1)} › ${n.name}`)
  for (const file of Object.keys(lean.sources)) add(sourceTarget(lean, file), file)
  for (const c of run.claims) add(artifactTarget(run, `${paperPath('paper.tex')}#${c.tex_label}`), `Paper › ${c.title}`)
  for (const file of documents(run)) add(artifactTarget(run, paperPath(file)), paperNames[file])
  const explicit = view.anchor && (view.anchor.anchor || intent === 'Hint') ? view.anchor : undefined
  const file = view.file || node?.file
  const selected = file && lean.sources[file] != null ? sourceTarget(lean, file, view.file ? undefined : node) : undefined
  const desired = explicit ?? selected ?? targets.values().next().value?.target
  if (desired && !targets.has(desired.anchor)) add(desired, describe(desired))
  return { targets, desired }
}
function describe(target: Target) {
  const [path, part] = target.anchor.split('#')
  const label = path.split('/').at(-1) || `Stage ${two(target.stage)}`
  return display(part ? `${label} › ${part}` : label)
}

type ReviewProps = { draft: Draft; current?: Target; apply: (target: Target) => void }

function VerdictReview({ draft, current, apply }: ReviewProps) {
  const { run, refresh } = useStudy()
  const { stage } = draft.target
  // Live invalidation keeps the old snapshot mounted during a read. Do not
  // offer its fingerprint, even if it still looks complete after a 409.
  const [before, retry] = useState(run)
  useEffect(() => { refresh() }, [before])
  if (run === before) return <p role="status">Refreshing stage evidence…</p>
  const status = `Stage ${two(stage)} · ${stages[stage - 1]} · ${outcomeLabel(run, stage - 1)}`
  if (!current) return <Failure error={`${status}. Complete evidence required. Your draft is preserved.`} retry={() => retry(run)} />
  const files = stageFiles(run, stage).map(([path]) => path.split('/').at(-1))
  return <div className="revision-notice warn">
    {draft.error ? <Failure error={`${draft.error} Your draft is preserved.`} />
      : <span role="alert">Review evidence changed. Your draft is preserved.</span>}
    <p>{status}</p>
    <details><summary>Updated stage evidence</summary>
      <p>{display(files.join(' · '))}</p>
      <pre className="scroll">{display(current.revision_sha256)}</pre>
    </details>
    <button className="link" type="button" onClick={() => apply(current)}>Review current revision</button>
  </div>
}

function SourceReview({ draft, current, apply }: ReviewProps) {
  const { run, lean, refresh, leanError } = useStudy()
  const [before, review] = useState<{ run: typeof run; lean: typeof lean }>()
  const [path, part] = draft.target.anchor.split('#')
  const source = path.endsWith('.lean')
  const file = path.slice(path.indexOf('/') + 1)
  const ready = before && run !== before.run && (!source || lean !== before.lean)
  const paper = documents(run).find(p => paperPath(p) === path)
  const resource = useArtifact(`${runPath(run.id)}/documents/${paper}`, ready && paper && paper !== 'paper.pdf' ? run.files[path] : '')
  const node = lean.nodes.find(n => n.id === draft.target.declaration_id && n.file === file)
  function text() {
    if (source) return node ? excerpt(lean.sources[file], node) : lean.sources[file]
    if (typeof resource.data !== 'string') return ''
    const claim = run.claims.find(c => c.tex_label === part)
    const line = /^L(\d+)$/.exec(part)?.[1]
    return claim ? excerpt(resource.data, claim) : resource.data.split('\n').slice(Number(line || 1) - 1).join('\n')
  }
  const readable = !paper || paper === 'paper.pdf' || typeof resource.data === 'string'
  return <div role="alert" className="revision-notice warn">
    Source changed while you were reading. Your draft is preserved.
    <button type="button" className="link" onClick={() => { review({ run, lean }); refresh() }}>Review updated source →</button>
    {before && !ready && <small>{leanError || 'Refreshing evidence…'}</small>}
    {ready && !current && <p>Anchor unavailable or evidence still changing. Check the source before retrying.</p>}
    {ready && current && (readable ? <>
      <strong>{describe(current)}</strong>
      <pre className="scroll">{display(text() || current.revision_sha256)}</pre>
      <button type="button" className="key" onClick={() => apply(current)}>Use reviewed revision</button>
    </> : <Pending {...resource} />)}
  </div>
}

function useComposer(intent: Intent) {
  const { run, lean, inspect, caps, view } = useStudy()
  const { api } = useLive()
  const [book, dispatch] = useContext(DraftContext)!
  const { targets, desired } = useTargets(intent)
  const group = draftGroup(run.id, intent)
  const fresh = (target: Target): Draft => ({ runId: run.id, target, intent, body: '' })
  const preferred = desired && fresh(desired)
  const active = book.active.get(group)
  const draft = (active && book.entries.get(active)) || (preferred && (book.entries.get(draftKey(preferred)) ?? preferred))
  function save(draft: Draft) {
    if (!view.intent) inspect({ intent })
    dispatch({ action: 'save', draft })
  }
  const other = [...book.entries.values()].filter(d => d.runId === run.id && d.intent === intent && d !== draft && (d.body || d.decision))
  function select(target: Target) {
    dispatch({ action: 'activate', draft: fresh(target) })
    inspect(intent === 'Verdict' ? { verdictStage: target.stage } : { anchor: target })
  }
  if (!draft) return
  const { target, body, decision } = draft
  const stageOnly = intent === 'Hint' && !target.anchor && target.stage === 4
  const current = currentTarget(run, lean, target)
  // A live digest change can also invalidate a draft before its first POST.
  const stale = !stageOnly && (Boolean(draft.conflict) || !current || current.revision_sha256 !== target.revision_sha256)
  const blocked = stale || draft.busy || (intent === 'Hint' && !caps.hint_writes) || (intent === 'Verdict' ? !decision : !body.trim())
  const alternate = preferred && target.anchor !== preferred.target.anchor && draft.keptFor !== draftKey(preferred) ? preferred : undefined
  function apply(next: Target) {
    const revised = rebindDraft(draft!, next)
    if (book.entries.has(draftKey(revised)) && draftKey(draft!) !== draftKey(revised)) return select(next)
    dispatch({ action: 'save', draft: revised, replace: draft })
    inspect(intent === 'Verdict' ? { verdictStage: next.stage } : { anchor: next })
  }
  async function submit() {
    if (!draft || blocked) return
    const path = runPath(run.id)
    const idempotencyKey = intent === 'Hint' ? draft.idempotencyKey ?? crypto.randomUUID() : undefined
    const pending = { ...draft, idempotencyKey, busy: true, error: undefined }
    save(pending)
    try {
      const { anchor, revision_sha256, stage } = target
      if (intent === 'Hint') await api.postHint(run.id, body, idempotencyKey!, hintContext(target))
      else if (intent === 'Note') await api.change(`${path}/annotations`, { anchor, revision_sha256, body }, 'annotations')
      else await api.change(`${path}/verdicts`, { stage, fingerprint: revision_sha256, decision, body }, 'verdicts')
      dispatch({ action: 'clear', draft: pending })
    } catch (error) {
      dispatch({ action: 'settle', draft: failedDraft(pending, error) })
    }
  }
  return { draft, targets, alternate, current, other, select, apply, save, stale, blocked, submit,
    clear: () => dispatch({ action: 'clear', draft }) }
}

function Composer({ intent }: { intent: Intent }) {
  const { run, caps, refresh } = useStudy()
  const form = useComposer(intent)
  const verdict = intent === 'Verdict'
  if (!form) return <p>{verdict ? 'Requires a complete stage 06 or 07.' : 'No source or paper to anchor yet.'}</p>
  const { draft, targets, current, other, alternate, select, save, stale } = form
  const { target, busy } = draft
  if (!targets.has(target.anchor)) targets.set(target.anchor, { target, label: describe(target) })
  const label = targets.get(target.anchor)!.label
  const subject = label.split(' › ').at(-1)
  const hint = intent === 'Hint'
  return <form className="stack" onSubmit={e => { e.preventDefault(); void form.submit() }}>
    <h3>{verdict ? 'Scientific review' : hint ? 'Mathematical hint' : target.declaration_id ? 'Notes on this theorem' : 'Notes on this section'}</h3>
    <Select searchable={!verdict} label={verdict ? 'Review stage' : 'Anchor'} value={target.anchor} disabled={busy}
      onChange={value => { if (value !== target.anchor) select(targets.get(value)!.target) }}
      options={[...targets].map(([value, entry]) => ({ value, label: entry.label, detail: verdict ? undefined : display(value) }))} />
    {other.length > 0 && <Select label="Other drafts" value="" placeholder={`Other drafts · ${other.length}`} disabled={busy}
      options={other.map(d => ({ value: draftKey(d), label: describe(d.target), detail: display(d.body.slice(0, 60)) }))}
      onChange={value => select(other.find(d => draftKey(d) === value)!.target)} />}
    {alternate && <div className="draft-anchor">
      Draft anchored to {subject}
      <button type="button" disabled={busy} onClick={() => select(alternate.target)}>Switch anchor</button>
      <button type="button" disabled={busy} onClick={() => save({ ...draft, keptFor: draftKey(alternate) })}>Keep</button>
    </div>}
    {stale && !busy && (verdict
      ? <VerdictReview key={draftKey(draft)} draft={draft} current={current} apply={form.apply} />
      : !draft.error && <SourceReview key={draftKey(draft)} draft={draft} current={current} apply={form.apply} />)}
    {verdict && <Select label="Decision" value={draft.decision ?? ''} placeholder="Select verdict" disabled={busy}
      onChange={decision => save({ ...draft, decision, error: undefined })}
      options={['approve', 'needs_revision', 'reject'].map(value => ({ value, label: pretty(value) }))} />}
    <textarea name="body" rows={4} aria-label={verdict ? 'Review comments' : hint ? 'Hint' : 'Annotation'}
      placeholder={verdict ? 'Review comments' : hint ? 'Suggest a bound or proof step…' : 'Comment on this revision…'}
      value={draft.body} required={!verdict} disabled={busy} onChange={e => save(editDraft(draft, e.target.value))} />
    {hint && <p>{delivery(run, caps.hint_writes)}</p>}
    {verdict && <small title={`Does not set attested or authorize external publication. ${publishingLock}`}>Scientific verdict only · Publication locked</small>}
    <div className="row actions">
      <button className="key" disabled={form.blocked}>{verdict ? 'Record verdict' : hint ? 'Queue hint' : 'Add note'}</button>
      {(draft.body || draft.decision) && <button type="button" disabled={busy} onClick={form.clear}>Clear draft</button>}
    </div>
    {draft.conflict !== 'verdict' && <Failure error={draft.error} retry={stale ? () => { save({ ...draft, error: undefined }); refresh() } : undefined} />}
    {target.revision_sha256 && <Raw label={stale ? 'Source & provenance' : 'Current revision · Source & provenance'} value={target} />}
  </form>
}

function History({ intent }: { intent: Intent }) {
  const { run, hints, hintsError, retryHints } = useStudy()
  const path = runPath(run.id)
  const notes = useData<Annotation[]>(intent === 'Note' ? `${path}/annotations` : '', 'annotations')
  const verdicts = useData<Verdict[]>(intent === 'Verdict' ? `${path}/verdicts` : '', 'verdicts')
  if (intent === 'Note') return notes.data ? notes.data.toReversed().map(note => <article className="entry annotation" key={note.id}>
    <strong>{display(note.anchor.split('/').at(-1)!.replace('#', ' › '))}</strong> {isStale(run, note) && <span className="warn">Stale</span>}
    <p>{display(note.body)}</p><small>Reviewer #{note.actor_id} · {date(note.created_at)}</small>
    <Raw label="Source & provenance" value={{ anchor: note.anchor, revision_sha256: note.revision_sha256 }} />
  </article>) : <Pending {...notes} />
  if (intent === 'Verdict') return verdicts.data ? verdicts.data.toReversed().map(item => <article className="entry verdict" key={item.id}>
    <strong>Stage {two(item.stage)} · {pretty(item.decision)}</strong> {item.superseded && <span className="warn">Superseded</span>}
    {item.body && <p>{display(item.body)}</p>}<small>Reviewer #{item.actor_id} · {date(item.created_at)}</small>
    <Raw label="Source & provenance" value={{ fingerprint: item.fingerprint }} />
  </article>) : <Pending {...verdicts} />
  if (!hints.length) return <Failure error={hintsError} retry={retryHints} />
  return <>
    {hintThreads(hints).map(({ id, first, last, entries }) => <article className="entry hint" key={id}>
      <div className="row"><strong>{display(first.actor_login ?? 'Unknown')}</strong><span className="grow" />
        <span className={last.status === 'acknowledged' ? 'ok' : 'muted'}>{display(last.status)}</span></div>
      {first.context && <small>{display(first.context.declaration_id || first.context.anchor || (first.context.stage ? `Stage ${two(first.context.stage)}` : ''))}</small>}
      <p>{display(first.body ?? '')}</p>
      <small>{display(entries.map(e => `${e.status} ${e.ts_utc.slice(11, 19)}${e.wave ? ` · Wave ${e.wave}` : ''}`).join(' → '))} UTC</small>
    </article>)}
    <Raw label="Delivery history" value={hints} />
  </>
}
export function Notes() {
  const { view, inspect, run } = useStudy()
  const viewport = useReadingPosition('Notes')
  const intent = view.intent ?? defaultIntent(run)
  return <div className="notes scroll" ref={viewport}>
    <nav className="modes" aria-label="Collaboration">
      {intents.map(name => <button key={name} aria-pressed={name === intent} onClick={() => inspect({ intent: name })}>{name}</button>)}
    </nav>
    <Composer intent={intent} />
    <History intent={intent} />
  </div>
}
