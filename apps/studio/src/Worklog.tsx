import { useLayoutEffect, useMemo, useRef, useState } from 'react'
import { ChevronDown } from 'lucide-react'
import { currentSource, date, excerpt, formatMetric, isStale, outcome, outcomeLabel, paperNames, pretty, range, receiptPassed, reviewLabel, runPath, stages, theorem, warningDeclaration, type Annotation, type Run, type Verdict, type WorkEvent } from './model'
import { hintThreads, needsAttention, prerequisites, primaryActivity, referencedResults, stageFiles, type Filter, type Thread } from './evidence'
import { partialResult } from './graph'
import { useData } from './live'
import { display } from './safety'
import { useStudy } from './study'
import { Axioms, Raw, StatusMark, Timestamp } from './ui'

export function summary(r: Run, index: number) {
  const state = r.stages[index]
  if (state === 'invalid') return 'Check artifact bindings'
  if (state === 'missing') return 'No evidence'
  switch (index) {
    case 0: return state === 'complete' ? 'Statement frozen' : 'Statement not yet frozen'
    case 1: return r.novelty?.verdict === 'NO_PRIOR_ART_FOUND' ? 'No matching result found in the novelty review'
      : pretty(r.novelty?.verdict) || 'Novelty clearance missing'
    case 2:
      if (!r.falsify) return 'Falsification receipt missing'
      if (r.falsify.checked_points == null || r.falsify.counterexamples_found == null) return 'Falsification results incomplete'
      return `${r.falsify.checked_points} cases checked · ${r.falsify.counterexamples_found} counterexamples`
    case 3:
      if (state === 'barrier') return outcome(r, index) === 'exhausted' ? 'Budget exhausted' : 'Barrier documented'
      return state === 'complete' ? 'Main theorem constructed' : 'Target open'
    case 4: return receiptPassed(r) ? 'Kernel and comparator passed · No proof gaps' : 'Verification not established'
    case 5: return r.claims.length ? `${r.claims.length} paper claim${r.claims.length === 1 ? '' : 's'} linked to the proof →` : 'Manuscript not yet bound'
    default: return state === 'partial' && !r.referee_status?.referee_verdict && !r.referee_status?.formalist_verdict
      ? 'Review evidence missing' : reviewLabel(r.referee_status)
  }
}

function Comparison() {
  const { run, lean, jump } = useStudy()
  return <details className="compare">
    <summary>Challenge vs Solution</summary>
    {[run.problem?.challenge_decl, run.problem?.target_decl].map((id, i) => {
      const n = lean.nodes.find(item => item.id === id)
      if (!n) return <p key={i}>{i ? 'Proof target' : 'Challenge'} not indexed.</p>
      return <div key={i}>
        <button className="link" onClick={() => jump(n.id)}>{display(n.file)} · {range(n)}</button>
        <pre>{display(excerpt(lean.sources[n.file], n))}</pre>
      </div>
    })}
  </details>
}
export function Checklist() {
  const { run } = useStudy()
  return <ul className="checklist">{prerequisites(run).map(({ label, ready }) =>
    <li key={label}>{ready ? '✓' : '○'} {label}</li>)}</ul>
}
export function BarrierLinks() {
  const { run, lean, events, read, explore } = useStudy()
  const report = events.find(e => e.kind === 'barrier')?.detail ?? ''
  const cited = useMemo(() => referencedResults(report, lean.nodes), [report, lean])
  const first = cited[0] ?? lean.nodes.find(partialResult)
  return <div className="barrier-links">
    {run.files['04_proof/BARRIER_REPORT.md'] && <button className="link" onClick={() => read('BARRIER_REPORT.md')}>Read barrier report →</button>}
    {first && <button className="link" title={display(first.id)} onClick={() => explore(first)}>Explore partial results →</button>}
  </div>
}
function BarrierSummary({ events }: { events: WorkEvent[] }) {
  const report = events.find(e => e.kind === 'barrier')?.detail ?? ''
  const lead = report.split(/\n\s*\n/).find(p => p.trim() && !p.startsWith('#'))
  const text = lead?.replace(/\s*\([^()]*`[a-f0-9]{64}`\)/gi, '').replaceAll('`', '')
  return <><p>{text ? display(text.slice(0, 480)) + (text.length > 480 ? '…' : '') : 'The target remains unproved.'}</p><BarrierLinks /></>
}
function ProofAdvisories({ attention }: { attention: boolean }) {
  const { run, lean, jump } = useStudy()
  return <>
    {run.optional_projection_warnings?.map(message => <p className="warn" key={message}>{display(message)}</p>)}
    {run.falsify_warnings?.map((w, i) => {
      const node = warningDeclaration(lean, w)
      return <details key={`${w.warning_id}:${i}`}>
        <summary><span className="event-state warn">SOFT_WARNING</span> · {display(w.defect_class)} · normalized margin {formatMetric(w.normalized_margin)}</summary>
        <div>{display(w.node_id)} · revision {w.node_revision} · advisory only</div>
        {w.detail && <p>{display(w.detail)}</p>}
        {node && currentSource(run, lean, node.file) && <button className="link" onClick={() => jump(node.id)}>Open {display(node.id)} →</button>}
      </details>
    })}
    {run.critic_reviews?.filter(r => !attention || r.verdict !== 'PASS').map((r, i) =>
      <details key={`${r.wave_epoch}:${r.branch_id}:${r.revision}:${i}`}>
        <summary>Pre-Lean Critic · <span className={r.verdict === 'PASS' ? 'event-state' : 'event-state warn'}>{display(r.verdict)}</span>
          {' '}· Wave {r.wave_epoch} · {display(r.branch_id)} r{r.revision}</summary>
        <p>{display(r.critic_family)} · {r.finding_count ? `${r.finding_count}: ` : ''}{display(r.summary)}</p>
      </details>)}
  </>
}
function Progress({ events }: { events: WorkEvent[] }) {
  const { run, lean, jump } = useStudy()
  const declarations = events.filter(e => e.kind === 'progress' && e.declaration)
  const steps = lean.nodes.filter(n => theorem(n) && n.file !== 'Challenge.lean').length
  return <>
    {run.waves_display > 0 && <div>Wave {run.waves_display}{run.meta?.wall_minutes != null && ` · ${run.wall_minutes} min used`}</div>}
    {run.stages[3] === 'barrier' && <BarrierSummary events={events} />}
    {events.some(e => e.kind === 'comparison') && <Comparison />}
    {declarations.length > 0 && <details>
      <summary>Explore solution declarations ({declarations.length})</summary>
      {steps > 0 && <small>{steps} theorems and lemmas</small>}
      {declarations.map(e => <details key={e.declaration}><summary>{display(e.summary)}</summary>
        <pre>{display(e.detail ?? '')}</pre><button className="link" onClick={() => jump(e.declaration!)}>Open Lean</button>
      </details>)}
    </details>}
  </>
}
function Details({ index, events }: { index: number; events: WorkEvent[] }) {
  const { run, inspect, read, jump, selectClaim, compose } = useStudy()
  if (run.stages[index] === 'missing') return <p>No artifacts for this stage yet.</p>
  if (run.stages[index] === 'invalid') return <button className="link" onClick={() => inspect({ tab: 'Verify' })}>Inspect integrity issues →</button>
  switch (index) {
    case 0: return <><p>{display(events.find(e => e.kind === 'problem')?.detail || run.problem?.statement || run.title)}</p>
      {run.problem?.challenge_decl && <button className="link" onClick={() => jump(run.problem!.challenge_decl)}>Frozen statement →</button>}</>
    case 1: return run.novelty ? <Raw label="Search and comparison" value={run.novelty} /> : <p>Prior-art search is incomplete.</p>
    case 2: return <>
      {run.stages[2] !== 'complete' && <><Checklist />
        {run.files['03_falsify/falsify.py'] && <p>Test script present.</p>}</>}
      {run.falsify?.self_test_refuted && <p>Negative control refuted.</p>}
      {run.score && <>
        {run.score.sum != null && <p>Admission score: {run.score.sum}/40</p>}
        <p>{run.stages[2] === 'complete' ? 'Admission accepted' : display(pretty(run.score.verdict))}</p>
        <Raw label="Admission scorecard" value={run.score} />
      </>}
      {run.falsify && <Raw label="Falsification receipt" value={run.falsify} />}
    </>
    case 3: return <Progress events={events} />
    case 4: return <>
      <Axioms names={run.audit?.axioms} />
      <button className="link" onClick={() => inspect({ tab: 'Verify' })}>View verification →</button>
    </>
    case 5: return <>
      {run.claims.map(c => <button key={c.tex_label} className="link" onClick={() => selectClaim(c)}>
        {display(c.title)} →
      </button>)}
      {run.files['06_paper/paper.pdf'] && <button className="link" onClick={() => read('paper.pdf')}>Read manuscript →</button>}
    </>
    default: return <>
      <div className="row actions">{(['FORMALIST_AUDIT.md', 'REFEREE_AUDIT.md', 'DEFENSE_RU.md'] as const).map(file => run.files[`07_referee/${file}`] &&
        <button className="link" key={file} onClick={() => read(file)}>{paperNames[file]} →</button>)}
      <button className="link" onClick={() => compose('Verdict', undefined, 7)}>Scientific review →</button></div>
      {run.referee_status && <Raw label="Review verdicts" value={run.referee_status} />}
    </>
  }
}

function HintThread({ thread }: { thread: Thread }) {
  const { first, last, entries } = thread
  const anchor = first.context?.declaration_id || first.context?.anchor
  return <details className="hint-thread">
    <summary>Hint · {display(last.status)} {anchor && <code title={display(first.context?.anchor || anchor)}>{display(anchor)}</code>}
      <span>{display(first.body ?? '').slice(0, 120)}</span>
    </summary>
    {entries.map((entry, i) => <div key={i}>{display(entry.status)} <Timestamp iso={entry.ts_utc} /></div>)}
    <Raw label="Delivery details" value={entries} />
  </details>
}
function StageEvent({ number, filter, threads, verdicts, open, toggle }: {
  number: number; filter: Filter; threads: Thread[]; verdicts: Verdict[]; open: boolean; toggle: () => void
}) {
  const { run, events } = useStudy()
  const index = number - 1
  const state = outcome(run, index)
  const times = [undefined, run.novelty?.checked_at, run.falsify?.executed_at, undefined, run.audit?.timestamp_utc]
  const exception = ['invalid', 'partial', 'barrier', 'exhausted', 'review'].includes(state)
  const badge = exception ? outcomeLabel(run, index) : undefined
  const takeaway = summary(run, index)
  const hints = threads.length ? `${threads.length} hint${threads.length === 1 ? '' : 's'}` : ''
  const files = stageFiles(run, number)
  return <details className={`event ${state}`} data-stage={number} open={open}>
    <summary onClick={e => { e.preventDefault(); toggle() }}>
      <StatusMark state={state} /><strong>{stages[index]}</strong>
      <span className="takeaway">{display([takeaway !== badge && takeaway, hints].filter(Boolean).join(' · '))}</span>
      {badge && <span className={state === 'review' || state === 'exhausted' ? 'event-state warn' : 'event-state'}>{badge}</span>}
      <Timestamp iso={times[index]} /><ChevronDown />
    </summary>
    <div className="event-content">
      {number === 4 && <ProofAdvisories attention={filter === 'Needs attention'} />}
      {threads.map(thread => <HintThread key={thread.id} thread={thread} />)}
      {verdicts.map(v => <p key={v.id}>Verdict: {display(pretty(v.decision))} {v.superseded && '· Superseded'} · {date(v.created_at)}</p>)}
      {(filter !== 'Needs attention' || needsAttention(run, number)) && <Details index={index} events={events.filter(e => e.stage === number)} />}
      {files.length > 0 && <Raw label="Evidence details" value={Object.fromEntries(files)} />}
    </div>
  </details>
}

export function Worklog({ filter, reveal }: { filter: Filter; reveal?: { stage: number } }) {
  const { run, events, hints, hintsError, retryHints } = useStudy()
  const path = runPath(run.id)
  const verdicts = useData<Verdict[]>(`${path}/verdicts`, 'verdicts').data ?? []
  const notes = useData<Annotation[]>(`${path}/annotations`, 'annotations').data ?? []
  const log = useRef<HTMLDivElement>(null)
  const [manual, setManual] = useState<Partial<Record<Filter, Set<number>>>>({})
  const threads = hintThreads(hints).filter(t => filter === 'All' || (filter === 'Needs attention' && t.last.status !== 'acknowledged'))
  const reviews = verdicts.filter(v => filter !== 'Needs attention' || v.superseded)
  const changes = notes.filter(n => filter !== 'Evidence' && isStale(run, n))
  const numbers = stages.map((_, i) => i + 1)
  const proofActivity = threads.length || run.falsify_warnings?.length || run.optional_projection_warnings?.length
    || run.critic_reviews?.some(r => filter !== 'Needs attention' || r.verdict !== 'PASS')
  const missing = numbers.filter(n => run.stages[n - 1] === 'missing' && !(n === 4 && proofActivity) && !reviews.some(v => v.stage === n))
  const shown = numbers.filter(n => filter === 'Needs attention'
    ? needsAttention(run, n) || (n === 4 && proofActivity) || reviews.some(v => v.stage === n) : !missing.includes(n)).reverse()
  const primary = primaryActivity(run)
  const active = run.running === true && filter === 'All'
  const open = manual[filter] ?? new Set([(primary === 0 && active) || shown.includes(primary) ? primary : shown[0]])
  useLayoutEffect(() => {
    if (!reveal) return
    const row = log.current?.querySelector<HTMLDetailsElement>(`[data-stage="${reveal.stage}"]`)
    if (!row) return
    const group = row.closest<HTMLDetailsElement>('.without-evidence')
    if (group) group.open = true
    setManual(old => ({ ...old, All: new Set([reveal.stage]) }))
    row.scrollIntoView({ block: 'start' })
  }, [reveal])
  function toggle(number: number) {
    const next = new Set(open)
    if (next.has(number)) next.delete(number)
    else next.add(number)
    setManual({ ...manual, [filter]: next })
  }
  const row = (n: number) => <StageEvent key={n} number={n} filter={filter} threads={n === 4 ? threads : []}
    verdicts={reviews.filter(v => v.stage === n)} open={open.has(n)} toggle={() => toggle(n)} />
  return <div className="scroll events" ref={log}>
    {active && <details className="entry" open={open.has(0)}>
      <summary onClick={e => { e.preventDefault(); toggle(0) }}>Computation active</summary>Execution stage not reported.
    </details>}
    {hintsError && filter !== 'Evidence' && <button onClick={retryHints}>Hint history unavailable · Retry</button>}
    {changes.map(n => <p key={n.id} className="entry">Note on an earlier revision · {display(n.anchor)}</p>)}
    {shown.map(row)}
    {filter === 'All' && events.filter(e => e.kind === 'owner_action').reverse().map((e, i) => <div key={i} className="entry row">
      {display(pretty(e.summary))}<span className="grow" /><Timestamp iso={e.ts_utc} />
    </div>)}
    {filter === 'All' && missing.length > 0 && <details className="without-evidence">
      <summary>{missing.length} stage{missing.length === 1 ? '' : 's'} without evidence</summary>
      {missing.map(row)}
    </details>}
    {!shown.length && !changes.length && filter !== 'All' && <p className="pad">{filter === 'Evidence' ? 'No evidence yet.' : 'Nothing needs attention.'}</p>}
  </div>
}
