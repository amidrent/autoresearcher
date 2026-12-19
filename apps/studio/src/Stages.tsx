import { useEffect, useLayoutEffect, useRef, useState } from 'react'
import { X } from 'lucide-react'
import { artifactTarget, currentTarget, sourceTarget } from './drafts'
import { stageFiles } from './evidence'
import { useLive } from './live'
import { outcome, outcomeLabel, paperNames, receiptPassed, stages, two, type Run } from './model'
import { StageControls } from './Owner'
import { display } from './safety'
import { useStudy } from './study'
import { Icon, Raw, StatusMark } from './ui'
import { BarrierLinks, Checklist, summary } from './Worklog'

export function StagePreview({ index }: { index: number }) {
  const { run } = useStudy()
  const [visible, show] = useState(false)
  useEffect(() => {
    const timer = window.setTimeout(() => show(true), 250)
    return () => window.clearTimeout(timer)
  }, [])
  return visible && <span role="tooltip" className="stage-preview">
    <strong>{stages[index]} · {outcomeLabel(run, index)}</strong>{display(summary(run, index))}
  </span>
}

function Evidence({ stage, run }: { stage: number; run: Run }) {
  if (stage <= 3 || (stage === 4 && run.stages[2] !== 'complete')) return <>
    <Checklist />
    {stage === 3 && run.files['03_falsify/falsify.py'] && <p>Test script present.</p>}
    {stage === 2 && run.novelty && <Raw label="Search and comparison" value={run.novelty} />}
    {stage === 3 && run.score && <Raw label="Admission decision" value={run.score} />}
    {stage === 3 && run.falsify && <Raw label="Falsification receipt" value={run.falsify} />}
  </>
  const checks = [
    [['Admission accepted', run.stages[2] === 'complete'], ['Solution source', Object.keys(run.files).some(p => p.startsWith('04_proof/Solution/'))], ['Verification receipt', receiptPassed(run)]],
    [['Lean checker passed', run.audit?.leanchecker_pass], ['Comparator passed', run.audit?.comparator_pass], ['No proof gaps', run.audit?.sorry_count === 0]],
    [['Kernel verified', receiptPassed(run)], ['Manuscript', run.files['06_paper/paper.pdf']], ['Claim bindings', run.claims.length]],
    [['Paper complete', run.stages[5] === 'complete'], ['Formal review', run.formalist], ['Referee report', run.referee]],
  ][stage - 4]
  return <ul className="checklist">{checks.map(([name, present]) =>
    <li key={String(name)}>{present && run.stages[stage - 1] !== 'invalid' ? '✓' : '○'} {String(name)}</li>)}</ul>
}
function Inspection({ stage }: { stage: number }) {
  const { run, lean, jump, read, inspect } = useStudy()
  const main = lean.nodes.find(n => n.id === run.problem?.target_decl)
  const challenge = lean.nodes.find(n => n.id === run.problem?.challenge_decl)
  return <div className="actions row">
    {stage >= 4 && main && <button className="link" onClick={() => jump(main.id)}>Open main theorem</button>}
    {stage <= 4 && challenge && <button className="link" onClick={() => jump(challenge.id)}>View frozen statement</button>}
    {(stage >= 4 || !run.integrity_ok) && <button className="link" onClick={() => inspect({ tab: 'Verify' })}>View verification</button>}
    {stage >= 6 && run.files['06_paper/paper.pdf'] && <button className="link" onClick={() => read('paper.pdf')}>Read manuscript</button>}
    {stage === 7 && (['FORMALIST_AUDIT.md','REFEREE_AUDIT.md'] as const).map(file => run.files[`07_referee/${file}`] &&
      <button className="link" key={file} onClick={() => read(file)}>{paperNames[file]}</button>)}
  </div>
}
function Collaboration({ stage }: { stage: number }) {
  const { run, lean, compose, caps } = useStudy()
  if (stage === 6 || stage === 7) {
    const ready = run.stages[stage - 1] === 'complete' && Boolean(run.fingerprints[stage])
    return <div className="row actions">
      <button className="key" disabled={!ready} onClick={() => compose('Verdict', undefined, stage)}>Record verdict</button>
      {!ready && <small>Requires complete stage {two(stage)} evidence.</small>}
    </div>
  }
  if (stage !== 4) return null
  const main = lean.nodes.find(n => n.id === run.problem?.target_decl)
  const report = '04_proof/BARRIER_REPORT.md'
  const path = run.files[report] ? report : stageFiles(run, stage).find(([path]) => !path.endsWith('.lean'))?.[0]
  const target = main ? sourceTarget(lean, main.file, main) : path ? artifactTarget(run, path) : undefined
  const hint = target ?? { stage, anchor: '', revision_sha256: '' }
  const stale = target !== undefined && !currentTarget(run, lean, target)
  return <div className="row actions">
    <button className="key" disabled={!target || stale} onClick={() => compose('Note', target)}>Add note</button>
    <button className="key" disabled={!caps.hint_writes || stale} onClick={() => compose('Hint', hint)}>Queue hint</button>
    {!caps.hint_writes && <small>Hint queue is read-only.</small>}
  </div>
}

export function StageDetail({ stage, dismiss, showActivity, choose }: {
  stage: number; dismiss: () => void; showActivity: (stage: number) => void; choose: (id: string) => void
}) {
  const { run, caps, refresh } = useStudy()
  const { user } = useLive()
  const ref = useRef<HTMLElement>(null)
  useLayoutEffect(() => {
    const rail = document.activeElement
    if (rail instanceof HTMLElement && rail.matches(':focus-visible')) ref.current?.focus({ preventScroll: true })
    function outside(e: PointerEvent) {
      if (e.target instanceof Element && !e.target.closest('.stage-detail,.stage-rail nav')) dismiss()
    }
    document.addEventListener('pointerdown', outside)
    return () => document.removeEventListener('pointerdown', outside)
  }, [stage])
  const index = stage - 1
  const files = stageFiles(run, stage)
  return <section ref={ref} className="stage-detail scroll" tabIndex={-1} aria-label="Stage detail">
    <div className="row">
      <h2>{two(stage)} {stages[index]}</h2>
      <StatusMark state={outcome(run, index)} /><span>{outcomeLabel(run, index)}</span><span className="grow" />
      <Icon label="Close stage detail" onClick={dismiss}><X /></Icon>
    </div>
    <p>{display(summary(run, index))}</p>
    <Evidence stage={stage} run={run} />
    {stage === 4 && run.stages[3] === 'barrier' && <BarrierLinks />}
    <Inspection stage={stage} />
    <div className="row actions">
      <button className="link" onClick={() => showActivity(stage)}>Show in activity</button>
      {files.length > 0 && <Raw label="Evidence details" value={Object.fromEntries(files)} />}
    </div>
    <Collaboration stage={stage} />
    {user.role === 'owner' && <StageControls number={stage} run={run} caps={caps} choose={choose} refresh={refresh} />}
  </section>
}
