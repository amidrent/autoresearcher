import { ChevronLeft, ChevronRight, MessageSquarePlus } from 'lucide-react'
import { excerpt, gaps, paperPath, range, relationship, runPath, verified, type Claim, type Run } from './model'
import { artifactTarget } from './drafts'
import { useArtifact } from './live'
import { useReadingPosition, useStudy } from './study'
import { display } from './safety'
import { Axioms, Icon, Pending, Raw, Select, StatusMark } from './ui'
import { Statement } from './Reader'

function metricRows(cells: { row_key: string; expected: string }[]) {
  const rows = new Map<string, string[]>()
  for (const cell of cells) {
    if (!rows.has(cell.row_key)) rows.set(cell.row_key, [])
    rows.get(cell.row_key)!.push(display(String(cell.expected)))
  }
  return Array.from(rows.values())
}
function TableMetrics({ data }: { data: NonNullable<Run['tables']> }) {
  // The scanner accepts an arbitrary JSON object here, including partial builds.
  const valid = Array.isArray(data.tables) && data.tables.every(t => Array.isArray(t?.cells)
    && t.cells.every(c => typeof c?.row_key === 'string' && c.expected != null))
  const label = 'Paper tables & numerical evidence'
  if (!valid) return <Raw label={label} value={data} />
  return <details><summary>{label}</summary>
    {data.tables.map((t, i) => <details key={i}><summary>{display(String(t.label))} · {t.cells.length} cells</summary>
      <div className="scroll"><table><tbody>{metricRows(t.cells).map((row, j) => <tr key={j}>
        {row.map((cell, k) => <td key={k}>{cell}</td>)}
      </tr>)}</tbody></table></div>
    </details>)}
    {Array.isArray(data.scalars) && data.scalars.filter(Boolean).map((s, i) => <div className="row" key={i}><code>{display(String(s.name))}</code><span className="grow" />{display(String(s.value))}</div>)}
  </details>
}
function ClaimMap({ claim }: { claim: Claim }) {
  const { run, node, lean, read, selectClaim, compose, jump } = useStudy()
  const path = paperPath('paper.tex')
  const tex = useArtifact(`${runPath(run.id)}/documents/paper.tex`, run.files[path])
  const target = lean.nodes.find(n => n.id === claim.lean_decl)
  const relation = node && relationship(lean.nodes, node.id, claim)
  const index = run.claims.indexOf(claim)
  const choose = (i: number) => selectClaim(run.claims[i])
  return <div className="claim-map">
    <div className="row claim-nav"><h3>Paper claims</h3><span className="grow" />
      <Icon label="Previous claim" disabled={index === 0} onClick={() => choose(index - 1)}><ChevronLeft /></Icon>
      <span>{index + 1} of {run.claims.length}</span>
      <Icon label="Next claim" disabled={index === run.claims.length - 1} onClick={() => choose(index + 1)}><ChevronRight /></Icon>
      <Icon label="Annotate claim" disabled={!tex.data} onClick={() => compose('Note', artifactTarget(run, `${path}#${claim.tex_label}`))}><MessageSquarePlus /></Icon>
    </div>
    <Select searchable label="Claim" title={display(claim.title)} value={index} onChange={choose}
      options={run.claims.map((c, value) => ({ value, label: display(c.title) }))} />
    {typeof tex.data === 'string' ? <Statement text={excerpt(tex.data, claim)} paper={tex.data} /> : <Pending {...tex} />}
    {node && <p className="claim-relation"><code>{display(node.name)}</code> · {relation}{relation !== 'No indexed dependency path' && ' this claim'}</p>}
    <button className="link" title={`paper.tex · ${range(claim)}`} onClick={() => read('paper.tex', claim)}>Read theorem in paper →</button>
    <button className="link" disabled={!target} title={display(claim.lean_decl)} onClick={() => jump(claim.lean_decl)}>Open formal proof →</button>
    {run.problem?.challenge_decl && <button className="link" onClick={() => jump(run.problem!.challenge_decl)}>View frozen statement →</button>}
    <details><summary>Source &amp; provenance</summary>
      <code>{display(claim.tex_label)}</code> · paper.tex {range(claim)}
      <Raw label="claim_map.json · binding & revision" value={claim} />
    </details>
  </div>
}
export function Verify() {
  const { run, claim } = useStudy()
  const a = run.audit
  const passed = verified(run)
  const viewport = useReadingPosition('Verify')
  return <div className="verification scroll pad" ref={viewport}>
    <h3 className="row"><StatusMark state={!run.integrity_ok ? 'invalid' : passed ? 'complete' : 'partial'} />
      {!run.integrity_ok ? 'Integrity conflict' : passed ? 'Kernel and comparator passed · No proof gaps' : 'Not verified'}
    </h3>
    {!run.integrity_ok && <pre>{display(run.integrity_issues.join('\n'))}</pre>}
    {run.integrity_ok && <details><summary>Artifact integrity</summary><p>No binding conflicts detected.</p></details>}
    {a ? <>
      {!passed && <p>{[a.leanchecker_pass ? '' : 'Lean checker did not pass', a.comparator_pass ? '' : 'Comparator did not pass',
        run.stages[4] === 'invalid' ? '' : gaps(a.sorry_count)].filter(Boolean).join(' · ')}</p>}
      <Axioms names={a.axioms} />
      <Raw label="View verification receipt" value={a} />
    </> : <p>No kernel receipt available.</p>}
    {run.tables && <TableMetrics data={run.tables} />}
    {claim ? <ClaimMap claim={claim} /> : <p>No bound paper claims.</p>}
  </div>
}
