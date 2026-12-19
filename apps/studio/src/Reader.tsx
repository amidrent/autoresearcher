import { createContext, useContext, useEffect, useLayoutEffect, useMemo, useRef, useState, type RefObject } from 'react'
import { ChevronLeft, ChevronRight, MessageSquarePlus } from 'lucide-react'
import katex from 'katex'
import { useArtifact } from './live'
import { documents, paperNames, paperPath, runPath, type Paper } from './model'
import { artifactTarget } from './drafts'
import { referencedResults } from './evidence'
import { markdownBlocks, texOutline, type Heading } from './outline'
import { useReadingPosition, useStudy } from './study'
import { display, inlineParts } from './safety'
import { paperMacros, renderMath, statementBody, type Macros } from './math'
import { Icon, Pending, Select } from './ui'

const Definitions = createContext<Macros>({})
function MathText({ tex, block }: { tex: string; block: boolean }) {
  const ref = useRef<HTMLSpanElement>(null)
  const macros = useContext(Definitions)
  const [fallback, setFallback] = useState(false)
  const [source, show] = useState(false)
  useLayoutEffect(() => {
    const el = ref.current!
    el.classList.remove('math-fallback')
    try {
      let attempts = 0
      renderMath(tex, block, macros, (source, options) => { attempts++; katex.render(source, el, options) })
      setFallback(attempts > 1)
      show(false)
      // Preserve accessible MathML without duplicating the raw TeX in copied text.
      el.querySelector('annotation[encoding="application/x-tex"]')?.remove()
    } catch {
      el.textContent = 'Formula unavailable'
      el.classList.add('math-fallback')
      setFallback(true)
    }
  }, [tex, block, macros])
  return <><span className={block ? 'formula block' : 'formula'} ref={ref} />
    {fallback && <><button className="math-source" aria-expanded={source} onClick={() => show(!source)}>{source ? 'Hide source' : 'View source'}</button>
      {source && <code>{display(tex)}</code>}</>}
  </>
}
const ReportLinks = createContext(new Map<string, () => void>())
function Inline({ text }: { text: string }) {
  const links = useContext(ReportLinks)
  return inlineParts(display(text)).map((s, i) => {
    if (i % 2 === 0) return s
    if (s.startsWith('`')) {
      const name = s.slice(1, -1)
      return links.has(name) ? <button key={i} className="report-ref" onClick={links.get(name)}>{name}</button> : <code key={i}>{name}</code>
    }
    if (s.startsWith('**')) return <strong key={i}><Inline text={s.slice(2, -2)} /></strong>
    if (s.startsWith('*')) return <em key={i}><Inline text={s.slice(1, -1)} /></em>
    const block = s.startsWith('$$')
    return <MathText key={i} tex={block ? s.slice(2, -2) : s.slice(1, -1)} block={block} />
  })
}
export function Statement({ text, paper }: { text: string; paper: string }) {
  const macros = useMemo(() => paperMacros(paper), [paper])
  return <Definitions.Provider value={macros}>
    <article className="prose statement">{statementBody(text).split('\\item').map((s, i) => <p key={i}>
      {i > 0 && <strong>{i}. </strong>}<Inline text={s.trim()} />
    </p>)}</article>
  </Definitions.Provider>
}
function tableRow(line: string) {
  const cells = ['']
  for (const [i, token] of inlineParts(line.slice(1).replace(/\|$/, '')).entries()) {
    // Keep math delimiters such as |x| and literal code spans inside the cell.
    const parts = i % 2 ? [token] : token.split('|')
    cells[cells.length - 1] += parts[0]
    for (const part of parts.slice(1)) cells.push(part)
  }
  return cells
}
type Start = RefObject<HTMLElement | null>
function SectionNote({ file, heading }: { file: Paper; heading: Heading }) {
  const { run, compose } = useStudy()
  return <Icon label={`Annotate ${display(heading.section)}`}
    onClick={() => compose('Note', artifactTarget(run, `${paperPath(file)}#L${heading.start}`))}><MessageSquarePlus /></Icon>
}
function Markdown({ blocks, file, first }: { blocks: ReturnType<typeof markdownBlocks>; file: Paper; first: Start }) {
  const { run, selection, lean, explore } = useStudy()
  const texPath = paperPath('paper.tex')
  const paper = useArtifact(`${runPath(run.id)}/documents/paper.tex`, run.integrity_issues.includes(texPath) ? '' : run.files[texPath])
  const macros = useMemo(() => paperMacros(typeof paper.data === 'string' ? paper.data : ''), [paper.data])
  const links = new Map<string, () => void>()
  if (file === 'BARRIER_REPORT.md') {
    const report = blocks.map(b => b.text).join('\n')
    for (const n of referencedResults(report, lean.nodes)) {
      links.set(n.id, () => explore(n))
      if (lean.nodes.filter(other => other.name === n.name).length === 1) links.set(n.name, () => explore(n))
    }
  }
  return <Definitions.Provider value={macros}><ReportLinks.Provider value={links}>
    <article className="prose" lang={file === 'DEFENSE_RU.md' ? 'ru' : 'en'}>
    {blocks.map(({ text: block, heading, start: i }) => {
      if (block.startsWith('```') || block.startsWith('┌')) return <pre key={i} data-line={i}>{display(block.replace(/^```[^\n]*\n|\n```$/g, ''))}</pre>
      if (heading) {
        const Title = heading.level === 1 ? 'h1' : 'h2'
        return <Title key={i} data-line={i} ref={i === selection.location?.start ? el => { first.current = el } : undefined}>
          <span><Inline text={heading.section} /></span><SectionNote file={file} heading={heading} />
        </Title>
      }
      if (/^(?:\d+\.|-) /.test(block)) {
        const List = block.startsWith('-') ? 'ul' : 'ol'
        return <List key={i} data-line={i}>{block.split(/\n(?=(?:\d+\.|-) )/).map((entry, k) => <li key={k}>
          <Inline text={entry.replace(/^(?:\d+\.|-) /, '')} />
        </li>)}</List>
      }
      if (block.startsWith('|')) return <div className="scroll" key={i} data-line={i}><table><tbody>
        {block.split('\n').filter(line => !/^\|[ :|-]+$/.test(line)).map((row, r) => <tr key={r}>
          {tableRow(row).map((cell, c) => <td key={c}><Inline text={cell} /></td>)}
        </tr>)}
      </tbody></table></div>
      return <p key={i} data-line={i}><Inline text={block} /></p>
    })}
  </article></ReportLinks.Provider></Definitions.Provider>
}
function Tex({ text, headings, first }: { text: string; headings: Heading[]; first: Start }) {
  const { selection } = useStudy()
  const { start, end = start } = selection.location ?? {}
  const outline = new Map(headings.map(h => [h.start, h]))
  return <pre className="tex">{display(text).split('\n').map((line, i) => <span key={i} data-line={i + 1}
    ref={i + 1 === start ? el => { first.current = el } : undefined}
    className={start && end && i + 1 >= start && i + 1 <= end ? 'selected' : ''}>
    <i>{i + 1}</i>{line}{'\n'}{outline.has(i + 1) && <SectionNote file="paper.tex" heading={outline.get(i + 1)!} />}
  </span>)}</pre>
}
function PDF({ blob }: { blob: Blob }) {
  const [url, set] = useState('')
  useEffect(() => {
    const next = URL.createObjectURL(blob)
    set(next)
    return () => URL.revokeObjectURL(next)
  }, [blob])
  if (!url) return <Pending />
  return <div className="pdf">
    <div className="row"><a href={url} target="_blank" rel="noopener noreferrer">Open in new tab</a><span className="grow" />
      <a href={url} download="paper.pdf">Download PDF</a></div>
    <iframe title="Research manuscript" src={`${url}#view=FitH`} />
  </div>
}
function PaperNavigation({ file, headings }: { file: Paper; headings: Heading[] }) {
  const { run, read, selection, claim } = useStudy()
  const index = claim ? run.claims.indexOf(claim) : -1
  if (!headings.length && index < 0) return null
  return <div className="row outline">
    {headings.length > 0 && <Select searchable label="Section" placeholder="Sections" value={selection.location?.start ?? -1}
      options={headings.map(h => ({ value: h.start, label: display(h.section), detail: `Line ${h.start}` }))}
      onChange={start => read(file, undefined, headings.find(h => h.start === start))} />}
    <span className="grow" />
    {index >= 0 && <>
      <Icon label="Previous claim" disabled={!index} onClick={() => read('paper.tex', run.claims[index - 1])}><ChevronLeft /></Icon>
      <button title={display(claim!.title)} onClick={() => read('paper.tex', claim)}>Claim {index + 1}/{run.claims.length}</button>
      <Icon label="Next claim" disabled={index + 1 >= run.claims.length} onClick={() => read('paper.tex', run.claims[index + 1])}><ChevronRight /></Icon>
    </>}
  </div>
}
export function Reader() {
  const { run, selection, read, compose } = useStudy()
  const files = documents(run)
  const file = selection.document ?? files[0]
  const path = file && paperPath(file)
  const resource = useArtifact(`${runPath(run.id)}/${file === 'paper.pdf' ? 'pdf' : `documents/${file}`}`, run.files[path])
  const data = resource.data
  const first = useRef<HTMLElement>(null)
  const viewport = useReadingPosition('Paper', data !== undefined, first, run.files[path])
  const blocks = useMemo(() => typeof data === 'string' && file !== 'paper.tex' ? markdownBlocks(data) : [], [data, file])
  const headings = useMemo(() => typeof data === 'string' && file === 'paper.tex' ? texOutline(data) : blocks.flatMap(b => b.heading ?? []), [data, file, blocks])
  if (!file) return <div className="empty">No paper or reports yet.</div>
  return <section className="reader">
    <div className="row paper-tools">
      <Select<Paper> label="Document" value={file} title={file} options={files.map(value => ({ value, label: paperNames[value] }))} onChange={name => read(name)} />
      <Icon disabled={!data} label="Annotate document" onClick={() => compose('Note', artifactTarget(run, path))}><MessageSquarePlus /></Icon>
    </div>
    <PaperNavigation file={file} headings={headings} />
    <div className="paper-scroll scroll" ref={viewport} key={file + run.files[path]}>
      {data === undefined ? <Pending {...resource} /> : data instanceof Blob ? <PDF blob={data} />
        : file === 'paper.tex' ? <Tex text={data} headings={headings} first={first} /> : <Markdown blocks={blocks} file={file} first={first} />}
    </div>
  </section>
}
