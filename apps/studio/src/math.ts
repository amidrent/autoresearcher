import katex, { type KatexOptions } from 'katex'
import { display, mathOptions } from './safety.ts'

export type Macros = Record<string, string>

// Read balanced groups, not greedy matches that can swallow the next command.
// Treat the preamble as data: never execute it or share KaTeX's mutable scope.
function groupEnd(source: string, start: number) {
  let depth = 1
  for (let i = start; i < Math.min(source.length, start + 2048); i++) {
    if (source[i] === '\\') i++
    else if (source[i] === '{') depth++
    else if (source[i] === '}' && --depth === 0) return i
  }
  return -1
}

export function paperMacros(paper: string): Macros {
  const source = display(paper.slice(0, 131072)).replace(/(?<!\\)%[^\n]*/g, '').split('\\begin{document}', 1)[0]
  const declaration = /\\(newcommand|renewcommand|DeclareMathOperator)(\*)?\s*(?:\{\s*(\\[A-Za-z]+)\s*\}|(\\[A-Za-z]+))\s*(?:\[([0-9])\]\s*)?\{/g
  const macros: Macros = {}
  let match, count = 0
  while (count++ < 192 && (match = declaration.exec(source))) {
    const start = declaration.lastIndex, end = groupEnd(source, start)
    if (end < 0) continue
    declaration.lastIndex = end + 1
    const name = match[3] ?? match[4]
    const arity = Number(match[5] ?? 0)
    // siunitx formatting options are not part of the mathematical value.
    const body = source.slice(start, end).trim().replace(/\\num(?:\[[^\]]*\])?\{([0-9eE.+-]+|#[1-9])\}/g, '{$1}')
    if (name.length > 80 || !body || /\\(?:gdef|edef|xdef|def|let|global|newcommand|renewcommand)\b/.test(body)) continue
    if (match[1] === 'DeclareMathOperator') {
      macros[name] = `\\operatorname${match[2] ?? ''}{${body}}`
    } else if (!Array.from(body.matchAll(/#(\d)/g)).some(m => Number(m[1]) > arity)) {
      macros[name] = body
    }
  }
  return macros
}

// Recover only the missing symbol. Known commands (notably Greek letters and
// subscripts) and commands nested in other macros still go through KaTeX.
export function renderMath<T>(tex: string, block: boolean, macros: Macros, render: (tex: string, options: KatexOptions) => T) {
  const unknown: Macros = {}
  for (let attempt = 0; attempt <= 8; attempt++) {
    try {
      return render(tex, { ...mathOptions, displayMode: block, macros: { ...macros, ...unknown } })
    } catch (error) {
      if (!(error instanceof katex.ParseError)) throw error
      const name = /^Undefined control sequence: \\([A-Za-z]{1,80})$/.exec(error.rawMessage)?.[1]
      if (!name || unknown[`\\${name}`]) throw error
      unknown[`\\${name}`] = `\\operatorname{${name}}`
    }
  }
  throw new Error('Too many unsupported math commands')
}

export function statementBody(text: string) {
  return text.replace(/\\begin\{(?:theorem|proposition|lemma|corollary)\}(?:\[.*?\])?/, '')
    .replace(/\\(?:begin|end)\{(?:enumerate|theorem|proposition|lemma|corollary)\}|\\label\{[^}]+\}/g, '')
    .replace(/\\(?:begin|end)\{equation\*?\}|\\\[|\\\]/g, () => '$$')
    .replace(/\\\(|\\\)/g, '$').replace(/\\(?:eqref|ref)\{([^}]+)\}/g, '($1)')
    .replace(/\\emph\{([^}]+)\}/g, '*$1*').replaceAll('~', ' ')
}
