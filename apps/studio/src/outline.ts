export type Heading = { start: number; section: string; level: number }

// Keep physical lines for navigation and anchors. An ATX heading need not be
// separated from the following paragraph by an empty line.
export function markdownBlocks(text: string) {
  const blocks: { start: number; text: string; heading?: Heading }[] = []
  const lines = text.split(/\r?\n/)
  const header = /^(#{1,6})\s+(.+)/
  for (let i = 0; i < lines.length;) {
    const start = i + 1
    const line = lines[i++]
    if (!line.trim()) continue
    const match = header.exec(line)
    if (match) {
      const heading = { start, section: match[2].trim(), level: match[1].length }
      blocks.push({ start, text: line, heading })
      continue
    }
    if (line.startsWith('```')) {
      while (i < lines.length && !lines[i++].startsWith('```')) continue
    } else {
      while (i < lines.length && lines[i].trim() && !header.test(lines[i]) && !lines[i].startsWith('```')) i++
    }
    blocks.push({ start, text: lines.slice(start - 1, i).join('\n') })
  }
  return blocks
}
export function texOutline(text: string) {
  const headings: Heading[] = []
  text.split('\n').forEach((line, i) => {
    const match = /^\s*\\((?:sub){0,2}section)\*?\s*(?:\[[^\]]*\])?\{((?:[^{}]|\{[^{}]*\})+)\}/.exec(line)
    if (match) headings.push({ start: i + 1, section: match[2], level: 1 + (match[1].length - 7) / 3 })
  })
  return headings
}
