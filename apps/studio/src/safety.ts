// Text is always rendered as text nodes, never as HTML. This projection is for
// display only: keep original submissions, identifiers and file digests intact.
export function display(text: string) {
  const coordinates = /\/home\/[^\s"'`]*|\b(?:h(?:erdr|c[- ]space)|b{2}|s{2}h|cloud-(?:hub|worker))\b/gi
  const metadata = /\b(?:session|worker|sandbox)_(?:id|template|backend)\b/gi
  const machine = /\bvm_(?:id|name|host|ip|address)\b(?:["']?[ \t]*[:=][ \t]*["']?[^\s,"'}]+)?/gi
  return text.replace(coordinates, '…').replace(metadata, '…').replace(machine, '…')
}

export function proxyBase(info: string | { base_url: string }) {
  const url = typeof info === 'string' ? info : info.base_url
  if (!/^http:\/\/127\.0\.0\.1:\d{1,5}\/p\/[a-f\d]{64}\/?$/i.test(url) || !new URL(url).port) {
    throw new Error('Invalid desktop connection')
  }
  return url.replace(/\/$/, '')
}

export function serverOrigin(raw: string) {
  const url = new URL(raw)
  const local = url.protocol === 'http:' && url.hostname === '127.0.0.1' && url.port
  if ((!local && url.protocol !== 'https:') || url.username || url.password || url.pathname !== '/' || url.search || url.hash) {
    throw new Error('A server origin is required')
  }
  return url.origin
}

export const mathOptions = {
  trust: false, throwOnError: true, strict: false, maxExpand: 500, maxSize: 12,
} as const

// Only recognize the document's limited inline syntax. Unknown constructs,
// including HTML tags, are left as plain text. No implicit URLs or image loads.
export function inlineParts(text: string) {
  return text.split(/(\$\$[^$]+\$\$|\$[^$]+\$|`[^`]+`|\*\*[^*]+\*\*|\*[^*]+\*)/g)
}
