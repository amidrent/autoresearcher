import type { Session } from './model.ts'
import { proxyBase } from './safety.ts'

export type RefereeStatus = { formalist_verdict?: string; referee_verdict?: string; approved: boolean }
export type LeanNode = {
  id: string; name: string; kind: string; file: string; start: number; end: number; deps: string[]; has_sorry?: boolean
}
export type LeanSnapshot = { sources: Record<string, string>; file_digests?: Record<string, string>; nodes: LeanNode[] }
export type HintContext = { stage?: number; declaration_id?: string; anchor?: string; revision_sha256?: string }

export const publishingLock = 'External publication and repository publishing are locked.'

declare global {
  interface Window {
    __TAURI_INTERNALS__?: { invoke<T>(command: string, args?: Record<string, string>): Promise<T> }
  }
}
export function isDesktop() {
  return typeof window !== 'undefined' && Boolean(window.__TAURI_INTERNALS__)
}
export const resizeDirections = ['North', 'South', 'East', 'West', 'NorthEast', 'NorthWest', 'SouthEast', 'SouthWest'] as const
export type ResizeDirection = typeof resizeDirections[number]
export function windowCommand(...[command, payload]:
  | ['minimize' | 'toggle_maximize' | 'close' | 'is_maximized']
  | ['start_resize_dragging', { value: ResizeDirection }]
) {
  return window.__TAURI_INTERNALS__!.invoke<boolean | void>(`plugin:window|${command}`, payload)
}
export async function serverConfig() {
  const value = await window.__TAURI_INTERNALS__?.invoke<string | { url: string } | null>('get_server_config')
  return (typeof value === 'string' ? value : value?.url) ?? ''
}
export async function connect(url?: string) {
  const bridge = window.__TAURI_INTERNALS__
  if (!bridge) return ''
  if (url) await bridge.invoke('set_server_config', { url })
  const base = proxyBase(await bridge.invoke<string | { base_url: string }>('get_proxy_info'))
  await request(base, '/health')
  return base
}

const errors: Record<string, string> = {
  invalid_credentials: 'Incorrect login or password.', unauthenticated: 'Your session ended. Sign in again.',
  auth_busy: 'Sign-in is busy.', login_rate_limited: 'Too many sign-in attempts.',
  rbac_denied: 'This operation requires an owner.', csrf_denied: 'Session changed. Reload before trying again.',
  last_owner: 'At least one owner must remain enabled.', invalid_password_length: 'Use a password of 12–256 bytes.',
  invalid_preferences: 'These appearance settings are not supported.', invalid_record: 'Check the submitted fields.',
  runs_readonly: 'This collection is read-only.', runner_unavailable: 'This stage is unavailable. Check eligibility and configuration.',
  integrity_conflict: 'Artifact conflict. Refresh and check the current revision.', invalid_budget: 'The limit must be within the intake cap.',
  stale_revision: 'Source changed while you were reading. Your draft is preserved.',
  idempotency_conflict: 'This hint identity is already in use. Check delivery history before editing.',
  hard_red_stop: publishingLock, not_found: 'This record is no longer available.',
  body_too_large: 'This submission exceeds the size limit.',
}
export class RequestError extends Error {
  readonly status: number
  readonly code: string
  constructor(status: number, code = '', retry?: string | null) {
    const hint = retry && /^\d+$/.test(retry) ? ` Try again in ${retry} s.` : ''
    super((Object.hasOwn(errors, code) ? errors[code] : `Request failed (${status}). Please retry.`) + hint)
    this.status = status
    this.code = code
  }
}
export const message = (error: unknown) => error instanceof RequestError ? error.message : 'Connection failed. Check the server and retry.'

async function request(base: string, path: string, options: RequestInit = {}) {
  const response = await fetch(`${base}/api${path}`, {
    ...options, credentials: base ? 'omit' : 'same-origin', redirect: 'error', cache: 'no-store',
  })
  if (!response.ok) {
    const body = await response.json().catch(() => ({}))
    const code = typeof body?.error === 'string' ? body.error : ''
    throw new RequestError(response.status, code, response.headers.get('Retry-After'))
  }
  return response
}

function json(body: unknown, token?: string, method = 'POST'): RequestInit {
  const headers = new Headers({ 'Content-Type': 'application/json' })
  if (token) headers.set('X-CSRF-Token', token)
  return { method, headers, body: JSON.stringify(body) }
}
export async function authenticate(base: string, credentials?: { login: string; password: string }): Promise<Session> {
  const response = credentials ? await request(base, '/auth/login', json(credentials)) : await request(base, '/auth/me')
  return response.json()
}

export const topics = ['runs', 'proposals', 'admin', 'audit', 'hints', 'annotations', 'verdicts'] as const
export type Topic = typeof topics[number]
export type Invalidate = (topic: Topic | 'reset') => void

// One instance per authenticated tree. Session cookies belong to the browser or
// the desktop bridge; the CSRF credential never enters storage or an event URL.
export class Client {
  private base: string
  private session: Session
  private expired: () => void
  private invalidate: Invalidate
  private stopped = false
  private signingOut = false
  constructor(base: string, session: Session, expired: () => void, invalidate: Invalidate) {
    this.base = base
    this.session = session
    this.expired = expired
    this.invalidate = invalidate
  }
  private async fetch(path: string, init: RequestInit) {
    if (this.stopped) throw new RequestError(401, 'unauthenticated')
    try { return await request(this.base, path, init) }
    catch (error) {
      if (error instanceof RequestError && error.status === 401 && !this.stopped) this.expired()
      throw error
    }
  }
  async get<T>(path: string, signal?: AbortSignal): Promise<T> {
    return (await this.fetch(path, { signal })).json()
  }
  async change<T = void>(path: string, body: unknown, topic: Topic | null, method = 'POST'): Promise<T> {
    const response = await this.fetch(path, json(body, this.session.csrf_token, method))
    if (topic) this.invalidate(topic)
    if (response.status === 204) return undefined as T
    return response.json()
  }
  postHint(runId: string, body: string, idempotencyKey: string, context: HintContext) {
    return this.change(`/runs/${encodeURIComponent(runId)}/hints`, { body, idempotency_key: idempotencyKey, context }, 'hints')
  }
  async logout() {
    this.signingOut = true
    try {
      await this.change('/auth/logout', {}, null)
      this.expired()
    } catch (error) {
      this.signingOut = false
      throw error
    }
  }
  async artifact(path: string, revision: string, signal: AbortSignal) {
    const response = await this.fetch(path, { signal })
    const digest = response.headers.get('X-Artifact-SHA256')
    if (digest !== revision) throw new RequestError(409, 'integrity_conflict')
    if (!path.endsWith('/pdf')) return response.text()
    const blob = await response.blob()
    if (blob.type !== 'application/pdf' || await blob.slice(0, 5).text() !== '%PDF-') throw new RequestError(409, 'integrity_conflict')
    const hash = await crypto.subtle.digest('SHA-256', await blob.arrayBuffer())
    const hex = Array.from(new Uint8Array(hash), n => n.toString(16).padStart(2, '0')).join('')
    if (hex !== revision) throw new RequestError(409, 'integrity_conflict')
    return blob
  }
  watch(connected: (online: boolean) => void) {
    let timer: number | undefined
    let source: EventSource | undefined
    let delay = 1000
    this.stopped = false
    const open = () => {
      source = new EventSource(`${this.base}/api/events`)
      source.onopen = () => {
        delay = 1000
        connected(true)
        // Also cover writes between the initial GETs and subscription, or a gap after reconnect.
        this.invalidate('reset')
      }
      source.onmessage = event => {
        const { type } = JSON.parse(event.data)
        if (type === 'reset' || topics.includes(type)) this.invalidate(type)
      }
      source.onerror = () => {
        source?.close()
        connected(false)
        void recheck()
      }
    }
    const recheck = async () => {
      if (this.stopped) return
      // The server closes the stream before it sends the logout response.
      // Only probe a lost session if logout failed or was initiated elsewhere.
      if (this.signingOut) {
        timer = window.setTimeout(recheck, 1000)
        return
      }
      try {
        const current = await this.get<Session>('/auth/me')
        if (this.stopped) return
        if (current.csrf_token !== this.session.csrf_token) return this.expired()
      } catch (error) {
        if (error instanceof RequestError && error.status === 401) return
      }
      if (!this.stopped) timer = window.setTimeout(open, delay)
      delay = Math.min(delay * 2, 30000)
    }
    open()
    return () => { this.stopped = true; source?.close(); window.clearTimeout(timer) }
  }
}
