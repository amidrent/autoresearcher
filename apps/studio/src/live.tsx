import { createContext, useCallback, useContext, useEffect, useMemo, useReducer, useRef, useState, type ReactNode } from 'react'
import { Client, message, topics, type Topic } from './api'
import type { Session, User } from './model'

type Versions = Record<Topic, number>
type LiveState = { api: Client; user: User; online: boolean; versions: Versions }
const Live = createContext<LiveState | null>(null)
export function useLive() {
  const state = useContext(Live)
  if (!state) throw new Error('Session required')
  return state
}

function invalidate(previous: Versions, topic: Topic | 'reset') {
  const next = { ...previous }
  for (const key of topics) {
    if (key === topic || topic === 'reset' || (topic === 'runs' && ['hints','annotations','verdicts'].includes(key))) {
      next[key] = (previous[key] || 0) + 1
    }
  }
  return next
}
export function LiveSession({ base, session, end, children }: {
  base: string; session: Session; end: () => void; children: ReactNode
}) {
  const [online, setOnline] = useState(false)
  const [versions, refresh] = useReducer(invalidate, {} as Versions)
  const api = useMemo(() => new Client(base, session, end, refresh), [base, session, end])
  useEffect(() => api.watch(setOnline), [api])
  return <Live.Provider value={{ api, user: session.user, online, versions }}>{children}</Live.Provider>
}

type Resource<T> = { key: string; data?: T; error?: string }
// Abort superseded reads. Never show the previous run or revision while waiting
// for a different key. Keep the current view mounted on live invalidation.
function useRead<T>(key: string, version: number, load: (signal: AbortSignal) => Promise<T>) {
  const [state, set] = useState<Resource<T>>({ key: '' })
  const [attempt, retry] = useReducer(n => n + 1, 0)
  useEffect(() => {
    if (!key) return
    const controller = new AbortController()
    const { signal } = controller
    load(signal).then(data => {
      if (!signal.aborted) set({ key, data })
    }, reason => {
      if (!signal.aborted) set({ key, error: message(reason) })
    })
    return () => controller.abort()
  }, [key, version, attempt, load])
  return { ...(state.key === key ? state : {}), retry }
}
export function useData<T>(path: string, topic?: Topic) {
  const { api, versions } = useLive()
  const load = useCallback((signal: AbortSignal) => api.get<T>(path, signal), [api, path])
  return useRead(path, topic ? versions[topic] || 0 : 0, load)
}
export function useArtifact(path: string, revision: string) {
  const { api } = useLive()
  const load = useCallback((signal: AbortSignal) => api.artifact(path, revision, signal), [api, path, revision])
  return useRead(revision ? `${path}@${revision}` : '', 0, load)
}
export function useTask() {
  const locked = useRef(false)
  const [busy, setBusy] = useState(false)
  const [error, setError] = useState('')
  async function run(action: () => Promise<void>) {
    if (locked.current) return
    locked.current = true
    setBusy(true)
    setError('')
    try { await action() }
    catch (reason) { setError(message(reason)) }
    finally { locked.current = false; setBusy(false) }
  }
  return { busy, error, run }
}
