import { useCallback, useEffect, useState } from 'react'
import { authenticate, connect, isDesktop, message, RequestError, serverConfig } from './api'
import { LiveSession, useTask } from './live'
import { Brand, Failure, Pending } from './ui'
import type { Session } from './model'
import { serverOrigin } from './safety'
import { applyTheme, defaults } from './theme'
import { GatewayHeader, Studio } from './Studio'

const desktop = isDesktop()

type Connection = { base: string; url: string }
function ServerConnect({ url, ready }: { url: string; ready: (connection: Connection) => void }) {
  const task = useTask()
  const [invalid, setInvalid] = useState(false)
  return <form onSubmit={event => {
    event.preventDefault()
    const raw = String(new FormData(event.currentTarget).get('url'))
    let origin: string
    try { origin = serverOrigin(raw) } catch { setInvalid(true); return }
    setInvalid(false)
    void task.run(async () => ready({ base: await connect(origin), url: origin }))
  }}>
    <Brand /><h1>Connect to server</h1>
    <label>Server URL<input type="url" name="url" defaultValue={url} placeholder="https://studio.example.org" required /></label>
    <p>Enter the HTTPS origin of your research server, or a local address on 127.0.0.1.</p>
    <Failure error={invalid ? 'Enter an origin without credentials, path or query.' : task.error} />
    <button className="primary" disabled={task.busy}>{task.busy ? 'Connecting…' : 'Connect'}</button>
  </form>
}
function SignIn({ connection, ready, change }: { connection: Connection; ready: (session: Session) => void; change: () => void }) {
  const task = useTask()
  return <form onSubmit={event => {
    event.preventDefault()
    const data = new FormData(event.currentTarget)
    void task.run(async () => ready(await authenticate(connection.base, {
      login: String(data.get('login')).trim(), password: String(data.get('password')),
    })))
  }}>
    <Brand /><h1>Sign in</h1>
    <label>Login<input name="login" autoCapitalize="none" autoComplete="username" spellCheck={false} required maxLength={128} /></label>
    <label>Password<input name="password" type="password" autoComplete="current-password" required /></label>
    <Failure error={task.error} />
    <button className="primary" disabled={task.busy}>{task.busy ? 'Signing in…' : 'Sign in'}</button>
    {desktop && <button type="button" onClick={change} disabled={task.busy}>Change server · {connection.url}</button>}
  </form>
}

export function Gateway() {
  const [connection, setConnection] = useState<Connection>()
  const [session, setSession] = useState<Session>()
  const [url, setUrl] = useState('')
  const [loading, setLoading] = useState(true)
  const [failure, setFailure] = useState('')
  const [attempt, retry] = useState(0)
  const end = useCallback(() => { setSession(undefined); applyTheme(defaults) }, [])
  useEffect(() => {
    let active = true
    async function boot() {
      setLoading(true)
      setFailure('')
      try {
        const url = desktop ? await serverConfig() : ''
        if (!active || (desktop && !url)) return
        setUrl(url)
        const base = await connect()
        if (!active) return
        setConnection({ url, base })
        const current = await authenticate(base)
        if (active) setSession(current)
      } catch (err) {
        if (active && !(err instanceof RequestError && err.status === 401)) setFailure(message(err))
      } finally { if (active) setLoading(false) }
    }
    void boot()
    return () => { active = false }
  }, [attempt])
  if (session && connection) return <LiveSession session={session} base={connection.base} end={end}>
    <Studio server={{ url: connection.url, change: () => setConnection(undefined) }} />
  </LiveSession>
  return <main className="gateway">
    <GatewayHeader />
    {loading ? <Pending /> : <div>
      <Failure error={failure} retry={() => retry(attempt + 1)} />
      {desktop && !connection ? <ServerConnect url={url} ready={next => {
        setUrl(next.url); setConnection(next); setFailure('')
      }} /> : connection && <SignIn connection={connection} ready={setSession} change={() => setConnection(undefined)} />}
    </div>}
  </main>
}
