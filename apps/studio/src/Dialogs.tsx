import { useLayoutEffect, useMemo, useRef, useState } from 'react'
import { Trash2 } from 'lucide-react'
import { isDesktop } from './api'
import { useData, useLive, useTask } from './live'
import { date, pretty, type Proposal } from './model'
import { Admin, AuditLog } from './Owner'
import { display } from './safety'
import { accents, applyTheme, contrasts, defaults, presets, readPreferences, tokens, type CustomTheme, type Preferences, type StoredPreferences } from './theme'
import { Failure, Icon, Pending, Select } from './ui'

// Keep the write queue in the authenticated tree, not the modal. A slider
// gesture can generate multiple values while the previous PUT is in flight.
export function useAppearance() {
  const { api } = useLive()
  const resource = useData<StoredPreferences>('/me/preferences')
  const initial = useMemo(() => resource.data && readPreferences(resource.data), [resource.data])
  const [current, show] = useState<Preferences>()
  const [saved, setSaved] = useState(false)
  const pending = useRef<Preferences | undefined>(undefined)
  const task = useTask()
  const value = current ?? initial
  useLayoutEffect(() => { if (value) applyTheme(value) }, [value])
  function save(patch: Partial<Preferences>) {
    if (!value) return
    pending.current = { ...value, active_theme_id: undefined, ...patch }
    show(pending.current)
    setSaved(false)
    void task.run(async () => {
      let committed = value
      try {
        while (pending.current) {
          const next = pending.current
          pending.current = undefined
          committed = await api.change<Preferences>('/me/preferences', next, null, 'PUT')
        }
        show(committed)
        setSaved(true)
      } catch (error) {
        pending.current = undefined
        show(committed)
        throw error
      }
    })
  }
  return { resource, value, save, saved, task }
}
type ThemeState = ReturnType<typeof useAppearance>
type Save = ThemeState['save']

function SavedThemes({ value, save }: { value: Preferences; save: Save }) {
  const [name, rename] = useState('')
  const [saving, compose] = useState(false)
  const [confirm, remove] = useState('')
  const { preset: base, contrast, accent, surface_tone, custom_themes: themes, active_theme_id: active } = value
  const valid = name.trim() && !/[\p{Cc}\p{Cf}]/u.test(name) && !themes.some(t => t.name.toLowerCase() === name.trim().toLowerCase())
  function select(t: CustomTheme) {
    save({ preset: t.base, surface_tone: t.surface_tone, accent: t.accent, contrast: t.contrast, active_theme_id: t.id })
    remove('')
  }
  return <section className="saved-themes">
    <div className="row">
      {themes.length < 12 && <button className="link" aria-expanded={saving} onClick={() => compose(!saving)}>Save current theme…</button>}
      <span className="grow" />{(saving || themes.length > 0) && <small>{themes.length}/12 saved</small>}
    </div>
    {themes.map(t => <div className="row" key={t.id}>
      <button type="button" aria-pressed={t.id === active} onClick={() => select(t)}>{display(t.name)}</button>
      <small>{presets[t.base]}</small>
      {confirm === t.id ? <>
        <button onClick={() => { save({ custom_themes: themes.filter(other => other.id !== t.id), active_theme_id: active === t.id ? undefined : active }); remove('') }}>Delete</button>
        <button onClick={() => remove('')}>Cancel</button>
      </> : <Icon label={`Delete ${display(t.name)}`} onClick={() => remove(t.id)}><Trash2 /></Icon>}
    </div>)}
    {saving && themes.length < 12 && <form className="row" onSubmit={e => {
      e.preventDefault()
      if (!valid) return
      const theme = { id: crypto.randomUUID(), name: name.trim(), base, contrast, accent, surface_tone }
      save({ custom_themes: [...themes, theme], active_theme_id: theme.id })
      rename('')
      compose(false)
    }}>
      <input aria-label="Theme name" placeholder="Theme name" maxLength={64} value={name} onChange={e => rename(e.target.value)} />
      <button disabled={!valid} className="key">Save as custom theme</button>
    </form>}
  </section>
}

function Accent({ value, save }: { value: Preferences; save: Save }) {
  const [hex, setHex] = useState(value.accent.startsWith('#') ? value.accent : '')
  const color = tokens(value).accent
  const [custom, toggle] = useState(false)
  return <div>Accent<div className="swatches">
    {accents.map(accent => <button key={accent} aria-pressed={value.accent === accent} onClick={() => save({ accent })}>
      <i style={{ backgroundColor: tokens({ ...value, accent }).accent }} />{accent === 'stone' ? 'Warm Stone' : pretty(accent)}
    </button>)}
  </div>
  <div className="row"><button className="link" aria-expanded={custom} onClick={() => toggle(!custom)}>Custom color…</button>
    {value.accent.startsWith('#') && <small>{value.accent}{color !== value.accent.toUpperCase() && ` · Adjusted to ${color} for contrast`}</small>}
  </div>
  {custom && <form className="row hex" onSubmit={e => { e.preventDefault(); if (/^#[\da-f]{6}$/i.test(hex)) save({ accent: hex as `#${string}` }) }}>
    <input aria-label="Custom accent" placeholder="#RRGGBB" value={hex} maxLength={7} onChange={e => setHex(e.target.value)} />
    <button className="key" disabled={!/^#[\da-f]{6}$/i.test(hex)}>Apply hex</button>
  </form>}</div>
}

// Inherit the same live CSS tokens as the workspace, including custom accent adjustments.
function ThemePreview() {
  return <div className="theme-preview" aria-label="Theme preview">
    <div className="row"><strong>Proof</strong><span className="grow" /><code>same</code></div>
    <pre><span className="syn-kw">theorem</span> same (n : <span className="syn-type">Nat</span>) : n <span className="syn-op">=</span> n := <span className="syn-kw">by</span>{'\n'}  <span className="syn-tactic">rfl</span></pre>
  </div>
}
const brightness = ['Darker', 'Slightly darker', 'Default', 'Slightly lighter', 'Lighter']
function Appearance({ state }: { state: ThemeState }) {
  const { value, save, task, saved, resource } = state
  if (!value) return <Pending {...resource} />
  const tone = brightness[value.surface_tone + 2]
  return <div className="stack appearance">
    <div className="row">Base<span className="grow" /><div className="modes">
      {(['dark', 'light'] as const).map(mode => <button key={mode} aria-pressed={value.preset === mode} onClick={() => save({ preset: mode })}>{presets[mode]}</button>)}
    </div></div>
    <ThemePreview />
    <label><span>Surface brightness · {tone}</span>
      <span className="row"><small>Darker</small><input type="range" aria-label="Surface brightness" aria-valuetext={tone} min={-2} max={2} step={1} value={value.surface_tone}
        onChange={e => save({ surface_tone: e.target.valueAsNumber })} /><small>Lighter</small></span></label>
    <Accent key={value.accent} value={value} save={save} />
    <label className="row">Contrast<span className="grow" /><Select label="Contrast" value={value.contrast}
      options={contrasts.map(value => ({ value, label: pretty(value) }))} onChange={contrast => save({ contrast })} /></label>
    <SavedThemes value={value} save={save} />
    <div className="row"><button className="link" onClick={() => save({ ...defaults, custom_themes: value.custom_themes })}>Reset appearance</button>
      <span className="grow" /><span role="status">{task.busy ? 'Saving…' : saved ? 'Saved' : 'Saves automatically'}</span></div>
    <Failure error={task.error} />
  </div>
}

export type ServerSettings = { url: string; change: () => void }
export function Settings({ state, initial, server }: { state: ThemeState; initial: 'Appearance' | 'Account'; server: ServerSettings }) {
  const { user, api, online } = useLive()
  const owner = user.role === 'owner'
  const [tab, select] = useState<string>(initial)
  const task = useTask()
  const [admin, section] = useState('Users')
  const tabs = ['Appearance', 'Account', ...(owner ? ['Administration'] : []), ...(isDesktop() ? ['Server'] : [])]
  return <>
    <nav aria-label="Settings sections" className="settings-tabs">
      {tabs.map(name => <button key={name} aria-pressed={tab === name} onClick={() => select(name)}>{name}</button>)}
    </nav>
    {tab === 'Appearance' && <Appearance state={state} />}
    {tab === 'Account' && <div className="stack">
      <h3>{display(user.login)}{user.login.toLowerCase() !== user.role && ` · ${user.role}`}</h3>
      <p>{online ? 'Connected' : 'Reconnecting · Results may be outdated'}</p>
      <button className="key" disabled={task.busy} onClick={() => task.run(() => api.logout())}>Sign out</button>
    </div>}
    {owner && tab === 'Administration' && <section className="stack">
      <nav className="modes" aria-label="Administration">{['Users', 'Audit'].map(name =>
        <button key={name} aria-pressed={admin === name} onClick={() => section(name)}>{name}</button>)}</nav>
      {admin === 'Users' ? <Admin /> : <AuditLog />}
    </section>}
    {isDesktop() && tab === 'Server' && <div className="stack">
      <h3>Connected server</h3><code>{display(server.url)}</code>
      <button className="key" disabled={task.busy} onClick={() => task.run(async () => { await api.logout(); server.change() })}>Sign out and change server</button>
    </div>}
    <Failure error={task.error} />
  </>
}

export function Proposals({ items }: { items: Proposal[] }) {
  const { user, api } = useLive()
  const task = useTask()
  const [composing, compose] = useState(!items.length)
  const [confirm, promote] = useState<number>()
  return <>
    <div className="row"><h3>Proposals</h3><span className="grow" />
      <button className="key" aria-expanded={composing} onClick={() => compose(!composing)}>New proposal</button>
    </div>
    {!items.length && <p>No proposals yet. Submit a research hypothesis for review.</p>}
    {items.toReversed().map(p => <article className="entry" key={p.id}>
      <strong>{display(p.title)}</strong><p>{display(p.body)}</p>
      <div className="row"><small>Reviewer #{p.actor_id} · {date(p.created_at)}</small><span className="grow" />
        {p.promoted ? <span className="ok">Promoted</span> : user.role === 'owner'
          ? <button className="link" disabled={task.busy} onClick={() => promote(p.id)}>Promote proposal</button> : 'Proposed'}
      </div>
      {!p.promoted && user.role === 'owner' && confirm === p.id && <>
        <p>Marks this proposal for further work. Does not start computation.</p>
        <div className="row"><button className="key" disabled={task.busy} onClick={() => task.run(async () => {
          await api.change(`/proposals/${p.id}/promote`, {}, 'proposals')
          promote(undefined)
        })}>Confirm promotion</button><button onClick={() => promote(undefined)}>Cancel</button></div>
      </>}
    </article>)}
    {composing && <form className="stack section-heading" onSubmit={e => {
      e.preventDefault()
      const form = e.currentTarget
      const data = Object.fromEntries(new FormData(form))
      void task.run(async () => {
        await api.change('/proposals', data, 'proposals')
        form.reset()
        compose(false)
      })
    }}>
      <label>Proposal title<input data-focus autoFocus name="title" required maxLength={200} /></label>
      <label>Hypothesis<textarea name="body" rows={3} required /></label>
      <button disabled={task.busy} className="primary">Submit proposal</button>
    </form>}
    <Failure error={task.error} />
  </>
}
