import { useEffect, useId, useLayoutEffect, useRef, useState, type ButtonHTMLAttributes, type KeyboardEvent, type ReactNode } from 'react'
import { Check, ChevronDown, Circle, CircleDashed, CircleDot, CircleStop, Diamond, TriangleAlert, X } from 'lucide-react'
import type { Outcome } from './model'
import { display } from './safety'

export function Brand({ dragRegion }: { dragRegion?: 'true' }) {
  return <strong className="brand" data-tauri-drag-region={dragRegion}><svg viewBox="0 0 32 32" width="20" height="20" fill="none" stroke="currentColor" strokeWidth="2" strokeLinejoin="round" aria-hidden="true">
    <path d="M2 25 15 3h5L7 25zM12 25l9-14 9 14H16l3-5h4l-2-3-5 8M2 29h28" />
  </svg>Research Studio</strong>
}
export function Icon({ label, className = '', ...props }: ButtonHTMLAttributes<HTMLButtonElement> & { label: string }) {
  return <button type="button" className={`icon ${className}`} title={label} aria-label={label} {...props} />
}
const symbols = {
  complete: Check, approved: Check, missing: Circle, barrier: Diamond,
  invalid: TriangleAlert, running: CircleDot, review: Circle, unverified: CircleDashed, exhausted: CircleStop,
}
export function StatusMark({ state }: { state: Outcome | 'unverified' }) {
  if (state === 'partial') return <svg aria-hidden="true" className="status-mark partial" width="14" height="14" viewBox="0 0 16 16">
    <circle cx="8" cy="8" r="6" stroke="currentColor" fill="none" strokeWidth="1.3" />
    <path d="M8 2a6 6 0 0 0 0 12Z" fill="currentColor" />
  </svg>
  const Symbol = symbols[state]
  return <Symbol aria-hidden="true" size={14} className={`status-mark ${state}`} />
}
export function Timestamp({ iso }: { iso?: string }) {
  if (!iso || !Number.isFinite(Date.parse(iso))) return null
  const utc = new Date(iso).toISOString().slice(0, 19).replace('T', ' ') + ' UTC'
  return <time dateTime={iso} tabIndex={0} title={utc} aria-label={utc}>{utc.slice(11, 19)}</time>
}
const axioms = new Map([
  ['propext', 'Propositional extensionality'], ['Classical.choice', 'Classical choice'], ['Quot.sound', 'Soundness of quotients'],
])
export function Axioms({ names }: { names?: string[] }) {
  if (!Array.isArray(names)) return null
  const standard = names.length > 0 && names.every(name => axioms.has(name))
  return <details><summary>{standard ? 'Standard axioms only' : 'Axioms'} · {names.length}</summary>
    {names.map((name, i) => <div key={i}><code>{display(name)}</code> · {axioms.get(name) ?? 'Outside the standard set'}</div>)}
  </details>
}
type SelectProps<T> = {
  label: string; value: T; options: readonly { value: T; label: string; badge?: string; detail?: string }[]; onChange: (value: T) => void
  placeholder?: string; disabled?: boolean; searchable?: boolean; title?: string
}

function positionMenu(button: HTMLButtonElement, list: HTMLSpanElement) {
  const rect = button.getBoundingClientRect()
  const below = innerHeight - rect.bottom - 12, above = rect.top - 12
  const up = below < Math.min(list.scrollHeight + 2, 260) && above > below
  const width = Math.min(innerWidth - 16, Math.max(rect.width, list.querySelector('input') ? 320 : 168, Math.min(380, list.scrollWidth + 18)))
  Object.assign(list.style, {
    width: `${width}px`, left: `${Math.max(8, Math.min(rect.left, innerWidth - width - 8))}px`,
    top: up ? 'auto' : `${rect.bottom + 4}px`, bottom: up ? `${innerHeight - rect.top + 4}px` : 'auto',
    maxHeight: `${Math.min(260, up ? above : below)}px`,
  })
  return rect
}

// Keep the fixed popup inside its native dialog. Searchable menus transfer
// focus to the filter; Escape and a selection both return to the trigger.
export function Select<T extends string | number>({ label, value, options, onChange, placeholder, disabled, searchable, title }: SelectProps<T>) {
  const id = useId()
  const trigger = useRef<HTMLButtonElement>(null)
  const menu = useRef<HTMLSpanElement>(null)
  const [query, filter] = useState('')
  const [cursor, move] = useState<number | null>(null)
  const selected = options.findIndex(o => o.value === value)
  const open = cursor !== null && !disabled
  const matches = !open || !query ? options : options.filter(o =>
    `${o.label} ${o.badge ?? ''} ${o.detail ?? ''}`.toLowerCase().includes(query.trim().toLowerCase()))
  const active = cursor === null ? -1 : Math.min(cursor, matches.length - 1)
  const descendant = active >= 0 ? `${id}-${active}` : undefined
  function pick(index: number) {
    move(null)
    trigger.current?.focus({ preventScroll: true })
    if (matches[index]) onChange(matches[index].value)
  }
  function keyDown(e: KeyboardEvent<HTMLButtonElement | HTMLInputElement>) {
    const key = e.key
    if (e.nativeEvent.isComposing) return
    if (key === 'Tab') { if (open) pick(-1); return }
    if (key === 'Escape' && !open) return
    if (e.target instanceof HTMLInputElement && [' ', 'Home', 'End'].includes(key)) return
    if (!['ArrowDown','ArrowUp','Enter',' ','Escape','Home','End'].includes(key)) return
    e.preventDefault()
    e.stopPropagation()
    if (key === 'Escape') return pick(-1)
    if (!open) filter('')
    if (!matches.length) return
    if (key === 'Enter' || key === ' ') return open ? pick(active) : move(Math.max(0, selected))
    if (key === 'Home') return move(0)
    if (key === 'End') return move(matches.length - 1)
    const start = open ? active : selected
    move(start < 0 ? (key === 'ArrowUp' ? matches.length - 1 : 0)
      : (start + (key === 'ArrowUp' ? -1 : 1) + matches.length) % matches.length)
  }
  useLayoutEffect(() => {
    const button = trigger.current, list = menu.current
    if (!open || !button || !list) return
    const rect = positionMenu(button, list)
    list.querySelector('input')?.focus({ preventScroll: true })
    const close = () => move(null)
    const outside = (e: Event) => {
      if (e.target instanceof Node && !button.contains(e.target) && !list.contains(e.target)) close()
    }
    // Focus may have already scrolled the control into view while a scroll
    // notification is queued. Dismiss only if the anchor actually moved.
    const moved = () => {
      const now = button.getBoundingClientRect()
      if (Math.abs(now.top - rect.top) > 1 || Math.abs(now.left - rect.left) > 1) close()
    }
    window.addEventListener('resize', close)
    document.addEventListener('scroll', moved, true)
    document.addEventListener('pointerdown', outside, true)
    document.addEventListener('focusin', outside, true)
    return () => {
      window.removeEventListener('resize', close)
      document.removeEventListener('scroll', moved, true)
      document.removeEventListener('pointerdown', outside, true)
      document.removeEventListener('focusin', outside, true)
    }
  }, [open])
  useLayoutEffect(() => {
    const item = menu.current?.querySelector<HTMLElement>('[data-active="true"]')
    item?.scrollIntoView({ block: 'nearest' })
  }, [active, open, query])
  return <span className="picker">
    <button ref={trigger} type="button" role="combobox" aria-label={label} aria-haspopup="listbox" aria-expanded={open}
      aria-controls={open ? id : undefined} aria-activedescendant={open ? descendant : undefined} title={title}
      disabled={disabled || !options.length} onClick={e => {
        filter('')
        e.currentTarget.focus({ preventScroll: true })
        move(open ? null : Math.max(0, selected))
      }} onKeyDown={keyDown}>
      <span>{options[selected]?.label ?? placeholder}</span><ChevronDown />
    </button>
    {open && <span ref={menu} className="picker-menu">
      {searchable && <input type="search" role="searchbox" aria-label={`Search ${label.toLowerCase()}`} placeholder="Filter…"
        value={query} aria-controls={id} aria-activedescendant={descendant} onKeyDown={keyDown}
        onChange={e => { filter(e.target.value); move(0) }} />}
      <span id={id} role="listbox" aria-label={label} className="scroll" onMouseDown={e => e.preventDefault()}>
        {matches.map((option, index) => <span id={`${id}-${index}`} key={option.value} role="option" aria-selected={option.value === value}
          aria-label={option.label} aria-description={option.detail} data-active={index === active}
          onPointerMove={e => { if (e.pointerType === 'mouse') move(index) }} onClick={e => { e.preventDefault(); pick(index) }}>
          <span>{option.label}{option.detail && <small>{option.detail}</small>}</span>
          {option.badge && <span className="kind">{option.badge}</span>}{option.value === value && <Check />}
        </span>)}
        {!matches.length && <span className="empty">No matches</span>}
      </span>
    </span>}
  </span>
}

export function Failure({ error, retry }: { error?: string; retry?: () => void }) {
  if (!error) return null
  return <div className="error" role="alert">{error} {retry && <button type="button" onClick={retry}>Retry</button>}</div>
}
export function Pending({ error, retry }: { error?: string; retry?: () => void }) {
  return <div className="empty">{error ? <Failure error={error} retry={retry} /> : <span role="status">Loading…</span>}</div>
}
export function Raw({ label, value }: { label: string; value: unknown }) {
  return <details><summary>{label}</summary><pre>{display(JSON.stringify(value, null, 2))}</pre></details>
}
export function Panel({ compact, children, close, title }: { compact: boolean; children: ReactNode; close: () => void; title: string }) {
  if (compact) return <Dialog className="drawer" title={title} close={close}>{children}</Dialog>
  return children
}
export function Dialog({ title, close, children, className = '' }: {
  title: string; close: () => void; children: ReactNode; className?: string
}) {
  const ref = useRef<HTMLDialogElement>(null)
  useEffect(() => {
    const el = ref.current!
    el.showModal()
    el.querySelector<HTMLElement>('[data-focus]')?.focus()
    return () => el.close()
  }, [])
  return <dialog ref={ref} aria-label={title} className={className} onCancel={close}
    onClick={event => { if (event.target === event.currentTarget) close() }}>
    <section>
      <header className="bar"><h2>{title}</h2><span className="grow" /><Icon label="Close" onClick={close}><X /></Icon></header>
      <div className="dialog-body scroll">{children}</div>
    </section>
  </dialog>
}
