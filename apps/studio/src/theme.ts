export const presets = { dark: 'Dark', light: 'Light' } as const
export const accents = ['neutral', 'stone', 'ochre', 'slate', 'terracotta', 'sage'] as const
export const contrasts = ['standard', 'crisp', 'high'] as const
export type Appearance = {
  preset: keyof typeof presets
  surface_tone: number
  accent: typeof accents[number] | `#${string}`
  contrast: typeof contrasts[number]
}
export type CustomTheme = Omit<Appearance, 'preset'> & { id: string; name: string; base: Appearance['preset'] }
export type Preferences = Appearance & { active_theme_id?: string; custom_themes: CustomTheme[] }
export const defaults: Preferences = { preset: 'dark', surface_tone: 0, accent: 'neutral', contrast: 'standard', custom_themes: [] }
// A packaged client can start against a server that has not yet upgraded its
// SQLite preferences endpoint. Read its legacy colors without selecting mint.
export type StoredPreferences = Omit<Preferences, 'preset' | 'accent' | 'custom_themes'> & {
  preset: Appearance['preset'] | 'orca-obsidian' | 'graphite' | 'high-contrast' | 'warm-paper'
  accent: Appearance['accent'] | 'emerald' | 'amber'
  custom_themes?: CustomTheme[]
}
export function readPreferences(p: StoredPreferences): Preferences {
  return {
    ...p, preset: p.preset === 'light' || p.preset === 'warm-paper' ? 'light' : 'dark',
    accent: p.accent === 'emerald' ? 'neutral' : p.accent === 'amber' ? 'ochre' : p.accent,
    custom_themes: p.custom_themes ?? [],
  }
}

export const planes = ['well', 'rail', 'canvas', 'panel', 'surface', 'lift', 'hover'] as const
const fields = [...planes, 'rule', 'line', 'ink', 'muted', 'soft'] as const
const palettes = {
  dark: ['09090B','0B0B0D','0E0E10','141416','18181A','1E1E20','1B1B1D','222224','303032','ECECE8','C1C1BE','A2A2A5'],
  light: ['EEECE7','F3F1EC','F6F4EF','FAF9F5','F4F2EC','EFECE5','F0EDE7','DEDAD1','C6C2B9','1E1B18','4E5053','66686B'],
}
const details = {
  dark: {
    'grid-dot': 'rgba(255, 255, 255, 0.035)', wire: '#626264', marker: '#85858A',
    verified: '#92D2AE', running: '#E8D59F', warning: '#EFB47C', negative: '#F2B1A6', invalid: '#F0AFC0', hint: '#DCC5A7',
    'syn-kw': '#EBB7A6', 'syn-tactic': '#9FD6BB', 'syn-type': '#C8D6B1', 'syn-op': '#E9D094', 'syn-num': '#F1C19A',
    'syn-string': '#D8C8AF', 'syn-comment': '#BDBDBA', 'syn-ref': '#E3DED0', 'syn-hole': '#FFB2A8',
  },
  light: {
    'grid-dot': 'rgba(30, 27, 24, 0.045)', wire: '#928E86', marker: '#85817C',
    verified: '#236048', running: '#64501D', warning: '#774607', negative: '#8B3D30', invalid: '#892C46', hint: '#634538',
    'syn-kw': '#873D35', 'syn-tactic': '#285C43', 'syn-type': '#485B29', 'syn-op': '#705218', 'syn-num': '#814316',
    'syn-string': '#694C35', 'syn-comment': '#626461', 'syn-ref': '#38352D', 'syn-hole': '#8B302A',
  },
} as const
const swatches = {
  neutral: ['D4D4CE','2E2D2A'], stone: ['C7BAAE','56493E'], ochre: ['D2B684','765019'],
  slate: ['AABBCB','435565'], terracotta: ['DCAE9E','813E34'], sage: ['A6C1AF','365F4A'],
}

function shift(hex: string, n: number) {
  return '#' + hex.replace(/../g, pair => Math.max(0, Math.min(255, parseInt(pair, 16) + n)).toString(16).padStart(2, '0')).toUpperCase()
}

function accentColor(accent: Appearance['accent'], light: boolean) {
  if (accents.includes(accent as typeof accents[number])) return '#' + swatches[accent as keyof typeof swatches][light ? 1 : 0]
  if (!/^#[0-9a-f]{6}$/i.test(accent)) return '#' + swatches.neutral[light ? 1 : 0]
  // Preserve the chosen hex in preferences. Adjust only the rendered color if
  // needed: these luminance bounds guarantee Lc 60 even at the extreme tones.
  const raw = accent.slice(1)
  for (let delta = 0; delta < 255; delta += 3) {
    const color = shift(raw, light ? -delta : delta)
    const [r,g,b] = color.slice(1).match(/../g)!.map(pair => (parseInt(pair, 16) / 255) ** 2.4)
    const y = .2126729 * r + .7151522 * g + .072175 * b
    if (light ? y <= .135 : y >= .455) return color
  }
  return '#' + swatches.neutral[light ? 1 : 0]
}

// Materialize the sRGB blends so the exact painted backdrops are contrast-testable.
function mix(base: string, tint: string, amount: number) {
  const channel = (s: string, i: number) => parseInt(s.slice(i, i + 2), 16)
  return '#' + [1, 3, 5].map(i => Math.round(channel(base, i) * (1 - amount) + channel(tint, i) * amount)
    .toString(16).padStart(2, '0')).join('').toUpperCase()
}

export function tokens(p: Appearance) {
  const light = p.preset === 'light'
  const tone = Math.max(-2, Math.min(2, Math.round(p.surface_tone)))
  const contrast = contrasts.indexOf(p.contrast) * (light ? -1 : 1)
  const surface = tone * (light ? 2 : 3)
  const ink = contrast * 10 + (light ? Math.min(0, tone) * 3 : Math.max(0, tone) * 2)
  const result = {} as Record<typeof fields[number], string>
  fields.forEach((key, i) => {
    const amount = i < planes.length ? surface : i < 9 ? surface + contrast * 12 : ink
    result[key] = shift(palettes[p.preset][i], amount)
  })
  const accent = accentColor(p.accent, light)
  const palette = details[p.preset]
  return {
    ...result, accent, ...palette,
    'code-selected': light ? mix(result.panel, accent, .03) : mix(result.well, accent, .06),
    'hole-bg': mix(result.well, palette.negative, .12),
  }
}

export function applyTheme(p: Appearance) {
  const root = document.documentElement
  root.dataset.preset = p.preset
  root.style.colorScheme = p.preset
  for (const [name, value] of Object.entries(tokens(p))) root.style.setProperty(`--${name}`, value)
}
