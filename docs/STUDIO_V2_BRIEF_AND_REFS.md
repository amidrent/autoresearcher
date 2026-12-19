# Autoresearcher Research Studio v2 — Locked Brief (`Q1–Q9`) & Visual Reference Pack

- **Owner Approval:** Confirmed 2026-12-17 in the coordinator session (Stage 1 Grilling Rounds 1–3, `Q1–Q9`).
- **Execution Branch / Worktree:** `~/worktrees/ar-studio-v2` (branch `feat/research-studio-v2` inside `amidrent/autoresearcher`, isolated from live `ar-observer.service` on `:8447` and the Autoresearcher Team Lead session).
- **Phase 1 Goal (NOW):** Build **3 genuinely distinct, high-craft, clickable interactive `/prototype` concepts (`A`, `B`, `C`)** authored by **`GPT-6.3 Astra` (`pi-astra-persist`)** on **100% real live `BSU T-1` + Phase B pilot data** (`01_intake..07_referee`), visually audited via headless Chromium screenshots, and exposed live for owner selection BEFORE Stage 2–6 production coding begins.

---

## 1. Settled Product & Architecture Decisions (`Q1–Q9`)

| # | Area | Locked Contract |
|---|---|---|
| **Q1** | **Runner-Agnostic Multi-User Harness** | Zero UI or domain coupling to `Herdr`, `BB`, or specific VM/SSH internals. Renders a universal research model: `Directions/Tracks -> Runs/Tasks -> Stages 01..07 -> Abstract Agent Sessions -> Theorem/Task Dependency Graph -> Verification & Paper Artifacts -> Metrics`. Backend execution is isolated behind a pluggable `RunnerAdapter`. |
| **Q2 + Q6** | **Adaptive Harness Geometry** | Collapsible **Left Sidebar** (Tracks, Runs, Inbox Proposals with calm `7px` stage `01..07` indicators) · **Top 1-line Stage Rail + Compact Metrics** (`sorry` count, waves, wall-time/budget, kernel/PC status — ZERO rotary gauges, ZERO flip-clocks, ZERO dashboard card soup!) · **Adaptive Center Switcher:** `Split` (interactive Theorem/Task Dependency Graph + Agent Worklog Stream side-by-side / stacked cleanly), `Graph Focus` (full-canvas interactive dependency DAG), `Worklog Focus` (calm reasoning & Lean diff stream) · Collapsible **Right Workbench Inspector** (`Lean Source`, `Verify & Claim Map`, `PDF + DEFENSE_RU`, `Notes & Advisor Hints`). |
| **Q3** | **Theme & Visual Selection** | **Dark-first** (calm Herdr/BB/Orca precision) + **Calm Light reading mode** (warm matte archival paper for reading PDFs, theorems, and `DEFENSE_RU.md`). First ship **3 distinct clickable `/prototype` concepts** by `GPT-6.3 Astra` on real `BSU T-1` data for owner visual selection. |
| **Q4** | **Auth & 3-OS Native Delivery** | Protected public **HTTPS gateway** (`Argon2id` password hash, `HttpOnly` sessions, rate limiting, complete SQLite `audit_log` — zero VM/Tailscale access required for advisor) + **native Tauri v2 installers for all 3 OSes (Linux `.deb`/`.AppImage`, Windows, macOS)** built in GitHub Actions CI, sharing the exact same bundle with HTTPS Web. |
| **Q5** | **RBAC (`owner` vs `advisor`)** | **`advisor` (scientific advisor):** full live read of stages `01..07`, dependency graph, Lean/LaTeX/PDF/`DEFENSE_RU`, metrics, and clean human-readable agent worklog; **write rights:** anchored annotations on graph nodes/lemmas/paper sections, submitting new research ideas/hypotheses into `Inbox (Proposed)`, scientific verdict (`Approve / Needs Revision / Reject`) on Stage `06–07`, AND sending live mathematical hints (`steer`) into active proof runs. **`owner` (Dmitry):** everything above + start/stop/restart stages, budget caps, user admin, and Hard Red Stop on external publication. |
| **Q7** | **Codebase Boundary** | Lives inside `amidrent/autoresearcher` (`apps/studio` + `internal/studio`) sharing Go schemas for `01..07` + reusing proven Tauri/SQLite foundations, strictly separated behind `RunnerAdapter`. Smooth Stage 6 cutover replacing read-only `ar-observer` on `:8447`. |
| **Q8** | **Safe `advisor steer` via `hints.jsonl`** | Advisor mathematical hints write to `audit_log` + append-only `runs/<id>/hints.jsonl` (author, anchored lemma/node ID, status `queued -> delivered -> acknowledged`). Active `RunnerAdapter` delivers hints at safe turn/wave boundaries — zero raw PTY injection, 100% runner-agnostic and auditable. |
| **Q9** | **Parallel Track Execution** | Dedicated parallel worktree (`feat/research-studio-v2`) running independently of the Autoresearcher Team Lead session (`v0.3.0` Block 3). **Phase 1:** Reference Pack + 3 clickable Astra `/prototype` concepts on real `BSU T-1` data → Owner picks winner → **Phase 2:** Stage 2–6 spec, blind cross-family review, Go RBAC/HTTPS/RunnerAdapter backend, React/Tauri 3-OS production build & live cutover. |

---

## 2. Visual & Ergonomic Reference Pack (Real 2025–2026 Systems)

What to **ADOPT** from each real-world benchmark — and what **AI-slop traps to BAN**:

1. **`alphaXiv / OpenResearch` (`orx` · React/TanStack + Rust local-first research harness):**
   - *Adopt:* `ExperimentLineage` DAG showing branching hypotheses/attempts tied to concrete commits and kept/refuted status (so falsified conjectures stay visible with counterexamples, never buried); clean single-line `runMonitor` stage strip + chronological run journal + slide-over `DetailDrawer` + integrated `PdfPreview` + `KaTeX` math rendering.
   - *Adapt for formal math:* Replace empirical ML loss curves with formal **`sorry` burndown**, **wave/tactic efficiency**, and **kernel axiom/comparator badge**.
2. **`LeanArchitect` (2026) & `Verso Blueprints` & `LeanDepViz` (Lean 4 formalization UX):**
   - *Adopt:* Shape-plus-status semantic encoding on the Theorem Dependency Graph — distinct crisp node geometry for **definitions** (sharp rectangles) vs **theorems/lemmas** (softly rounded capsules/pills), with restrained semantic border/dot states (`verified 0-sorry` emerald, `in-progress / sorry` amber, `refuted / barrier` muted crimson, `stated / queued` neutral slate). Clicking any node synchronizes exact `Challenge.lean` / `Solution/*.lean` lines and `claim_map.json` ↔ `paper.tex` statement side-by-side.
   - *Ban:* Cluttered Graphviz rainbow fills or unclickable static SVGs — keep clean pan/zoom, crisp orthogonal/curved hairlines, and muted surface fills (`<= 5%` accent budget!).
3. **`Harmonic Aristotle` & `Axiom Axle` (Formal Math Proof Workspace UX):**
   - *Adopt:* Clear human-readable separation between **natural-language mathematical intuition** (what an advisor reads first!) and **formal kernel trace** (tactic steps, Lean goals, `leanchecker` receipt, standard axioms `{propext, Classical.choice, Quot.sound}`), with explicit `PROVED / REFUTED / OPEN` claim chips and expandable proof steps.
4. **`Orca` / `Herdr` / `BB` / `Linear` (Native Agent Harness Craft):**
   - *Adopt:* Ultra-calm dark matte graphite (`#111214` / `#16181B` / `#1D2024`, NEVER pitch `#000000` or purple neon!), 1px crisp structural hairlines, generous whitespace, keyboard-first (`Cmd+K` command palette, `1/2/3` center mode switch, `[` / `]` panel collapse), collapsible tool-call rows, tabular monospace numerals (`font-variant-numeric: tabular-nums`), `115ms cubic-bezier(0.23, 1, 0.32, 1)` tactile transitions, and a warm archival Light reading theme (`#F6F3EC` / `#FAF8F3`, `#1E1B18` ink, APCA high contrast) specifically tuned for reading Russian defense briefs and math proofs.
5. **Hard Anti-Slop Red Lines (ZERO tolerance in ALL 3 prototypes):**
   - NO purple/indigo/cyan AI-SaaS neon glows, NO rotary dials, NO flip-clocks, NO fake vanity sparklines, NO chunky KPI card grids, NO pill-badge soup, NO ALL-CAPS micro-eyebrows over every card, NO `Herdr`/`BB`/`SSH`/`cloud-worker` implementation leakage in the normal user UI!

---

## 3. Three Radically Distinct `/prototype` Concepts for Phase 1 (`Astra`)

All 3 prototypes live behind a single ultra-discreet floating switcher bar at the top/bottom corner (`Concept A | Concept B | Concept C` · `Dark | Light` · `Owner | Advisor`), loaded with **100% real `BSU T-1` + Phase B pilot data** (`BSU T-1` Stage 7 verified, `Tuza 1981` active moonshot Stage 4, `BSU T-2` admitted Stage 3, `T-3` Stage 3, plus a realistic advisor `Inbox` proposal & `hints.jsonl` flow):

- **Concept A — «Nocturne Harness» (Linear / BB / Orca Precision):**
  - Tight, razor-clean 3-panel native desktop harness. Matte graphite dark / warm alabaster light, 1px hairline rails, collapsible left track list, horizontal 1-line `01..07` stage ribbon with inline tabular metrics, clean `Split / Graph / Worklog` center where the interactive SVG Theorem Blueprint DAG sits smoothly above a structured collapsible agent reasoning & Lean diff stream, and a sleek right Workbench Inspector (`Lean`, `Verify`, `Paper & DEFENSE_RU`, `Advisor Hints & Notes`).
- **Concept B — «Cartographer Desk» (Graph-First Architectural Workbench, Verso + OpenResearch DNA):**
  - Gives maximum breathing room to the **interactive Dependency & Hypothesis Lineage Canvas** (pan/zoom, toggle between *Theorem Blueprint DAG* and *7-Stage Lineage Tree* showing falsified dead-ends vs surviving lemmas), with an unobtrusive floating/docked **Worklog & Advisor Steer Drawer** and a clean typographic **Reading Sheet** (`EB Garamond` / `IBM Plex Sans` + `JetBrains Mono`) when inspecting `DEFENSE_RU.md`, `paper.tex`, or referee verdicts.
- **Concept C — «Editorial Monograph Studio» (Calm Academic Reader + Minimalist Agent Rail):**
  - Designed explicitly with the **scientific advisor's reading comfort** as co-equal to the engineer's cockpit: generous editorial margins, clean mathematical prose & Russian `DEFENSE_RU` / `Statement Audit` as first-class citizens alongside a calm collapsible proof timeline and interactive mini-DAG that expands seamlessly to full `Graph Focus`. Ultra-low chrome, almost book-like clarity in Light mode and calm obsidian ink in Dark mode.


---

## 4. Locked Phase 1 Owner Visual Verdict (2026-12-18 — MANDATORY FOR PHASE 2 STAGE 2–6)

Owner reviewed the live Phase 1 prototypes (`https://cloud-bb-worker--18449.getbb.app`) and locked the exact production visual baseline for `apps/studio`:

1. **Base Layout — Strictly Clean `Concept A` (`Nocturne Harness`), ZERO B/C Bloat:**
   - Do **NOT** mix in Concept B's horizontal 4-column Cartographer layout or Concept C's standalone Editorial Monograph layout. Build strictly on **clean Concept A** (collapsible Left Sidebar -> Top 1-line `01..07` Stage Rail + `Split | Graph | Worklog` center -> collapsible Right Inspector).
2. **Dark Palette — Orca-Style Deep Neutral Black (ZERO Blue/Slate Cast) + BB-Style Theme Engine:**
   - Eliminate Concept A Dark's cool blue-slate tint. Default Dark theme MUST be **Orca Obsidian** — deep neutral/achromatic charcoal-black (`#09090B` / `#0E0E10` / `#141416`, zero blue hue, crisp warm-white primary ink `#ECECE8`, muted secondary `#8B8B90`, 1px structural hairlines `#222226`, restrained functional status dots only).
   - Keep **Warm Paper Light** (owner confirmed the Light palette looks great).
   - Ship a **BB-style Theme Customizer** (`Appearance` drawer/modal persisted per user account): curated built-in presets (`Orca Obsidian`, `Graphite`, `Warm Paper`, `High-Contrast Ink`) + customizable surface tone, accent color, and contrast sliders so Dmitry and his advisor can each pick/tune their own palette comfortably.
3. **De-Slop Top-Right Chrome & Inspector Tabs:**
   - Remove the prototype `A/B/C` pill switcher bar completely; replace with an ultra-quiet native header (run title, discreet theme/appearance trigger, clean user role menu).
   - Remove decorative icons glued onto every Right Inspector tab (`</> Lean`, `✓ Verify`, `📄 Paper`, `💬 Hints & notes`) — use pure clean text-only tabs (`Lean`, `Verify`, `Paper`, `Notes`) with a crisp `1px` active underline (BB/Orca discipline).
4. **De-Slop Left Sidebar Run List:**
   - Remove boxy rounded card borders and the 7-segment colored stage dash bars (`— — — — — — — 07`) on every sidebar row.
   - Replace with flat, calm, borderless BB/Herdr/Orca list rows: **one `6px` status dot** + run title + quiet right-aligned monospace stage fraction (`07/07`, `04/07`, `03/07`). (The full 7-stage rail appears once cleanly at the top of the selected run.)
5. **Metrics Polish:**
   - Fix single-wave completed runs (`BSU T-1`) displaying `0 waves` -> render cleanly (`Wave 1` / `1 wave`).
6. **Production Boundaries & Cutover Discipline:**
   - Build production code cleanly under `internal/studio/`, `cmd/ar-studio/`, `apps/studio/` (including `src-tauri/` and `.github/workflows/studio-release.yml` for Linux/Windows/macOS builds) inside `~/worktrees/ar-studio-v2` (`feat/research-studio-v2`).
   - **NEVER touch live `ar-observer.service` on `:8447` or `apps/observer/`** until Stage 6 live verification passes and Dmitry explicitly approves cutover!
