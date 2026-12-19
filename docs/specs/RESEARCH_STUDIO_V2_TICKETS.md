# Autoresearcher Research Studio v2 — Atomic Execution Tickets

- **Spec Reference:** [RESEARCH_STUDIO_V2_SPEC.md](RESEARCH_STUDIO_V2_SPEC.md) (`v1.3 — FROZEN`)
- **Worktree:** `<WORKTREE_DIR>` (branch `feat/research-studio-v2`)
- **Strict Execution Order:** `T1 -> T2 -> T3 -> T4 -> T5` (strictly sequential dependency chain; zero overlapping file ownership).
- **Scope Fence Notation:** All `AllowedPaths` use Darkfactory controller-compatible exact filenames or directory prefixes ending in `/` (no `**` globs).
- **Do-Not-Touch (All Tickets):** `apps/observer/`, `internal/observer/`, `cmd/ar-observer/`, `internal/v6/verifier/`, `internal/admission/`, live systemd `ar-observer.service` on `:8447`, `~/projects/autoresearcher`, `~/worktrees/ar-phase-b-pilot` (read-only inspection only).

---

## Ticket T1 — Go Persistence, Argon2id Auth, Hardened RBAC & Audit Log

- **Goal:** Implement pure-Go SQLite persistence (`modernc.org/sqlite` WAL), Argon2id password hashing with DoS semaphore, session cookies + TTL + immediate revocation hooks, CSRF + Origin defense, sliding-window rate limiting with rightmost-hop proxy trust, strict `owner`/`advisor` RBAC + last-owner guard, Hard Red Stop guard, and complete append-only `audit_log`.
- **Depends On:** None
- **AllowedPaths:**
  - `go.mod`
  - `go.sum`
  - `internal/studio/db.go`
  - `internal/studio/db_test.go`
  - `internal/studio/auth.go`
  - `internal/studio/auth_test.go`
  - `internal/studio/rbac.go`
  - `internal/studio/rbac_test.go`
- **Deliverables:**
  1. Add `golang.org/x/crypto` to `go.mod` / `go.sum`.
  2. SQLite schema (`users`, `sessions`, `annotations`, `proposals`, `verdicts`, `budget_overrides`, `run_lineage`, `audit_log`) with `WAL`, `foreign_keys=ON`, `busy_timeout=5000`, `0700` dir / `0600` DB file, symlink rejection.
  3. Argon2id (`m=65536, t=3, p=1`, 16B salt, 32B key, PHC format), semaphore max 4 (2s wait -> `503 Retry-After`), password length `12..256` bytes, dummy Argon2id on unknown user, uniform `401` for unknown/wrong/disabled credentials with exact reason in `audit_log`.
  4. 256-bit random sessions (SHA-256 hashed in DB, `idle 24h`, `absolute 7d`), CSRF token, sliding-window rate limiter (`5/5m` `(ip,login)`, `20/5m` `ip` -> `429`), rightmost-hop `--trust-proxy-loopback`, last-owner lockout guard (`409`), per-user `AppearancePreferences` validation & persistence, complete `audit_log` writer.
- **L1 Verification:** `go test -race -count=1 ./internal/studio/...` + `go vet ./internal/studio/...` + `.quality.toml` function limits (`CC <= 10`, `lines <= 80`, `params <= 4`).

---

## Ticket T2 — Live `runs/` Scanner, Production Hint Boundary Hook, Tightening Budget Guard, `RunnerAdapter`, SSE & `ar-studio` Server/CLI

- **Goal:** Implement the `os.Root`-confined live `runs/` scanner & Lean 4 DAG indexer, production non-PTY boundary hint delivery + tightening budget guard in `internal/pipeline/` + `internal/cli/pipeline.go`, idempotent `hints.jsonl` + audit reconciliation, pluggable `RunnerAdapter` (`ReadOnlyAdapter`, `LocalCLIAdapter`, `HerdrAdapter`) with Stage 6 validation and non-destructive child-scaffold `restart`, RBAC-filtered SSE broker, full HTTP API server, and `cmd/ar-studio` CLI.
- **Depends On:** `T1`
- **AllowedPaths:**
  - `internal/pipeline/hints_boundary.go`
  - `internal/pipeline/hints_boundary_test.go`
  - `internal/pipeline/worker.go`
  - `internal/pipeline/controller.go`
  - `internal/pipeline/controller_test.go`
  - `internal/cli/pipeline.go`
  - `internal/cli/pipeline_test.go`
  - `internal/studio/scanner.go`
  - `internal/studio/leanindex.go`
  - `internal/studio/scanner_test.go`
  - `internal/studio/hints.go`
  - `internal/studio/hints_test.go`
  - `internal/studio/runner.go`
  - `internal/studio/runner_local.go`
  - `internal/studio/runner_herdr.go`
  - `internal/studio/runner_test.go`
  - `internal/studio/stream.go`
  - `internal/studio/stream_test.go`
  - `internal/studio/server.go`
  - `internal/studio/server_test.go`
  - `cmd/ar-studio/main.go`
  - `cmd/ar-studio/main_test.go`
  - `apps/studio/embed.go`
  - `apps/studio/dist_placeholder.txt`
- **Deliverables:**
  1. Production pipeline boundary hooks (`internal/pipeline/hints_boundary.go`, `worker.go`, `controller.go`, `internal/cli/pipeline.go`):
     - `syncHintsAtBoundary` writes ALL unacknowledged hints (`queued` + previously `delivered` not yet ACKed) to `04_proof/hints_inbox.json` (tested: H1 delivered + H2 queued before ACK keeps BOTH H1 and H2 in `hints_inbox.json`), appends `delivered` for newly synced `queued` hints, and reads `04_proof/hints_ack.jsonl` (`acknowledged`) on wave boundaries; `goalCommand` authorizes provers to read `hints_inbox.json` and append `hints_ack.jsonl` (zero PTY writes).
     - Tightening-only `--max-waves-override` / `--max-wall-minutes-override` wired cleanly into `controller.execute` so tighter limits finalize `c.stopped` with valid `guard_state.json`/`run_meta.json` using standard pipeline statuses (`budget_exhausted` / `barrier_documented`).
  2. Scanner with `internal/pipeline/files.go`-grade containment, raw-byte SHA-256 verification BEFORE text sanitization, deterministic `stages[]` / `integrity_ok` / `historical_complete` / `eligible_for_new_compute` (live TTL verified via signed `sweep.ttl_hours` <= 24h), `409 Conflict` on tampered receipt-bound docs/PDF, `X-Artifact-SHA256` on unbound `DEFENSE_RU.md`/`BARRIER_REPORT.md`, Stage 06 & Stage 07 verdict fingerprints covering ALL `review.Bindings` + reports + `DEFENSE_RU.md` (with regression test for `claim_map.json` change flipping `superseded: true`), pinned `BSU T-1` oracle (20 nodes, 54 edges, 3 claims), `waves_display >= 1` (`Wave 1`) preserving raw counters, rich worklog events.
  3. Mandatory `idempotency_key` on `POST /api/runs/:id/hints` (`400` if missing), deterministic `hint_id`, startup audit reconciliation + failure-injection test (append -> audit failure -> restart -> retry -> exactly 1 hint & 1 audit row) + `--read-only-runs` enforcement (`409`).
  4. `RunnerAdapter` mapping `admit`, `proof-run` (with `--clearance-policy` + tightening overrides), `paper-run` (`--paper-cmd --run-dir <absRunDir> --no-external-publish` + mandatory `pipeline.Check(..., throughStage=6)`), `stop`, and non-destructive `restart` (in-place if `freshForLaunch`; else child scaffold `<id>-r<n>` copying `01_intake/` with ONLY `run_id` updated in `problem.json` and `parent_run_id` stored strictly in SQLite `run_lineage`, returning `201` with `requires_admission: true`).
  5. RBAC-filtered SSE `/api/events` (`RevokeUser` immediate disconnect, caps 5/user & 64 global), Hard Red Stop `403` on `/api/runs/:id/actions/publish`, `cmd/ar-studio` fail-closed CLI, and `apps/studio/embed.go` (`//go:embed dist*`).
- **L1 Verification:** `go test -race -count=1 ./internal/studio/... ./cmd/ar-studio/... ./internal/pipeline/... ./internal/cli/...` + `go vet` + `.quality.toml` checks.

---

## Ticket T3 — Production Concept A Web Frontend (`apps/studio/`) with All 5 Owner Refinements

- **Goal:** Build the production React 19 + TypeScript + Vite Research Studio UI strictly on clean **Concept A (`Nocturne Harness`)** wired 100% to live `ar-studio` API + SSE (zero mock `localStorage` state, zero Concept B/C, zero `A/B/C` switcher, zero `TactileJig`).
- **Depends On:** `T2`
- **AllowedPaths:**
  - `apps/studio/index.html`
  - `apps/studio/package.json`
  - `apps/studio/package-lock.json`
  - `apps/studio/tsconfig.json`
  - `apps/studio/vite.config.ts`
  - `apps/studio/.gitignore`
  - `apps/studio/src/`
  - `apps/studio/scripts/`
  - `apps/studio/public/`
- **Deliverables:**
  1. **Orca Obsidian Default Dark Theme** (`#09090B` / `#0E0E10` / `#141416` / `#1E1E20`, `|B - R| <= 3`, `--ink: #ECECE8`, `--muted: #B5B5B8`, `--soft: #8B8B90`) + **Graphite**, **Warm Paper**, **High-Contrast Ink** + **BB-Style Appearance Customizer** persisted per user via `PUT /api/me/preferences`.
  2. **De-slop Top Chrome & Pure Text-Only Inspector Tabs:** Quiet native header (run title, Appearance trigger, authenticated user/role menu, owner Controls, zero `A/B/C` pills); inline Stage Rail metrics (verification badge, `sorry`, `Wave N`, wall time / effective cap); pure text-only inspector tabs (`Lean`, `Verify`, `Paper`, `Notes`) with `1px` underline and ZERO icons inside tab labels.
  3. **De-slop Flat Borderless Sidebar:** Calm BB/Herdr/Orca list rows with **ONE `6px` status dot** + run code/title + right-aligned mono stage fraction (`07/07`, `04/07`, `03/07`) — ZERO boxy card borders, ZERO 7-segment colored stage dash bars.
  4. **Complete Workflows & Desktop Server-Connect Shell:** Real Sign-In screen, `ServerConnect.tsx` (Tauri mode), session/CSRF `api.ts` (generating UUIDv4 `idempotency_key` on hint submit), live SSE updates, interactive Theorem Blueprint DAG, expandable Worklog (math summaries + Challenge/Solution Lean diff + hint lifecycle), Lean source inspector, Verify & Claim Map, Paper/PDF (`fetch` -> `Blob` URL + iframe/open fallback) & `DEFENSE_RU.md` reader with KaTeX (`trust: false`), Hints composer + raw `hints.jsonl` foldout, revision-bound Anchored Annotations, Stage 06–07 Scientific Verdict (explicitly labeled non-`attested` + `Superseded` badge when stage fingerprint changes), Inbox Proposals, Owner Run Controls (`start`/`stop`/`restart`, tightening budget caps, Hard Red Stop lock), Owner User Admin & Audit Log viewer, keyboard shortcuts (`Cmd/Ctrl+K`, `1/2/3`, `[`, `]`).
  5. **Pinned Oracles & Playwright E2E Audit (`apps/studio/scripts/studio.test.mjs`, `apps/studio/scripts/audit.mjs`):** Preserves pinned `BSU T-1` oracles (20 nodes, 54 edges, 3 claims) and boots live `ar-studio` on a scratch copy of real pilot `runs/`, verifying `owner` + `advisor` login, RBAC (accounting explicitly for expected `401`/`403` checks while requiring 0 unexpected errors), Orca-Dark neutral `|B-R| <= 3`, Warm Paper light, Appearance persistence across reload, flat sidebar, zero-icon inspector tabs, `Wave 1`, APCA (`|Lc| >= 90/60/38`), accent `<= 5%` (`max-min > 35`), XSS resilience, and zero runtime leakage.
- **L1 Verification:** `cd apps/studio && npm test && npm run build && npm run audit` + `go test -race ./internal/studio/... ./cmd/ar-studio/...` with embedded production `dist/`.

---

## Ticket T4 — Native 3-OS Tauri v2 Desktop App (`apps/studio/src-tauri/`), Packaged Linux Smoke & Release CI

- **Goal:** Implement the cross-platform Tauri v2 native desktop shell sharing `apps/studio/dist` (zero Linux-only deps), verify packaged Linux build & client smoke test, and add the 3-OS GitHub Actions release build workflow.
- **Depends On:** `T3`
- **AllowedPaths:**
  - `apps/studio/src-tauri/`
  - `apps/studio/package.json`
  - `apps/studio/package-lock.json`
  - `.github/workflows/studio-release.yml`
- **Deliverables:**
  1. Cross-platform `apps/studio/src-tauri/` implementing `get_server_config`, `set_server_config`, `get_proxy_info`, strict URL validation (`https://` or `http://127.0.0.1:<port>`), persisted config (`#[cfg(unix)]` `0600`), capability-scoped `/p/<token>/api/...` loopback bridge (strict `Host` + Tauri `Origin` + `OPTIONS` CORS preflight + per-launch cookie jar cleared on server switch + unbuffered SSE + PDF proxy), zero `gtk` crate.
  2. `.github/workflows/studio-release.yml` building Linux (`.deb`, `.AppImage`), Windows (`.msi`/`.exe`), and macOS (`.dmg`) artifacts with SHA-256 checksums on `workflow_dispatch` / `studio-v*` tags (artifact upload only; zero auto-publish).
  3. Local Linux `.deb` package build & ownership check (handling host UID > 999999 cleanly via `dpkg-deb --root-owner-group` / bundler verification) + packaged Linux client smoke test against live staging `ar-studio` verifying server config, login, SSE receipt, and PDF SHA-256 digest matching.
- **L1 Verification:** `cd apps/studio/src-tauri && cargo fmt --check && cargo clippy --all-targets -- -D warnings && cargo test` + local Linux `.deb` build & packaged smoke test.

---

## Ticket T5 — Prototype Retirement, Full Regression Gate & Two-Phase Live Staging Proof (`D-118`)

- **Goal:** Retire `apps/studio-prototype/` and `.studio-v2-phase1-task.md` cleanly (after `apps/studio/` preserves all pinned oracles and passes all gates), write operator cutover runbook, and execute two-phase Stage 6 live staging verification without touching `:8447` or mutating `~/worktrees/ar-phase-b-pilot`.
- **Depends On:** `T1`, `T2`, `T3`, `T4`
- **AllowedPaths:**
  - `apps/studio-prototype/`
  - `.studio-v2-phase1-task.md`
  - `docs/STUDIO_V2_RUNBOOK.md`
- **Deliverables:**
  1. Remove `apps/studio-prototype/` and `.studio-v2-phase1-task.md` (explicitly authorized by Phase 2 Kickoff Prompt once `apps/studio/` is green and pinned oracles are in `apps/studio/scripts/studio.test.mjs`).
  2. Write `docs/STUDIO_V2_RUNBOOK.md` covering TLS/reverse-proxy cutover from `:8447`, `ar-studio user add`, rollback, and 3-OS CI artifact & smoke verification.
  3. Phase 6A (Read-Only Real Pilot): run `ar-studio --runner readonly --read-only-runs` against real `<PILOT_RUNS_DIR>` and prove unchanged SHA-256 tree before/after.
  4. Phase 6B (Full Read+Write + Local TLS Staging on `127.0.0.1:18450`): run `ar-studio` against `/tmp/ar-studio-staging-runs/` with real `owner` + `advisor` accounts, verifying login, RBAC, `hints.jsonl`, annotations, proposals, verdicts, PDF, SSE, and HTTPS `Secure` cookie + HSTS end-to-end.
- **L1 Verification:** Zero broken references to `apps/studio-prototype`, all Go + Pipeline + Frontend + Playwright + Rust + `code-quality` checks green, Phase 6A & 6B live evidence captured cleanly.
