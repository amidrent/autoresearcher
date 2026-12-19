# Atomic Tickets — Autoresearcher `v0.4.1` (Revision 3)

- **Governing Spec:** `SPEC_AR_V041_HYGIENE_TRUST_V3.md` (Revision 3 — sanitized, 100% public-hygiene-clean for verbatim materialization under `docs/plans/v041/`)
- **Base Commit:** `fe4f429a8fc025f4545b367d0ce6bb10167dad10`
- **Commit Identity:** All new `v0.4.1+` commits MUST use `user.name = amidrent` and the owner's GitHub noreply email (`<owner-handle>` + `@users.noreply.github.com`) forward-only (NO history rewrite of `036e652..fe4f429`).
- **Execution DAG (100% Non-Circular):**
  - **Wave A (Prerequisite):** `V41-T01` (Hygiene forward-fix + `--check-range` + hashed denylist + `Makefile` `verify-ci` + `0.4.1.dev0` dev stamp + verbatim materialization of hygiene-clean `docs/plans/v041/` docs). Merged to `feat/v041-hygiene-trust-v3` FIRST so every downstream worktree starts with `0` index hygiene violations!
  - **Wave B (Parallel, Disjoint `AllowedPaths`, Branched from `V41-T01`):** `V41-T02` (`ar_tools` dedupe + TUI `renderResult` + RO dark `settings.json`) ∥ `V41-T03` (`Policy v3` + self-verifying `PriorPolicies` across archival replay Stages 1–7 + `AuxModelFamilyMap` + 4-family router + `Scorecard.WorkerTemplate` tests).
  - **Wave C (Unified Atomic Integration, Branched from `V41-T02` + `V41-T03`):** `V41-T04` (Atomic/resumable `trust-init --upgrade-additive` + template-free `ar-redteam-runner.py` / `ar-pc-runner.py` / `ar-proof-runner.py` + `live_host_test.go` + `AGENTS.md`).
  - **Wave D (Release Gate):** `V41-T05` (Stage 5 dual blind review on `0.4.1.dev0` → Stage 6 Phase A frozen `0.4.1.dev0` live `D-118` gate with persisted `Quasar-GD` + pre-upgrade `v2` `BTN-STD-1` → Phase B version-only `0.4.1` stamp → exact-final-SHA re-verification including host `pytest` → `git push origin main`).
- **Worktree & Docker L1 Discipline (`R2-02`):** One isolated `git worktree` per ticket; commit changes in the worktree BEFORE running offline Docker L1 `make verify-ci`; mount BOTH `-v "$WT:$WT:rw"` AND `-v "$REPO_GIT:$REPO_GIT:ro"` with `-w "$WT"` so linked-worktree `.git` resolves inside `df3-l1-sandbox:local`; NEVER use `neon-worker` / `agy gemini-4-neon` (`D-144`).

---

## `V41-T01` — Hygiene Forward-Fix, Span-Exact Retina Exemption, Hashed Denylist, `--check-range` & `0.4.1.dev0` Dev Stamp

- **Depends On:** None (Wave A — prerequisite for all downstream tickets)
- **AllowedPaths:**
  - `VERSION`
  - `pyproject.toml`
  - `internal/version/version.txt`
  - `internal/version/version_test.go`
  - `Makefile`
  - `verification/gates/verify_public_hygiene.py`
  - `engine/tests/test_public_hygiene.py`
  - `apps/studio/src-tauri/src/config.rs`
  - `docs/STUDIO_V2_BRIEF_AND_REFS.md`
  - `docs/specs/RESEARCH_STUDIO_V2_SPEC.md`
  - `internal/studio/rbac_test.go`
  - `internal/studio/scanner_test.go`
  - `docs/plans/v041/SPEC_AR_V041_HYGIENE_TRUST_V3.md`
  - `docs/plans/v041/TICKETS_AR_V041_HYGIENE_TRUST_V3.md`
- **Deliverables:**
  1. Materialize approved public-hygiene-clean `docs/plans/v041/{SPEC,TICKETS}_AR_V041_HYGIENE_TRUST_V3.md` verbatim (`0` violations under unweakened scanner + operational denylist per `R2-01`) and stamp `0.4.1.dev0` across `VERSION`, `pyproject.toml`, `internal/version/{version.txt,version_test.go}`.
  2. Forward-fix all 9 Studio v2 violations in `config.rs:242`, `STUDIO_V2_BRIEF_AND_REFS.md:3,4,20`, `RESEARCH_STUDIO_V2_SPEC.md:35`, `rbac_test.go:99`, `scanner_test.go:196,197,206` preserving runtime test vectors.
  3. Implement span-exact Retina icon exemption in `verify_public_hygiene.py` (`COMBINED_NO_EMAIL_RE` run independently of `personal_email`; path check strips only trailing `icons/[A-Za-z0-9._-]+@[23]x\.png$`; same-line real emails never masked).
  4. Implement `--private-denylist` / `AR_PRIVATE_HYGIENE_HASHES` (default `~/.local/state/autoresearcher/private-hygiene-hashes.txt` with strict `lstat`/regular/`0600`/owner/nonempty fail-closed validation; NFKC+casefold tokenization; denylist-aware `_safe_display_path` redaction).
  5. Implement `--check-range <base>..<head>` + optional `--legacy-header-until <cutoff>` with per-parent continuous inheritance (rejects fix-then-reintroduce, identical endpoints still run tip-tree check, merges, sensitive filenames, NEVER inherits `[private_denylist]` or commit messages/names, applies `COMBINED_NO_EMAIL_RE` + `[private_denylist]` unconditionally to `%ae`/`%ce` email headers per `R2-06`; passes `-c safe.directory=<repo>` on all `git` calls).
  6. Wire real index scan + `AR_PRIVATE_HYGIENE_HASHES` forwarding + `engine/tests/test_public_hygiene.py` in `CI_PYTEST_STDLIB_TESTS` inside `Makefile` (`verify-ci` and `verify-public-hygiene`).
  7. Add `engine/tests/test_public_hygiene.py` using ONLY dynamically concatenated synthetic forbidden tokens (test source itself scans clean!) covering Retina adversarial controls, hashed denylist (`0600`/symlink/empty/malformed/filename redaction), `--check-range` (inheritance, reintroduction, `--legacy-header-until`, noreply-header with embedded denylist slug `R2-06`, merges, identical endpoints tip check, `[private_denylist]` non-inheritance), and end-to-end `make verify-public-hygiene` failures on missing/malformed/comment-only/matching `AR_PRIVATE_HYGIENE_HASHES`.
- **Verification Gate:** Committed worktree passes linked-worktree offline Docker L1 `make verify-ci`, host `make verify-public-hygiene` (`-B` and `-B -O`), and `python3 -B verification/gates/verify_public_hygiene.py --check-range 036e652..HEAD --legacy-header-until fe4f429` + `--check-range fe4f429..HEAD` with `0` violations.

---

## `V41-T02` — `ar_tools` Adapter Dedupe, Unicode-Safe Compact `renderResult` & RO Dark `settings.json`

- **Depends On:** `V41-T01` (Wave B — parallel with `V41-T03`)
- **AllowedPaths:**
  - `scripts/ar-proof-runner.py`
  - `engine/tests/test_proof_runner.py`
  - `engine/tests/test_v4_host_tools.py`
- **Deliverables:**
  1. Update `TOOL_ADAPTER` strictly inside `scripts/ar-proof-runner.py:220-238` implementing the exact deterministic `formatReply(reply)` contract (`structuredContent` canonical ONLY when non-null non-array object and `isError !== true`; drops duplicate JSON text blocks via recursive canonical comparison; preserves non-duplicate extra text and non-text blocks; preserves `structuredContent: null` and `isError: true` text verbatim; NO `details.fullText`).
  2. Add zero-dependency `renderResult(result, options, theme, context)` returning a Pi `Component` (`{ render(width), invalidate() }`) that strips ANSI/ASCII control bytes and enforces exact visible display width (wide CJK/emoji = 2, combining = 0, Lean Unicode/Cyrillic = 1) for collapsed and expanded views.
  3. Mount minimal RO dark `settings.json` (`{"theme":"dark"}`, `0600`) inside `ar-proof-runner.py` `sandbox()` without exposing host `~/.pi/agent/settings.json`.
  4. Add unconditional pure-Python contract tests in `engine/tests/test_proof_runner.py` (ZERO `pytest.skip()` so `--require-complete` passes in Docker L1 per `R2-03`!) AND unconditional host `/usr/bin/node` golden tests in `engine/tests/test_v4_host_tools.py` (duplicate JSON, `structuredContent: null`, `isError: true`, mixed content, narrow `width=12`, Lean Unicode, Cyrillic, wide glyphs, ANSI stripping).
- **Verification Gate:** Committed worktree passes linked-worktree offline Docker L1 `make verify-ci` AND host `pytest engine/tests/test_proof_runner.py engine/tests/test_v4_host_tools.py` (zero edits to `internal/proof/tool_proxy.go`).

---

## `V41-T03` — Policy `v3`, Self-Verifying `PriorPolicies` Across Archival Replay, `AuxModelFamilyMap`, 4-Family Router & `Scorecard.WorkerTemplate` Replay

- **Depends On:** `V41-T01` (Wave B — parallel with `V41-T02`, completely disjoint `AllowedPaths`)
- **AllowedPaths:**
  - `internal/novelty/auth.go`
  - `internal/novelty/auth_test.go`
  - `internal/novelty/keycheck.go`
  - `internal/novelty/v3_auth.go`
  - `internal/novelty/v3_auth_test.go`
  - `internal/paper/router.go`
  - `internal/paper/router_test.go`
  - `internal/admission/evaluate.go`
  - `internal/admission/evaluate_test.go`
  - `internal/admission/problem.go`
  - `internal/admission/problem_test.go`
  - `internal/pipeline/check.go`
  - `internal/pipeline/paper.go`
  - `internal/pipeline/referee.go`
  - `internal/pipeline/paper_runner.go`
  - `internal/pipeline/paper_orchestrator_test.go`
  - `internal/pipeline/v4_family_test.go`
  - `internal/pipeline/fixture_test.go`
  - `internal/pipeline/herdr_test.go`
- **Deliverables:**
  1. Extend `novelty.Policy` to `v3` (exact 4 operational families `{"google","openai","anthropic","deepseek"}`) while keeping `v2` (exact 3 families) intact in `LoadPolicy`, `keycheck.go`, `v3_auth.go` (enrolling `"deepseek"` strictly in `V3ModeDecision` with `Downgrade == 0` and `V3PCReview`, preserving `sweep`/`owner` authority on all other domains per `R2-04`!), and `internal/paper/router.go:76`.
  2. Implement `PriorPolicies []PriorPolicy` (`omitempty`) + exported `Policy.ResolveArchivalPolicy(b ClearanceBundle) (Policy, error)`:
     - `VerifyClearance` (live) authorizes ONLY current `p.Digest()` (never `PriorPolicies`).
     - `VerifyClearanceArchival` verifies historical `v2` bundles strictly against the reconstructed `v2Pol`.
     - Propagate the authenticated historical `effPolicy` consistently across archival Stages 1–7 in `internal/pipeline/check.go`, `internal/admission/{evaluate,problem}.go`, `internal/pipeline/{paper,referee}.go` (`R2-07`), while keeping live mode strictly on active `v3` policy!
     - Test non-default `v2` model-alias + `"anthropic"` L3 vote full archival replay Stages 1–7 under upgraded `v3` (and live-mode rejection!), forged `"deepseek"` vote rejection on `v2` digest, and byte-identical `v2` canonical bytes for both `nil` and non-nil empty `PriorPolicies`/`AuxModelFamilyMap`.
  3. Implement `AuxModelFamilyMap map[string]string` (`omitempty`) + exported `Policy.AllowsAuxModel(model) (string, bool)` banning `gemini-helium` from `ModelFamilyMap`/scientific/PC/prover/red-team paths while positively verifying aux-role allowance.
  4. Implement `primaryPCFamily()` + 4-family `actor(c)` + `routeInitial()` binding (`d.Family == wantFamily`) + `paperShim` `"deepseek"` support in `internal/pipeline/paper_runner.go` (fail-closed when `< 2` disjoint non-contributing families exist!).
  5. Keep shared `testkeys`/`runfixture` untouched (`v2`); add local isolated `v3` 4-family 6-key helper in `internal/pipeline/fixture_test.go` testing full signed 2-family `google+openai` `BOUNDED_MOONSHOT` traversing `PaperRun` → `routeInitial` (`deepseek`) → C0/C1/C2/C3 (`deepseek` + `anthropic`) → Stage 7 `pipeline-check` PASS, negative substituted-family rejection in `routeInitial()`, and preserved `v2` `< 2` free-family fail-closed behavior (`v4_family_test.go`).
  6. Add `Scorecard.WorkerTemplate` byte-identical legacy replay & mutation-rejection tests (`internal/admission/evaluate_test.go`) and no-global-templates Herdr tests (`internal/pipeline/herdr_test.go`).
- **Verification Gate:** Committed worktree passes linked-worktree offline Docker L1 `make verify-ci` (`go test -race ./...` + `pytest` + real hygiene scan).

---

## `V41-T04` — Unified Atomic Trust `v3` Installer (`--upgrade-additive`), Template-Free Runners & `AGENTS.md`

- **Depends On:** `V41-T02`, `V41-T03` (Wave C)
- **AllowedPaths:**
  - `internal/cli/trust.go`
  - `internal/cli/trust_test.go`
  - `internal/paper/live_host_test.go`
  - `scripts/ar-redteam-runner.py`
  - `scripts/ar-pc-runner.py`
  - `scripts/ar-proof-runner.py`
  - `engine/tests/test_redteam_runner.py`
  - `engine/tests/test_pc_runner.py`
  - `engine/tests/test_proof_runner.py`
  - `AGENTS.md`
- **Deliverables:**
  1. `internal/cli/trust.go`:
     - Add `--upgrade-additive` (mutually exclusive with `--force`) and repeatable `--import-prior-policy <path>`.
     - Stop creating/opening/writing `~/.config/herdr-core/templates/pi-neon-ro.md` (keep `--templates-dir` as ignored deprecated no-op).
     - Upgrade `installFile` with `f.Chmod(mode)` + `f.Sync()` + opened parent directory FD `Sync()`.
     - Implement 4-state crash-resumable upgrade machine (stale `.init-*` cleanup under `flock`: `0600` in `d/` and `keys/`, `0600` or `0700` in `runners/` per `R2-05`; State 1 `v2->v3`, State 2 pre-policy resume reusing validated `redteam-deepseek.ed25519` via `trustedPublicKey` + `NewKeyFromSeed` + `ed25519KeyID`, State 3 `v3` idempotence preserving `PriorPolicies`/`ArchiveManifestSHA256`/`AlphaXivToolNames`, State 4 fail-closed).
     - Provision template-free `redteam-{google,openai,anthropic,deepseek}`, 20 `pc-*` shims, and 8 `proof-*` shims.
  2. `scripts/ar-redteam-runner.py`:
     - Remove `template_command()`, `--template`, `--templates-dir` (zero reads of `templates/*.md`).
     - Pin in-repo argv: `google` (Pi + `--session-dir /run/ar-transcript` + `--unshare-user --disable-userns`), `deepseek` (Pi `opencode-go/deepseek-v4.1-flash` + `--session-dir /run/ar-transcript` + single-provider `auth.json` + `--unshare-user --disable-userns`), `openai` (pinned interactive **Codex CLI** `-s read-only -a never --no-daemon` + `.codex/auth.json`, NO `codex exec`), `anthropic` (`agy --no-server --dangerously-skip-permissions --model claude-opus-5-5-high` + `settings.json` `useG1Credits:false` + `onboarding.json` + `PLANNER_RESPONSE` transcript verification + `--unshare-user --disable-userns`).
     - Verify served model in Pi (`deepseek` mandatory, `google` when present) and `agy` (`anthropic` mandatory) transcripts, check echo of BOTH original and post-run refreshed auth copy, and validate exact 6 `v3` keys.
  3. `scripts/ar-pc-runner.py` & `scripts/ar-proof-runner.py`:
     - Enroll `deepseek` (`opencode-go/deepseek-v4.1-flash`) in `ar-pc-runner.py`, update `KEYS` to exact 6 `v3` keys in both scripts, preserve `exec_pinned()` intermediary in `ar-proof-runner.py`.
     - Remove `["--no-session"]` fallback in `ar-pc-runner.py:163` (mandatory `--session-dir /run/ar-transcript`).
     - Enforce single-provider `auth.json` isolation for `deepseek`, no PTY fallback for `deepseek`/`anthropic`, Pi transcript `provider`/`model` verification on all assistant turns, and original + refreshed auth echo rejection.
  4. Update `internal/cli/trust_test.go`, `internal/paper/live_host_test.go` (adding `"deepseek"` across all 5 PC roles in `TestF8LiveDrafterAndPC`), and `engine/tests/test_{redteam,pc,proof}_runner.py` (preserving ALL existing security assertions + adding crash-injection recovery tests including `0700` `.init-*` in `runners/` per `R2-05`, installed-shim execution & Ed25519 signature interop tests, refreshed-credential echo tests, served-model mismatch tests, and zero-templates-dir tests).
  5. Update `AGENTS.md:21-23` operational routing docs to match template-free runners, pinned Codex L3 `openai`, `agy` Opus, and 4-family policy.
- **Verification Gate:** Committed worktree passes linked-worktree offline Docker L1 `make verify-ci` AND host `pytest engine/tests/test_public_hygiene.py engine/tests/test_redteam_runner.py engine/tests/test_pc_runner.py engine/tests/test_proof_runner.py engine/tests/test_v4_host_tools.py` (`R2-09` exact filenames!).

---

## `V41-T05` — Stage 5 Dual Blind Review, Stage 6 Frozen `0.4.1.dev0` Live `D-118` Gate, `0.4.1` Stamp & `git push origin main`

- **Depends On:** `V41-T04` (Wave D)
- **AllowedPaths (Version-Only Stamp Commit ONLY):**
  - `VERSION`
  - `pyproject.toml`
  - `internal/version/version.txt`
  - `internal/version/version_test.go`
- **Deliverables:**
  1. Complete Stage 5 dual blind review (`5A` spec-compliance + `5B` security/quality across independent non-author families, zero `neon-worker`/`agy gemini-4-neon`) on clean `0.4.1.dev0` SHA → `APPROVE` (0 P0/P1).
  2. Execute full Stage 6 Phase A live `D-118` gate on frozen `0.4.1.dev0` binary (spec §6.3 Phase A):
     - Persist pre-upgrade baseline runs (`Quasar-GD` = `2026-12-wave3a-quasar-gd`, pre-upgrade real `v2`-signed `BTN-STD-1` = `2026-12-btn-std1-conic-aarc`, plus `bsu-t1`, `bsu-t2`, `moonshot-tuza-1981` per `R2-08`) and owner-signed `ArchiveManifest v3` + `--legacy-attestation` envelopes under `~/.local/state/autoresearcher/v041-acceptance/`.
     - Upgrade live `~/.local/state/autoresearcher/trust` via `trust-init --upgrade-additive --import-prior-policy .../clearance-policy-18.json --lean-root ...` (5 prior keys SHA-256 unchanged, `redteam-deepseek.ed25519` added `0600`, 0 writes in `~/.config/herdr-core/templates/`, idempotent re-run exit `0`).
     - Replay all 5 persisted `v2` runs (`Quasar-GD`, `BTN-STD-1`, `bsu-t1`, `bsu-t2`, `moonshot-tuza-1981`) under live `v3` policy → 5/5 `PASS` with unchanged hashes.
     - Execute live `pc-router-deepseek` signed-output smoke (`novelty.VerifyV3` PASS + verified `opencode-go/deepseek-v4.1-flash` transcript), live `redteam-deepseek` smoke, host `go test -tags=host_lean -race -p 1 ./...`, and full host `pytest`.
     - Populate off-Git `~/.local/state/autoresearcher/private-hygiene-hashes.txt` (`0600`, strictly private/unpublished tokens).
  3. Execute Stage 6 Phase B (spec §6.3 Phase B): version-only `0.4.1` stamp committed with the owner's GitHub noreply email identity, fast-forward local `main`, rebuild static `bin/autoresearcher` (`0.4.1`), re-run idempotent `trust-init`, and on the **EXACT final `main` SHA** re-run ALL of:
     - Offline Docker L1 `make verify-ci` (with mounted `AR_PRIVATE_HYGIENE_HASHES` `:ro`),
     - Host `make verify-public-hygiene` (`-B` and `-B -O` with `AR_PRIVATE_HYGIENE_HASHES`),
     - `--check-range 036e652..HEAD --legacy-header-until fe4f429` AND `--check-range fe4f429..HEAD` (with `--private-denylist`),
     - Host `pytest engine/tests/test_public_hygiene.py engine/tests/test_proof_runner.py engine/tests/test_redteam_runner.py engine/tests/test_pc_runner.py engine/tests/test_v4_host_tools.py` (`R2-09`!),
     - Archival replay on `Quasar-GD`, `BTN-STD-1`, `bsu-t1`, `bsu-t2`, `moonshot-tuza-1981` with the final `0.4.1` binary (5/5 `PASS`, unchanged hashes).
  4. Write `~/.local/state/autoresearcher/v041-acceptance/ACCEPTANCE_MANIFEST.json` (recording final SHA, binary SHA-256, 6 key SHA-256s, and every gate receipt), clean temporary worktrees, execute `git push origin main` (NO public tag/release!), and verify `git rev-parse main == git rev-parse origin/main`.
