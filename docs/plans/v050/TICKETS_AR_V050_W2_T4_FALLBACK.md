# Atomic Ticket: Autoresearcher `v0.5.0` — `W2-T4-FALLBACK`

- **Spec Reference:** `SPEC_AR_V050_W2_T4_FALLBACK.md` (Revision 4)
- **Repository:** `autoresearcher`
- **Base SHA:** `2fbc1466b621450c80fd3c584431c9835bb51cfe` (clean `main` @ `0.5.0`)
- **Rule (`D-103`):** Single atomic ticket executed in isolated git worktree `~/worktrees/ar-w2-t4-fallback` (`feat/v050-w2-t4-fallback`), strictly bounded to `AllowedPaths`, verified by canonical offline rootless Docker L1 (`make verify-ci` in `df3-l1-sandbox:local`) + host Lean verification + `verify_public_hygiene.py`, followed by dual blind cross-family Stage 5 `5A+5B` code review and Stage 6 live `D-118` Gate D + `SIGTERM --recover` on real Colab `T4` verified by `scripts/ar-w2-eval.py --evidence-dir-t4` / `--validate-manifest-t4`.

---

## Ticket `W2-T4-FALLBACK` — Add 3rd-Tier Colab `T4` Capacity Cascade (`AI-MO/Kimina-Prover-RL-1.7B`, native `float16`)

- **Priority:** P0 (Release-blocking prerequisite for `v0.5.0` tag + GitHub Release)
- **Depends On:** `main @ 2fbc1466b621450c80fd3c584431c9835bb51cfe`
- **Worker Model:** `openai/gpt-6.3-astra` (Stage 4 interactive Herdr worker via `hc-space "Autoresearcher"`)
- **Reviewers (Stage 5 Dual Blind 5A+5B):** Two independent non-author families (e.g. `opencode-go/deepseek-v4.1-flash` + `google/gemini-4-neon` or `google/gemini-helium` per live quota; never `Claude Opus 5.5` `<10%` buffer)
- **AllowedPaths (22 files):**
  - `docs/plans/v050/SPEC_AR_V050_W2_T4_FALLBACK.md` (new — materialized Stage 3-approved spec)
  - `docs/plans/v050/TICKETS_AR_V050_W2_T4_FALLBACK.md` (new — materialized Stage 3-approved ticket)
  - `docs/plans/v050/COLAB_RUNTIME_MATRIX.json` (byte-identical to `internal/proof/colab_runtime_matrix.json`)
  - `internal/proof/colab_runtime_matrix.json`
  - `internal/proof/colab_matrix_embed.go`
  - `internal/proof/colab_matrix_embed_test.go`
  - `internal/proof/colab_cu.go`
  - `internal/proof/colab_cu_test.go`
  - `internal/proof/colab_prover.go`
  - `internal/proof/colab_sanitizer.go`
  - `internal/proof/colab_sanitizer_test.go`
  - `internal/proof/colab_worker_pin.go`
  - `internal/proof/leaf_prover.go`
  - `internal/proof/leaf_prover_test.go`
  - `internal/proof/schemas.go`
  - `internal/proof/schemas_test.go`
  - `scripts/ar-colab-worker.py`
  - `scripts/ar-w2-eval.py`
  - `scripts/ar-v050-eval.py`
  - `engine/tests/test_colab_worker.py`
  - `engine/tests/test_w2_eval.py`
  - `engine/tests/test_v050_eval.py`

### Requirements
1. **Materialize Approved Spec & Tickets:** Copy the Stage 3-approved Rev 4 `SPEC_AR_V050_W2_T4_FALLBACK.md` and `TICKETS_AR_V050_W2_T4_FALLBACK.md` byte-for-byte into `docs/plans/v050/`.
2. **Runtime Matrix & Embed Validator (`colab_runtime_matrix.json`, `COLAB_RUNTIME_MATRIX.json`, `colab_matrix_embed.go`, `colab_matrix_embed_test.go`):**
   - Update `measured_utc` to `"2026-12-22T19:00:00Z"`.
   - Add `allow_budget_downgrade_to_t4: false`, `allow_503_cascade_to_t4: true` to `cu_policy` and enforce them in `ColabCUPolicy.valid()`.
   - Add `models.kimina_rl_1_7b` (`AI-MO/Kimina-Prover-RL-1.7B`, SHA `1dfd2228afcc35b16eb008a81dfc2b2707750f78`, 1 shard `4063515640` bytes, `default_max_model_len: 16384`, `max_tokens: 2048`, `pass_n_standard: 16`, `pass_n_moonshot: 16`, `max_repair_rounds: 3`). Do NOT rotate existing Goedel model revisions.
   - Update `tier_8b.capacity_fallback_tier` to `"tier_t4"` and add `tiers.tier_t4` (`kimina_rl_1_7b`, `["T4"]`, `{"vram_ge_14gb_sm_ge_75": "float16"}`, `measured: 1320`, `conservative: 1500`, `reserve: 2000`, `next_poll: 150`, `teardown: 100`, `preflight_status: "verified_live"`, honest `live_measurements`).
   - Enforce monotonic reserve/rate ordering across `tier_t4 <= tier_8b <= tier_32b` in `Validate()`.
   - Keep `docs/plans/v050/COLAB_RUNTIME_MATRIX.json` byte-identical to `internal/proof/colab_runtime_matrix.json`; update `TestColabRuntimeMatrixMatchesDocs` digest and add positive/negative `tier_t4` `colabRate` and drift assertions.
3. **Assignment-Only 503, Pre+Post-Stop Refusal Proof, Mandatory Durable Refusal Log, Structural `refused["L4"]` Cascade & `GPUCascadeReason` Bijection (`colab_prover.go`, `colab_cu.go`, `colab_cu_test.go`, `schemas.go`, `schemas_test.go`):**
   - Replace generic `assignment503` with strict `isAssignmentCapacity503` requiring `/tun/m/assign` + `503`/`Service Unavailable` while rejecting unrelated endpoints and allocation indicators.
   - Add `(c *ColabCUController) sessions(ctx)` in `colab_prover.go`; in `stopAndFreeze()`, verify `ActiveAssignments == 0`, `BalanceMCU == StartBalanceMCU`, and `sessionAbsent` BOTH BEFORE and AFTER `stop()` before marking `s.refused = true` and calling `discardRefusal`.
   - Inside `(c *ColabCUController) discardRefusal(...)`, mandatorily persist one sanitized `ar.colab_refusal.v1` JSON line into `<RunRoot>/04_proof/colab_refusals.jsonl` (matching `proofDir = "04_proof"`) via the already-pinned stage `PinnedDir` (`0600`, `O_CREATE|O_WRONLY|O_APPEND`, idempotent by composite key `(session_name, epoch, attempted_tier, attempted_gpu)` so multi-GPU cascade attempts sharing `session_name` are all preserved while `reconcileOne` lease recovery never duplicates an entry, `fsync` + `d.Verify()`, zero new `ColabOptions` fields, zero edits to `internal/pipeline/`) AND record in memory via `ColabCUController.Refusals()`.
   - Implement `colabCascadePlan(..., refused)` enforcing strict `D3a`, sequential walk (never skip an unaffordable intermediate tier), and structural `refused["L4"]` prerequisite for `tier_t4`. Preserve `SelectTier` public signature and exact boundary semantics.
   - Enforce closed `validGPUCascadeReason(gpu, reason)` identically in `colabLease.Validate()` and `ColabEgressRecord.Validate()`.
   - Add regression tests: unrelated endpoint 503 (no cascade), pre-stop active VM / delayed billing (conservative settlement, no cascade), durable `04_proof/colab_refusals.jsonl` persistence & idempotence & closed fields, synthetic matrix reserve inversion (no `T4` without `L4` refusal), D3a non-downgrade to `tier_t4`, fresh-budget-between-attempts, 4-step & 2-step cascades, all-4-503 exhaustion, and `GPUCascadeReason` rejections.
4. **Closed `kimina_v1` Prompt Family, Collision-Safe Diagnostics + Projection Validation, Unconditional `</think>` Extraction & Bounded Failure (`colab_sanitizer.go`, `colab_sanitizer_test.go`, `leaf_prover.go`, `leaf_prover_test.go`):**
   - Export `ColabPromptFamily(repo)`, `ValidateOutboundPayloadForFamily(...)`; keep `ValidateOutboundPayload(...)` backward-compatible for `goedel_v2`.
   - Implement frozen `kimina_v1` prompt and repair round indexing `(len - start) / 2` (`Round 0/1/2` for both families).
   - Add reverse binder tracking (`generated` + `ambiguous`) to `SanitizeMap`, separate `feedbackCandidate` vs `feedbackDiagnostic`, and implement matching `validGeneratedProjection(id, allow, m)` in BOTH `feedbackDiagnostic` and `validFeedback` so allowlist-colliding binders (`max`, `add`) map to `vN` (or `<id>` if shadowed) and valid generated projections (`v0.fst`) pass end-to-end outbound validation while unknown/forbidden suffixes (`v0.secretField`, `v0.v1`) fail closed.
   - Implement `candidateBodyForFamily`: keep Goedel unchanged; for `kimina_v1`, ALWAYS strip through the final `</think>` whenever present (even without a literal opening `<think>`), then reject any remaining `<think>`, extract final closed ````lean4`/`lean```` fence (reject reasoning-only fences, closing-only drafts, and unclosed trailing fences), allow only benign `import` preamble before `theorem`/`lemma ar_goal_0 ... := by`, reject extra declarations/forbidden commands/`sorry`, and alpha-unrename.
   - In `LeafProver.Prove()`, pre-validate initial prompts for BOTH families before `c.start()`; handle generation timeout / context-overflow cleanly (signed `complete` with `0` candidates, no capacity cascade, no round renumbering, clean settlement).
   - Add full unit tests covering binder-allowlist collisions, end-to-end generated projection validation (`max.fst -> v0.fst`, `max.secretField -> <id>`, `v0.secretField` rejected) across BOTH families, observed Kimina `probe.log` output shape, closing-only `</think>` draft rejection, reasoning-only fences, unclosed `<think>`/fences, oversized feedback, timeout/overflow bounded failure, cascaded `L4(503)->T4` end-to-end `Prove()`, and pre-start privacy refusal (`0` GPU starts).
5. **Worker Script, Exact Matrix Profiles, Context Guard & Phase-Specific Worker-Pin Migration (`scripts/ar-colab-worker.py`, `internal/proof/colab_prover.go`, `internal/proof/colab_worker_pin.go`, `internal/proof/schemas.go`, `engine/tests/test_colab_worker.py`):**
   - Update `precision()` for `T4` (`>= 14*1024 MiB`, `sm >= (7, 5)` -> `"float16"`); keep `H100`/`A100`/`L4` strict (`sm >= (8, 0)`).
   - In `initialize(config)`: arm `Lifetime` watchdog FIRST; validate `(gpu, repo, revision, prompt_family)` against closed `ALLOWED_PROFILES` derived verbatim from `internal/proof/colab_runtime_matrix.json` (including exact L4 Goedel-8B SHA `dfd02e6271a58375dfbf3ece0175277cf6b6a89a`) before install/load; pass `dtype="float16"` for `T4` else `"bfloat16"`, `quantization="fp8" if mode == "fp8_per_tensor" else None`.
   - In `generate(state, ...)`: enforce exact `{role, content}` keys, non-empty strings, exact alternating roles per `prompt_family`, and tokenizer context-length guard `len(prompt_ids) + sampling.max_tokens <= model_len`.
   - Pin new `ColabWorkerScriptSHA256` (initializing the existing overridable package variable `colabWorkerScriptSHA256` in `init()`, with `validWorkerScriptDigest` comparing against `colabWorkerScriptSHA256` so out-of-scope test overrides remain green) for all new provisioning and all `T4`/Kimina inference-bearing records (`intent`/`complete`/`interrupted`); allow `colabLegacyW2WorkerScriptSHA256` (`3bcd714c...`) ONLY for pre-upgrade Goedel `H100`/`A100`/`L4` inference-bearing validation; keep `worker_script_sha256` strictly ABSENT on `session_settled` and reject mixed digests within an `intent`/`complete` pair. Add positive settlement-only recovery and negative phase-specific digest tests (including legacy-pin-rejected-on-T4 and worker-digest-rejected-on-settlement).
   - Update `engine/tests/test_colab_worker.py` fixtures and positive/negative tests (preserving the watchdog-first test, deriving all 4 `ALLOWED_PROFILES` from `internal/proof/colab_runtime_matrix.json` and rejecting any revision substitution).
6. **Acceptance Evaluators & Tests (`scripts/ar-w2-eval.py`, `scripts/ar-v050-eval.py`, `engine/tests/test_w2_eval.py`, `engine/tests/test_v050_eval.py`):**
   - Preserve historical `ar.w2_acceptance_manifest.v1` (`0.5.0.dev2`, `L4` winning leaf, legacy `3bcd714c...` Goedel inference-pin compatibility) and `ar-v050-eval.py` Case 2(b) `32B` / boundary gates untouched.
   - Add explicit `--evidence-dir-t4` (with `--run-dir`, `--recovery-run-dir`, `--binary`, `--clearance-policy`, `--out`) and `--validate-manifest-t4` (`ar.w2_t4_fallback_manifest.v1`, `0.5.0`) to `scripts/ar-w2-eval.py`'s mutually-exclusive mode group validating:
     - live `T4` Gate D proof (with binary version `f'autoresearcher 0.5.0 ({revision})'`, production-compatible qualified declaration matching `leaf_decl.split('.')[-1] == TARGET`, exact `goal_sha256 == GOAL_SHA`, `WORKER_SHA` on inference records, absent `worker_script_sha256` on `session_settled`),
     - durable `<gate_d_run>/04_proof/colab_refusals.jsonl` (`ar.colab_refusal.v1`) bound to `run_id`/`problem_id`/`epoch`/`timestamp_utc`,
     - separate `sigterm_t4_recovery` with independent pre-signal `colab sessions` proof `before == [session_name]` (rejecting reservation-only `before == []`), post-recovery `after == []`, `orphan_sessions == 0`, valid `uninitialized`/`float16` settlement without `worker_script_sha256`, `recovery_interrupted`, Stage 4 PASS, cleared leases, and repeat `--recover` idempotence.
   - Update `scripts/ar-v050-eval.py` `colab_model` and GPU-keyed cascade checks in `egress()`/`recovery()` to support `T4` (`float16` and `uninitialized` recovery) cleanly.
   - Add complete positive and negative tests to `test_w2_eval.py` and `test_v050_eval.py`: qualified `Solution.Main.w2_ellipsoidal_support_upper` pass, unrelated declaration fail, settlement-only pre-inference recovery pass, reservation-only `before == []` fail, missing/stale/cross-run refusal log fail, worker digest on `session_settled` fail, mixed `intent`/`complete` digest fail.

### Completion Criteria
- `git diff --name-status 2fbc1466b621450c80fd3c584431c9835bb51cfe..HEAD` has every path (both sides of renames/adds/deletes) strictly within `AllowedPaths`, `git status --porcelain` is empty, and materialized `docs/plans/v050/{SPEC,TICKETS}_AR_V050_W2_T4_FALLBACK.md` match the Stage 3-approved bytes.
- Canonical offline rootless Docker L1 `make verify-ci` (`df3-l1-sandbox:local`, `--read-only --network=none`) exits `0` with `--require-complete` (`0` skipped) on the selected Python suite and all new offline T4 Go tests executed (`0` skipped); host execution of environment-dependent Lean tests (`AR_V6_TEST_LEAN_ROOT`) passes and is recorded.
- `verify_public_hygiene.py` (`--private-denylist`) reports `0` violations.
- Dual blind cross-family Stage 5 `5A+5B` reviews both return `APPROVE` with `0` open P0/P1 findings on the exact candidate SHA.
- Stage 6 live `D-118` Gate D + separate pre-signal-confirmed `SIGTERM --recover` on real Colab `T4` passes `python3 scripts/ar-w2-eval.py --evidence-dir-t4 ...` and `--validate-manifest-t4 <manifest.json>` with `0` orphan sessions (`colab sessions` empty, `Active assignments: 0`).
