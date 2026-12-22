# Specification: Autoresearcher `v0.5.0` — `W2-T4-FALLBACK` (3rd-Tier Colab `T4` Cascade with `AI-MO/Kimina-Prover-RL-1.7B`)

- **Version:** Revision 4 (Stage 3 Final Sign-Off — resolves all 7 R2 P0/P1 findings `W2-T4-R2-01`..`07`, including the R3 `W2-T4-R2-06` refusal-log idempotency key fix)
- **Release Target:** `0.5.0` (final prerequisite before annotated `v0.5.0` tag + GitHub Release)
- **Base Commit:** `2fbc1466b621450c80fd3c584431c9835bb51cfe` (clean `main` @ `0.5.0`)
- **Binding Owner Decisions (`2026-12-22`, via `bb-bridge:AskUserQuestion`):**
  1. **`tier_t4` Model & Precision:** `AI-MO/Kimina-Prover-RL-1.7B` (Apache-2.0, `Qwen3ForCausalLM`, 1 safetensors shard `4,063,515,640` bytes, pinned SHA `1dfd2228afcc35b16eb008a81dfc2b2707750f78`) in native `float16` (`quantization=None`, `load_format="safetensors"`, `trust_remote_code=False`, NO `bitsandbytes`, NO `G4`).
  2. **Strict `D3a` Budget Law Preserved:** Budget insufficiency NEVER downgrades `tier_32b` to `tier_8b` or `tier_t4`, and NEVER downgrades `tier_8b` to `tier_t4`. Auto-cascade into `tier_t4` (`T4`) occurs **ONLY** after confirmed assignment-endpoint HTTP `503` capacity refusal on `tier_8b` (`L4`) with pre-stop AND post-stop verification of `0` CU burned and `0` active assignments.
  3. **Release Gate:** Full 6-stage SDLC + offline canonical Docker L1 (`make verify-ci`) + live `D-118` Gate D + `SIGTERM --recover` on a real Colab `T4` (`0` orphan sessions) validated by the explicit `t4-fallback` evaluator mode (`scripts/ar-w2-eval.py --evidence-dir-t4` / `--validate-manifest-t4`) before requesting owner Red Stop confirmation for annotated `git tag v0.5.0` + GitHub Release.
- **Preflight Ground Truth (`2026-12-22T18:54Z–19:00Z`, live Colab `T4`, `0.10 CU`, `0` orphans):**
  - `gpu_name`: `"Tesla T4"`, `vram_total_mib`: `14912` (`14.56 GiB` — strictly `< 15 * 1024 MiB`, so the `T4` VRAM floor MUST be `14 * 1024 MiB = 14336 MiB`), `compute_cap`: `[7, 5]` (`sm_75`).
  - `python_version`: `"3.13.18"`, `torch_version`: `"2.14.0+cu130"`, `vllm_version`: `"0.35.0"`, `effective_quantization`: `"float16"`.
  - `measured_cu_per_hr_mcu`: `1320` (`1.32 CU/hr`), `conservative_cu_per_hr_mcu`: `1500` (`1.50 CU/hr`).
  - Timings: `provision_sec: 3.85`, `uv_install_vllm_sec: 43.16`, `vllm_load_and_download_sec: 205.28` (`248.44s < 600s` `exec_init`), `pass16_sec: 89.63` (`19407` generated tokens across `16` candidates at `max_tokens: 2048`, aggregate `216.53 tok/s`, `11/16` closed Lean blocks). Production `tier_t4` pins `max_tokens: 2048` and `pass_n_standard: 16`, `pass_n_moonshot: 16` (matching the measured shape; worst-case `16 * 2048 = 32,768` tokens, with deterministic bounded failure on timeout/overflow — see §2.3.6).
  - `session_cu_billed_mcu`: `100`, `orphan_sessions_after_stop`: `0`.

---

## 1. Objectives & Non-Goals

### 1.1 Objectives
1. Add a 3rd Colab capacity-fallback tier `tier_t4` (`T4`, `14+ GiB`, `sm_75`, native `float16`) backed by pinned `AI-MO/Kimina-Prover-RL-1.7B @ 1dfd2228afcc35b16eb008a81dfc2b2707750f78` so `LeafProver` continues operating when Colab's assignment endpoint (`/tun/m/assign`) refuses `H100`, `A100`, and `L4` with HTTP `503`.
2. Extend the capacity-only GPU cascade cleanly to `H100 -> A100 -> L4 -> T4` (or `L4 -> T4` when `tier_32b` is unverified or `STANDARD <= 1,375,000 mCU`), preserving strict `D3a` budget non-downgrade, structural `refused["L4"]` gating, and exact fixed-point milli-CU accounting.
3. Add a closed, fail-closed `kimina_v1` chat prompt family to `colab_sanitizer.go`, `leaf_prover.go`, `colab_prover.go`, and `scripts/ar-colab-worker.py` (100% alpha-renamed Lean 4 only, collision-safe diagnostic sanitization with matching outbound validation, strict `</think>`-aware extraction, pre-start privacy check across all reachable templates before allocating any paid GPU).
4. Enforce a closed `GPUCascadeReason` bijection and safe worker-pin migration contract across Go (`colabLease`, `ColabEgressRecord`, `colab_worker_pin.go`) and Python (`scripts/ar-w2-eval.py`, `scripts/ar-v050-eval.py`), plus a dedicated executable `t4-fallback` acceptance mode in `scripts/ar-w2-eval.py` that proves live `0.5.0` T4 Gate D + durable L4 refusal evidence + pre-signal allocated `SIGTERM --recover` without weakening historical Wave 2 (`0.5.0.dev2`) or `v0.5.0` Case 2(b) (`32B`) gates.

### 1.2 Non-Goals & Acceptance Scope Boundary
- Changing `VERSION` (`0.5.0` stays `0.5.0`).
- Adding `G4`, `bitsandbytes`, `int4`/AWQ/GPTQ, or relaxing `H100`/`A100`/`L4` precision checks.
- Changing `tier_32b.preflight_status` (`pending_live_preflight_503` remains untouched until `H100`/`A100` capacity returns).
- Rotating existing pinned Goedel model revisions (`851bf85d329b0f819e1a44db30e05d16e07d15c0` for 32B, `dfd02e6271a58375dfbf3ece0175277cf6b6a89a` for 8B).
- Weakening historical Wave 2 (`ar.w2_acceptance_manifest.v1`, `0.5.0.dev2`, `L4` winning leaf) or `ar-v050-eval.py` Case 2(b) (`32B` winning leaf & `1,375,010 -> tier_32b` boundary when live).
- **Explicit Distinction:** `scripts/ar-w2-eval.py --validate-manifest-t4` (`ar.w2_t4_fallback_manifest.v1`) is the authoritative acceptance evaluator for ticket `W2-T4-FALLBACK` and the owner-approved `v0.5.0` tag under `L4/32B` 503 unavailability; full `tier_32b` Case 2(b) release eligibility in `scripts/ar-v050-eval.py` remains intentionally blocked until `H100/A100` live preflight succeeds.

---

## 2. Detailed Subsystem Contracts

### 2.1 Embedded Runtime Matrix (`internal/proof/colab_runtime_matrix.json`, `docs/plans/v050/COLAB_RUNTIME_MATRIX.json`, `internal/proof/colab_matrix_embed.go`)
1. **Byte-Identical Sync:** `internal/proof/colab_runtime_matrix.json` and `docs/plans/v050/COLAB_RUNTIME_MATRIX.json` MUST remain byte-identical; `TestColabRuntimeMatrixMatchesDocs` MUST pin the exact SHA-256 of the updated matrix.
2. **Schema & Metadata:**
   - Keep `schema_version: "ar.colab_runtime_matrix.v2"`.
   - Update `measured_utc` to `"2026-12-22T19:00:00Z"`.
3. **`cu_policy` Additions:**
   - Preserve all existing fields and values unchanged (`downscale_threshold_mcu: 1375000`, `account_reserve_floor_mcu: 50000`, `standard_run_cap_mcu: 30000`, `moonshot_run_cap_mcu: 80000`, `allow_budget_downgrade_to_8b: false`, `allow_503_cascade_to_8b: true`, `poll_interval_sec: 180`, `remote_idle_self_destruct_sec: 900`, `remote_wall_self_destruct_sec: 5700`, `observed_billing_lag_sec: 115`).
   - Add `"allow_budget_downgrade_to_t4": false` and `"allow_503_cascade_to_t4": true` (`ColabCUPolicy.AllowBudgetDowngradeToT4`, `ColabCUPolicy.Allow503CascadeToT4`).
   - `ColabCUPolicy.valid()` MUST additionally enforce `!p.AllowBudgetDowngradeToT4 && p.Allow503CascadeToT4`.
4. **Model Entry (`models.kimina_rl_1_7b`):**
   - `hf_repo`: `"AI-MO/Kimina-Prover-RL-1.7B"`
   - `hf_revision_sha`: `"1dfd2228afcc35b16eb008a81dfc2b2707750f78"`
   - `architecture`: `"Qwen3ForCausalLM"`
   - `gated`: `false`
   - `safetensors_shards`: `1`
   - `total_weight_bytes`: `4063515640`
   - `default_max_model_len`: `16384`
   - `sampling_defaults`: `temperature: 0.6`, `top_p: 0.95`, `top_k: 20`, `max_tokens: 2048`, `pass_n_standard: 16`, `pass_n_moonshot: 16`, `max_repair_rounds: 3` (matches empirically measured `T4` batch shape).
5. **Tier Entries (`tiers.tier_8b` & `tiers.tier_t4`):**
   - `tier_8b.capacity_fallback_tier` changes from `""` to `"tier_t4"` (all other `tier_8b` fields unchanged).
   - `tier_t4`:
     - `model_key`: `"kimina_rl_1_7b"`
     - `gpu_cascade_order`: `["T4"]`
     - `capacity_fallback_tier`: `""`
     - `precision_rules`: `{"vram_ge_14gb_sm_ge_75": "float16"}`
     - `measured_cu_per_hr_mcu`: `1320`
     - `conservative_cu_per_hr_mcu`: `1500`
     - `reserve_margin_mcu`: `2000` (covers worst-case pre-bootstrap window `(120s + 600s) * 1500 / 3600 = 300 mCU << 2000 mCU`)
     - `next_poll_margin_mcu`: `150`
     - `teardown_margin_mcu`: `100` (so `next_poll + teardown = 250 mCU >= ceil((180+30+60+30)*1500/3600) = 125 mCU`)
     - `preflight_status`: `"verified_live"`
     - `live_measurements`: exact empirical preflight JSON recorded in header (`pass16_probe_max_tokens: 2048`; omit `vram_peak_mib` rather than fabricating a number).
6. **`ColabRuntimeMatrix.Validate()`:**
   - Require `len(m.Models) == 3 && len(m.Tiers) == 3`.
   - Keep strict `tier_32b` and `tier_8b` checks; add strict `validT4Tier()` check (`ModelKey == "kimina_rl_1_7b"`, `HFRepo == "AI-MO/Kimina-Prover-RL-1.7B"`, 40-hex `HFRevisionSHA`, `!Gated`, `GPUCascadeOrder == ["T4"]`, `len(PrecisionRules) == 1 && PrecisionRules["vram_ge_14gb_sm_ge_75"] == "float16"`, margins `> 0`, `ConservativeCUPerHrMCU >= MeasuredCUPerHrMCU`, `MaxRepairRounds == 3`).
   - Require monotonic reserve & rate ordering across tiers:
     - `tier_t4.ReserveMarginMCU <= tier_8b.ReserveMarginMCU <= tier_32b.ReserveMarginMCU`
     - `tier_t4.ConservativeCUPerHrMCU <= tier_8b.ConservativeCUPerHrMCU <= tier_32b.ConservativeCUPerHrMCU`
   - Require exact fallback chain & preflight status:
     - `tier_32b`: `CapacityFallbackTier == "tier_8b"`, `PreflightStatus ∈ {"pending_live_preflight_503", "verified_live"}`
     - `tier_8b`: `CapacityFallbackTier == "tier_t4"`, `PreflightStatus == "verified_live"`
     - `tier_t4`: `CapacityFallbackTier == ""`, `PreflightStatus == "verified_live"`
7. **`colabRate(repo, revision, gpu, dtype string) int64`:**
   - For the matching pinned `(tier, model)` where `m.HFRepo == repo && m.HFRevisionSHA == revision && slices.Contains(tier.GPUCascadeOrder, gpu)`:
     - Allow `dtype == "uninitialized"` (pre-inference crash settlement only).
     - Allow `gpu == "A100" && dtype == "bfloat16"`.
     - Allow `(gpu == "H100" || gpu == "L4") && dtype == "fp8_per_tensor"`.
     - Allow `gpu == "T4" && dtype == "float16"`.
     - Reject all other `(repo, revision, gpu, dtype)` combinations with `0`.

### 2.2 Strict Assignment-Only 503 Detection, Mandatory Durable Refusal Evidence, D3a Cascade State Machine & `GPUCascadeReason` Bijection (`internal/proof/colab_prover.go`, `internal/proof/colab_cu.go`, `internal/proof/schemas.go`)
1. **Strict Assignment-Endpoint HTTP 503 Classifier:**
   - Replace the overly broad `assignment503` matcher in `colab_prover.go` with `isAssignmentCapacity503(raw []byte) bool`:
     - Inspect `raw` (max 64 KiB).
     - MUST match a positive Colab assignment endpoint refusal: `/tun/m/assign` combined with HTTP `503` or `Service Unavailable` (preserving the exact observed wrapped format `ColabRequestError: Failed to issue request POST https://colab.research.google.com/tun/m/assign: Service Unavailable` across up to 400 chars / wrapped newlines).
     - MUST REJECT if `raw` mentions unrelated endpoints (`/oauth`, `/auth`, `/token`, `/userinfo`, `accounts.google.com`, `googleapis.com/drive`) OR contains conflicting allocation/connection indicators (`assigned`, `connected`, `endpoint:`, `runtime_id`, `kernel ready`).
     - Ambiguous or non-assignment `503` errors return `errColabCLI` (non-retryable, settled conservatively).
2. **Pre-Stop AND Post-Stop Zero-Assignment Confirmation + Mandatory Durable Refusal Persistence (`W2-T4-R2-06`):**
   - Add `(c *ColabCUController) sessions(ctx context.Context) ([]byte, error)` in `colab_prover.go` delegating to `c.command(ctx, "sessions")`.
   - In `colabSession.stopAndFreeze()`:
     - When `errors.Is(context.Cause(s.ctx), errCapacity503) && s.state.InflightSession.HighWaterSessionMCU == 0`:
       1. **BEFORE calling `s.c.stop(l.SessionName)`**, probe `uBefore, errU := s.c.usage(context.Background())` AND `sessRaw, errS := s.c.sessions(context.Background())` to verify `errU == nil && errS == nil && uBefore.ActiveAssignments == 0 && uBefore.BalanceMCU == l.Reservation.StartBalanceMCU && sessionAbsent(sessRaw, s.c.matrix.Transport, l.SessionName)`. Record `preStopRefused := <that boolean>`.
       2. Always run defensive `s.c.stop(l.SessionName)` and save lease state.
       3. **AFTER `stop()`**, re-probe `uAfter, errA := s.c.usage(context.Background())`.
       4. Mark `s.refused = true` and call `discardRefusal(...)` **ONLY IF** `preStopRefused && errA == nil && uAfter.ActiveAssignments == 0 && uAfter.BalanceMCU == l.Reservation.StartBalanceMCU`. Otherwise fall through to conservative `freezeSettlement(...)` (never cascades to `T4`).
   - **Mandatory Durable Sanitized Refusal Log (No `ColabOptions` or `internal/pipeline` changes):**
     - Define closed struct `ColabRefusalObservation` (`schema_version: "ar.colab_refusal.v1"`):
       - `SchemaVersion` (`"ar.colab_refusal.v1"`)
       - `RunID` (`c.opts.Problem.RunID`)
       - `ProblemID` (`c.opts.Problem.ProblemID`)
       - `Epoch` (`c.opts.Epoch`)
       - `Attempt` (`1..4`, 1-indexed cascade attempt)
       - `SessionName` (`l.SessionName`)
       - `AttemptedTier` (`l.Reservation.TierName`, e.g. `"tier_8b"`)
       - `AttemptedGPU` (`l.Reservation.GPU`, e.g. `"L4"`)
       - `NextCascadeReason` (closed reason emitted when cascading from this refusal: `"tier_8b_capacity_503"` for `L4`, `"tier_32b_capacity_503"` for `A100`, `"tier_32b_gpu_capacity_503"` for `H100`, `"tier_t4_capacity_503"` for `T4`)
       - `ZeroAssignmentsPreStop` (`bool`, must be `true`)
       - `ZeroAssignmentsPostStop` (`bool`, must be `true`)
       - `BalanceUnchanged` (`bool`, must be `true`)
       - `TimestampUTC` (RFC3339 UTC)
       - **Zero** prompts, **zero** credentials, **zero** raw CLI output.
     - Inside `(c *ColabCUController) discardRefusal(...)` (using the already-pinned stage directory `d *PinnedDir` rooted at `<RunRoot>/04_proof`, matching `proofDir = "04_proof"` and derived from existing `ColabOptions.RunRoot`), **ALWAYS** append the canonical JSON line to `colab_refusals.jsonl` (regular file `0600`, `O_CREATE|O_WRONLY|O_APPEND`, idempotent by the composite key `(session_name, epoch, attempted_tier, attempted_gpu)` — which is distinct across every GPU attempt `H100`/`A100`/`L4`/`T4` within a single call's shared `session_name` and recovery-stable when `reconcileOne` replays a `capacity_refused` lease — `fsync` + `d.Verify()`) BEFORE removing the lease, and record the observation in memory on `ColabCUController` (readable via `ColabCUController.Refusals() []ColabRefusalObservation`).
     - A write/sync failure to `colab_refusals.jsonl` fails closed (returns error, does not silently drop evidence).
3. **Ordered Cascade Planner & Structural `refused["L4"]` Gate:**
   - Pure function `colabCascadePlan(m ColabRuntimeMatrix, mode string, live, effective, high int64, refused map[string]bool) ([]colabCascadeTarget, error)` where `colabCascadeTarget` is `{TierName, GPU, GPUCascadeReason string}`:
     1. Reject invalid matrix, unknown mode (`runCap == 0`), `high < 0`, `live < effective`, or `live > maxColabMCU` with `errColabState`.
     2. Select primary tier from `(mode, live)` alone:
        - `primary := "tier_32b"`
        - `if mode == admission.Standard && live <= m.CUPolicy.DownscaleThresholdMCU { primary = "tier_8b" }`
     3. **Strict `D3a` Budget Law:** Check `affordable(primary)` (`effective > AccountReserveFloorMCU + primary.ReserveMarginMCU && high <= cap - primary.ReserveMarginMCU`). If false, return `ErrColabBudget` immediately — NEVER fall back on budget failure.
     4. Walk the capacity chain strictly sequentially — **NEVER skip an unaffordable intermediate tier to reach a cheaper tier**:
        - **`primary == "tier_32b"` and `tier_32b.PreflightStatus == "verified_live"`:**
          - Append `("tier_32b", "H100", "")` and `("tier_32b", "A100", "")`.
          - Only if `tier_8b.PreflightStatus == "verified_live" && affordable("tier_8b")`:
            - Append `("tier_8b", "L4", "tier_32b_capacity_503")`.
            - Only if `refused["L4"] && tier_t4.PreflightStatus == "verified_live" && affordable("tier_t4")`:
              - Append `("tier_t4", "T4", "tier_8b_capacity_503")`.
        - **`primary == "tier_32b"` and `tier_32b.PreflightStatus == "pending_live_preflight_503"`:**
          - Require `tier_8b.PreflightStatus == "verified_live" && affordable("tier_8b")` (else `ErrColabBudget`).
          - Append `("tier_8b", "L4", "tier_32b_unverified_preflight")`.
          - Only if `refused["L4"] && tier_t4.PreflightStatus == "verified_live" && affordable("tier_t4")`:
            - Append `("tier_t4", "T4", "tier_8b_capacity_503")`.
        - **`primary == "tier_8b"`:**
          - Require `tier_8b.PreflightStatus == "verified_live" && affordable("tier_8b")` (else `ErrColabBudget`).
          - Append `("tier_8b", "L4", "")`.
          - Only if `refused["L4"] && tier_t4.PreflightStatus == "verified_live" && affordable("tier_t4")`:
            - Append `("tier_t4", "T4", "tier_8b_capacity_503")`.
     5. Thus `tier_t4` is **structurally unreachable** unless `refused["L4"] == true` (populated ONLY after clean pre-stop & post-stop confirmed `L4` refusal) AND `tier_8b` is affordable.
4. **Public `SelectTier(mode, liveBalanceMCU, effectiveBalanceMCU, highWaterTotalMCU)`:**
   - Calls `colabCascadePlan(pinnedMatrix, mode, live, effective, high, nil)` and returns `ColabTierSelection{plan[0].TierName, plan[0].GPUCascadeReason}` (preserving 100% of existing boundary behavior).
5. **`ColabCUController.start()` Retry Loop:**
   - Tracks `refused := map[string]bool{}` across at most `4` attempts (`attempt = 1..4`, `H100 -> A100 -> L4 -> T4`).
   - On every attempt: acquires host lock, reconciles leases, verifies ledger/egress/usage (`ActiveAssignments == 0`), recomputes `colabCascadePlan(..., refused)` against fresh `(u.BalanceMCU, u.BalanceMCU-lag, state.HighWaterTotalMCU)`, selects the first target whose `GPU` is not in `refused` (returning `errCapacity503` if none remains), reserves lease + CU state, starts watcher, and provisions.
   - Records `refused[target.GPU] = true` and retries **ONLY** when `s.refused && s.closeErr == nil`. Any non-503 error, ambiguous 503, active assignment, balance drift, or post-allocation failure stops immediately without cascading.
6. **Closed `GPUCascadeReason` Bijection (`validGPUCascadeReason(gpu, reason string) bool`):**
   - Enforced identically in `colabLease.Validate()` (`colab_cu.go`) and `ColabEgressRecord.Validate()` (`schemas.go`):
     - `gpu ∈ {"H100", "A100"}` -> `reason == ""`
     - `gpu == "L4"` -> `reason ∈ {"", "tier_32b_unverified_preflight", "tier_32b_capacity_503"}`
     - `gpu == "T4"` -> `reason == "tier_8b_capacity_503"` (REQUIRED non-empty)
     - Otherwise -> `false`.

### 2.3 Prompt Families, Collision-Safe Feedback, `</think>` Extraction & Privacy Gate (`internal/proof/colab_sanitizer.go`, `internal/proof/leaf_prover.go`)
1. **Closed Prompt Family Resolver (`ColabPromptFamily(repo string) (string, error)`):**
   - `"Goedel-LM/Goedel-Prover-V2-32B"`, `"Goedel-LM/Goedel-Prover-V2-8B"` -> `"goedel_v2"`
   - `"AI-MO/Kimina-Prover-RL-1.7B"` -> `"kimina_v1"`
   - Any other repo -> `"", ErrColabPrivacy`.
2. **Frozen `kimina_v1` Chat Template (100% Alpha-Renamed Lean 4, Zero Informal Text):**
   - `kiminaSystem = "You are an expert in mathematics and proving theorems in Lean 4."`
   - `kiminaPrefix = "Think about and solve the following problem step by step in Lean 4.\n# Formal statement:\n```lean4\n"`
   - `kiminaSuffix = "\n```\n"`
   - Round 0 (`initialPromptForFamily("kimina_v1", goal)`):
     - `messages[0] = {Role: "system", Content: kiminaSystem}`
     - `messages[1] = {Role: "user", Content: kiminaPrefix + strings.TrimSuffix(goal, " sorry") + " sorry" + kiminaSuffix}`
   - Repair rounds (`(p *ColabPrompt) repair(proof, diagnostic)`):
     - Compute `start := 0; if len(p.Messages) > 0 && p.Messages[0].Role == "system" { start = 1 }`
     - Compute `round := (len(p.Messages) - start) / 2` (yields `0, 1, 2` for both `goedel_v2` and `kimina_v1`).
     - Append `{Role: "assistant", Content: proof}` and `{Role: "user", Content: fmt.Sprintf(repairPrefix, round) + diagnostic + repairSuffix}`.
3. **Collision-Safe Diagnostic vs Sanitized-Candidate Feedback & Matching Projection Validation (`W2-T4-R2-04`):**
   - Extend `SanitizeMap` with reverse tracking populated during `SanitizeLean`:
     - `generated map[string]string` (unique original host binder/declaration name -> generated `vN`/`hN`/`ar_goal_0`)
     - `ambiguous map[string]bool` (any original host name mapped to more than one generated name due to shadowing/reuse).
   - Define shared projection helper `validGeneratedProjection(id string, a *MathlibAllowlist, m SanitizeMap) bool`:
     - Split `id` at the first `.` (`base, rest, hasDot := strings.Cut(id, ".")`).
     - Return `true` **ONLY IF** `hasDot && m.original[base] != ""` AND every dot-separated segment `seg` in `strings.Split(rest, ".")` is non-empty, `!generatedName.MatchString(seg)`, and `a.permitted(seg)`.
   - Separate the two feedback producers explicitly:
     - `feedbackCandidate(sanitizedProof string, a *MathlibAllowlist, m SanitizeMap) string`: operates on the already-sanitized candidate proof (`clean` returned by extraction); retains `id` iff `m.original[id] != "" || a.permitted(id) || validGeneratedProjection(id, a, m)`, redacts everything else to `<id>`.
     - `feedbackDiagnostic(hostDiagnostic string, a *MathlibAllowlist, m SanitizeMap) string`: operates on original-host Lean compiler diagnostics. For every `leanWord` token (splitting at first `.` into `base, rest, hasDot`):
       1. **Original host identity takes precedence over allowlist membership:** if `m.ambiguous[base]` is true -> emit `<id>`.
       2. Else if `gen, ok := m.generated[base]` exists:
          - If `!hasDot` -> emit `gen`.
          - If `hasDot` -> emit `gen + "." + rest` **ONLY IF** every dot-separated segment `seg` in `strings.Split(rest, ".")` is non-empty, `!generatedName.MatchString(seg)`, `a.permitted(seg)`, `m.generated[seg] == ""`, and `!m.ambiguous[seg]`; otherwise emit `<id>`.
       3. Else if `m.original[word] != "" || a.permitted(word) || validGeneratedProjection(word, a, m)` -> emit `word`.
       4. Else -> emit `<id>`.
     - Preserve the `8192`-byte fail-closed truncation to `<id>` (and path/secret leak checks -> `<id>`).
   - **Matching Validator (`validFeedback`):**
     - `validFeedback(text string, a *MathlibAllowlist, m SanitizeMap) bool` MUST accept each `leanWord` token `id` iff `a.permitted(id) || m.original[id] != "" || validGeneratedProjection(id, a, m)` — guaranteeing 1:1 agreement with `feedbackDiagnostic` and `feedbackCandidate` so valid generated projections such as `v0.fst` pass outbound validation while unmapped/forbidden suffixes (`v0.secretField`, `v0.v1`, `unknown.fst`) fail closed.
   - Both `goedel_v2` and `kimina_v1` repair rounds use `feedbackCandidate(clean, allow, names)` for assistant echoes and `feedbackDiagnostic(diag, allow, names)` for host compiler diagnostics.
4. **Closed Validator (`ValidateOutboundPayloadForFamily`):**
   - Export `ValidateOutboundPayloadForFamily(family string, req ColabPrompt, serializedJSON []byte, runID, problemID string, allow *MathlibAllowlist, privateHashes PrivateHashes) error`.
   - Keep `ValidateOutboundPayload(...)` delegating to `ValidateOutboundPayloadForFamily("goedel_v2", ...)` for 100% API compatibility.
   - Enforce exact canonical JSON match, size limit, nonempty `runID`/`problemID`, exact role/length/header/prefix/suffix/round-index checks per family (`goedel_v2`: `1/3/5/7`; `kimina_v1`: `2/4/6/8` with exact `kiminaSystem`), idempotent `SanitizeLean` on goal, `validFeedback` on all repair turns, and zero `runID`/`problemID`/`pathLeak`/`leaksSecret`/`privateHashes` anywhere in raw JSON or decoded contents.
5. **Family-Aware Extraction & Unconditional `</think>` Exclusion (`W2-T4-R2-05`):**
   - Keep existing `candidateBody(text, m)` unchanged for `goedel_v2` backward compatibility.
   - Add `candidateBodyForFamily(family, text string, m SanitizeMap) (string, string, error)`:
     - If `family == "goedel_v2"`: delegate to `candidateBody(text, m)`.
     - If `family == "kimina_v1"`:
       1. Enforce `len(text) <= 128<<10 && utf8.ValidString(text)`.
       2. **Unconditional reasoning exclusion:**
          - If `idx := strings.LastIndex(text, "</think>"); idx >= 0`, ALWAYS slice `text = text[idx+len("</think>"):]` — regardless of whether a literal `<think>` appeared before it!
          - After slicing (or if no `</think>` existed), if `strings.Contains(text, "<think>")` -> return `ErrInvalid` (rejects unclosed `<think>` AND any stray `<think>` after the final `</think>`).
       3. **Strict final-answer fence extraction:**
          - Find all closed ```` ```lean4\n...\n``` ```` or ```` ```lean\n...\n``` ```` blocks in the post-reasoning `text`.
          - If no closed block exists -> return `ErrInvalid` (in particular, a closing-only draft followed by `</think>` and prose, or an unclosed ```` ```lean4 ```` fence, fails closed).
          - Take the last closed block `block`. Also reject if an unclosed opening ```` ``` ```` follows the last closed block (truncated trailing answer).
       4. **Permitted preamble & single-declaration check:**
          - Mask Lean comments via `maskLeanComments(block)`.
          - Scan tokens before the first `theorem`/`lemma` token: ONLY benign `import <module>` lines (e.g. `import Mathlib`, `import Mathlib.Tactic`) are permitted before `theorem`/`lemma ar_goal_0`. Any other top-level command (`axiom`, `def`, `opaque`, `macro`, `elab`, `set_option`, `open`, `#check`, `@[`, extra declarations, etc.) BEFORE `theorem`/`lemma ar_goal_0` returns `ErrInvalid`.
          - Require `theorem` or `lemma` followed immediately by `ar_goal_0`, its sanitized binder/type signature, and `:= by`; extract strictly the tactic body after `:= by`, normalize block indentation, enforce `validLeafTactic` (which rejects `sorry`, commands, extra declarations), alpha-unrename generated tokens back to host names (rejecting `ar_goal_0` self-reference), and re-verify `validLeafTactic(body)`.
6. **Pre-Start Privacy Gate & Bounded Failure Handling (`LeafProver.Prove()`):**
   - **Before `c.start(ctx, o.CallID)`:** sanitize `o.Obligation.HeaderSource` via `SanitizeLean` AND validate initial prompts for **both** `"goedel_v2"` and `"kimina_v1"`. A privacy rejection NEVER opens a paid GPU session.
   - **After `c.start(ctx, o.CallID)` returns `s`:** resolve `family, err := ColabPromptFamily(s.model.HFRepo)`, construct & validate round 0 and repair rounds `1..maxRepairs` under `family`.
   - **Bounded failure on generation timeout or worker context overflow:** if a generation call returns a worker context-overflow error or `exec_generate` timeout after `intent` was logged, emit a signed `complete` egress record (`candidates_returned: 0`, `candidates_verified: 0`), terminate the obligation cleanly without retrying capacity cascade and without renumbering rounds, and let `Close()` settle CU cleanly.

### 2.4 Persistent Colab Worker, Context Guard & Safe Pin Migration (`scripts/ar-colab-worker.py`, `internal/proof/colab_prover.go`, `internal/proof/colab_worker_pin.go`, `internal/proof/schemas.go`)
1. **`colab_prover.go` (`initKernel`):**
   - Resolve `family, err := ColabPromptFamily(s.model.HFRepo)` and include `"prompt_family": family` in `AR_CONFIG`.
   - Accept `"float16"` alongside `"fp8_per_tensor"` and `"bfloat16"` in `AR_READY:` parsing, gated by `colabRate(s.model.HFRepo, s.model.HFRevisionSHA, s.identity.GPU, mode) != 0`.
2. **`scripts/ar-colab-worker.py` (`W2-T4-R2-01`):**
   - Define pinned model-GPU-family allowlist table `ALLOWED_PROFILES` matching `internal/proof/colab_runtime_matrix.json` verbatim:
     - `("H100", "Goedel-LM/Goedel-Prover-V2-32B", "851bf85d329b0f819e1a44db30e05d16e07d15c0", "goedel_v2")`
     - `("A100", "Goedel-LM/Goedel-Prover-V2-32B", "851bf85d329b0f819e1a44db30e05d16e07d15c0", "goedel_v2")`
     - `("L4", "Goedel-LM/Goedel-Prover-V2-8B", "dfd02e6271a58375dfbf3ece0175277cf6b6a89a", "goedel_v2")`
     - `("T4", "AI-MO/Kimina-Prover-RL-1.7B", "1dfd2228afcc35b16eb008a81dfc2b2707750f78", "kimina_v1")`
   - `precision(gpu, name, vram_mib, sm)`:
     - `minimum = {"H100": 75, "A100": 75, "L4": 20, "T4": 14}[gpu]`
     - Reject if `gpu not in name.replace("-", " ").split()` or `vram_mib < minimum * 1024`.
     - If `gpu == "T4"`: require `sm >= (7, 5)`, return `"float16"`.
     - Else (`H100`, `A100`, `L4`): require `sm >= (8, 0)`, `mode = "fp8_per_tensor" if sm >= (8, 9) else "bfloat16"`, require `(gpu == "A100") == (mode == "bfloat16")`, return `mode`.
   - `initialize(config)`:
     - Arm `Lifetime(config["idle"], config["wall"]).install()` FIRST (preserves watchdog-first invariant even on failed install/bad config).
     - Validate `(config["gpu"], config["repo"], config["revision"], config["prompt_family"]) in ALLOWED_PROFILES` BEFORE installing/loading the model (fail closed on e.g. `T4 + goedel_v2` or any revision mismatch).
     - Compute `dtype = "float16" if mode == "float16" else "bfloat16"` and `quantization = "fp8" if mode == "fp8_per_tensor" else None`.
     - Construct `LLM(..., trust_remote_code=False, load_format="safetensors", dtype=dtype, quantization=quantization, enforce_eager=True, max_model_len=config["model_len"], gpu_memory_utilization=0.90)`.
     - Print `"AR_READY:" + mode`, return `(lifetime, model, sampling, config["prompt_family"], config["model_len"])`.
   - `generate(state, ...)`:
     - Unpack `lifetime, model, sampling, prompt_family, model_len = state`.
     - Reject if `set(request) != {"messages"}` or `not isinstance(request["messages"], list)` or empty.
     - For EVERY message in `msgs`: require `isinstance(msg, dict) and set(msg) == {"role", "content"} and isinstance(msg["role"], str) and isinstance(msg["content"], str) and bool(msg["content"].strip())`.
     - Enforce exact alternating role sequences:
       - `"goedel_v2"`: `len(msgs) in (1, 3, 5, 7)` and roles equal `["user"] + ["assistant", "user"] * ((len(msgs) - 1) // 2)`.
       - `"kimina_v1"`: `len(msgs) in (2, 4, 6, 8)` and roles equal `["system", "user"] + ["assistant", "user"] * ((len(msgs) - 2) // 2)`.
     - **Context-length guard:** build `prompt = tokenizer.apply_chat_template(...)`, check `len(tokenizer.encode(prompt)) + sampling.max_tokens <= model_len` (when `encode` is available on the tokenizer); if exceeded, `raise ValueError("prompt exceeds max_model_len")` cleanly before calling `model.generate(...)`.
3. **Safe Worker-Pin Migration & Phase-Specific Wire Contract (`W2-T4-R2-02`):**
   - `internal/proof/colab_worker_pin.go`:
     - `ColabWorkerScriptSHA256`: exact SHA-256 of the new `scripts/ar-colab-worker.py` (used strictly for ALL new provisioning in `colab_prover.go` & `colab_worker_pin.go`, and required for ALL `T4`/`Kimina` inference-bearing records).
     - `colabLegacyW2WorkerScriptSHA256 = "3bcd714cc46e9d811e06124f6d6cb2f5cb32a862ab85e349157f1662bbae0881"` (pinned pre-T4 Wave 2 worker digest).
     - `validWorkerScriptDigest(digest, repo, gpu string) bool`:
       - Always accepts `digest == colabWorkerScriptSHA256` (comparing against the existing overridable package variable `colabWorkerScriptSHA256`, which `init()` initializes from `ColabWorkerScriptSHA256`, so existing out-of-`AllowedPaths` tests such as `commit_test.go` and `logs_test.go` that override `colabWorkerScriptSHA256` remain green).
       - Accepts `digest == colabLegacyW2WorkerScriptSHA256` **ONLY** for pre-upgrade Goedel models (`repo ∈ {"Goedel-LM/Goedel-Prover-V2-32B", "Goedel-LM/Goedel-Prover-V2-8B"}` AND `gpu ∈ {"H100", "A100", "L4"}`).
       - Strictly rejects `colabLegacyW2WorkerScriptSHA256` for `T4` or `AI-MO/Kimina-Prover-RL-1.7B`, and strictly rejects any other digest.
   - **Phase-Specific Wire Rules (`internal/proof/schemas.go` & `scripts/ar-w2-eval.py`):**
     - **Inference-bearing records (`phase ∈ {"intent", "complete", "interrupted"}`):** `worker_script_sha256` is **REQUIRED** and validated via `validWorkerScriptDigest(r.WorkerScriptSHA256, r.ModelRepo, r.GPU)`. An `intent` and its matching `complete` MUST carry identical `worker_script_sha256` (no mixed digests within a call pair).
     - **Settlement records (`phase == "session_settled"`):** `worker_script_sha256` MUST remain **ABSENT / empty** (preserving existing `internal/proof/schemas.go:838-850` and `scripts/ar-w2-eval.py:241-249` closed settlement wire schema). Settlement authenticity is bound via `(model_repo, model_revision_sha, gpu, effective_dtype)`, `gpu_cascade_reason`, `conservative_rate_mcu_per_hr`, `session_name`, `epoch`, `egress_event_sha256`, and the signed `run_ledger` commitment (`colab_session_settled`).
     - Result: an interrupted pre-upgrade L4 lease with `3bcd714c...` inference records recovers cleanly through `postSettlement()` after upgrade, genuine pre-inference `T4` settlements with `effective_dtype == "uninitialized"` and absent `worker_script_sha256` validate cleanly, and all new `T4` inference records strictly require `ColabWorkerScriptSHA256`.

### 2.5 Acceptance & Replay Evaluators (`scripts/ar-w2-eval.py`, `scripts/ar-v050-eval.py`) (`W2-T4-R2-02`, `03`, `06`, `07`)
1. **`scripts/ar-w2-eval.py`:**
   - Pin BOTH `LEGACY_W2_WORKER_SHA = '3bcd714cc46e9d811e06124f6d6cb2f5cb32a862ab85e349157f1662bbae0881'` and `WORKER_SHA = '<new sha256>'` (checked against `scripts/ar-colab-worker.py`).
   - Add `T4 = ('AI-MO/Kimina-Prover-RL-1.7B', '1dfd2228afcc35b16eb008a81dfc2b2707750f78', 'T4', 'float16')`.
   - `model_tuple(r, field='model_repo', allow_uninitialized=False)`:
     - Accept `L4`, `T4`, or 32B (`H100`+`fp8_per_tensor`, `A100`+`bfloat16`).
     - When `allow_uninitialized=True` (strictly for interrupted pre-inference `session_settled` validation, NEVER for `intent`/`complete` or completed proofs), also accept `(pinned_repo, pinned_rev, pinned_gpu, 'uninitialized')`.
   - `settlement(r)`: enforce closed settlement schema (MUST NOT contain `worker_script_sha256`) and exact tier rate `{'T4': 1500, 'L4': 3000, 'A100': 15000, 'H100': 15000}[r['gpu']]`.
   - **Historical Mode Preserved (`collect` / `evaluate`, `ar.w2_acceptance_manifest.v1`, `VERSION = '0.5.0.dev2'`):**
     - Keeps `VERSION = '0.5.0.dev2'`, `L4 in models`, and historical `gate_d_live_l4_leaf` schema 100% backward-compatible.
     - For historical `0.5.0.dev2` manifests, `replay_egress` accepts `r['worker_script_sha256'] in (LEGACY_W2_WORKER_SHA, WORKER_SHA)` on inference-bearing (`intent`/`complete`/`interrupted`) `L4`/`A100`/`H100` Goedel records ONLY (requiring matching `intent`/`complete` digest, forbidding `worker_script_sha256` on `session_settled`, never accepting legacy on `T4`), and still verifies `digest(read(ROOT / 'scripts/ar-colab-worker.py')) == WORKER_SHA`.
   - **New Explicit T4 Ticket Acceptance Mode (`--evidence-dir-t4` / `--validate-manifest-t4`, `ar.w2_t4_fallback_manifest.v1`, `T4_VERSION = '0.5.0'`):**
     - Fits into `scripts/ar-w2-eval.py`'s existing mutually-exclusive `argparse` mode group alongside `--evidence-dir` / `--validate-manifest`, adding `--recovery-run-dir <path>` alongside existing `--run-dir`, `--binary`, `--clearance-policy`, and `--out` (default `--out`: `STATE/'v050-t4-fallback/T4_ACCEPTANCE_MANIFEST.json'`).
     - Validates:
       1. Pinned candidate commit SHA, binary version string `f'autoresearcher 0.5.0 ({revision})'` & binary SHA-256, current `WORKER_SHA == digest(scripts/ar-colab-worker.py)`, frozen `w2_ellipsoidal_support_upper` fixture SHA-256 and `GOAL_SHA`.
       2. **`gate_d_live_t4_leaf`**: signed `ar.proof_provenance.v2` (`engine_version == '0.5.0'`, `authoritative == True`, `stage_4_mode == 'blueprint_portfolio'`, `status == 'proved'`), signed `run_ledger`, signed `colab_egress` (strictly requiring `worker_script_sha256 == WORKER_SHA` on all inference-bearing `intent`/`complete`/`interrupted` records, rejecting `LEGACY_W2_WORKER_SHA`, and requiring `worker_script_sha256` absent on `session_settled`), verified `T4` Kimina leaf binding (`T4 in models`, `gpu_cascade_reason == 'tier_8b_capacity_503'`, rate `1500`, production-compatible qualified declaration matching `leaf_decl.split('.')[-1] == TARGET` [`W2-T4-R2-03`], exact `goal_sha256 == GOAL_SHA`, verified `audit_receipt` & receipt/egress binding), `pipeline-check --through-stage 5` PASS, and `sessions.normal_exit` (`orphan_sessions == 0`, `before == []`, `after == []`).
       3. **`l4_refusal_observation` (`W2-T4-R2-06`)**: collected directly from `<gate_d_run_dir>/04_proof/colab_refusals.jsonl` (`ar.colab_refusal.v1`). Strictly validates: non-empty file, at least one closed-schema `ar.colab_refusal.v1` record matching `run_id == gate_d.run_id`, `problem_id == gate_d.problem_id`, `epoch == first_t4_egress.epoch`, `attempted_tier == 'tier_8b'`, `attempted_gpu == 'L4'`, `next_cascade_reason == 'tier_8b_capacity_503'`, `zero_assignments_pre_stop is True`, `zero_assignments_post_stop is True`, `balance_unchanged is True`, `timestamp_utc <= first_t4_egress.timestamp_utc`, valid `session_name` format for `run_id`, and zero unexpected keys / raw prompts / credentials. Missing, cross-run, or stale refusal logs fail acceptance.
       4. **`sigterm_t4_recovery` (`W2-T4-R2-02`, `W2-T4-R2-07`)**: separate interrupted T4 `run_id` with:
          - **Independent pre-signal T4 allocation proof (`W2-T4-R2-07`):** mirrors `ar-v050-eval.py:841` — requires `command == 'colab sessions'`, `before == [session_name]` (confirming Colab actually allocated the exact `T4` VM before `SIGTERM` was delivered — reservation-only `before == []` MUST fail!), `after == []`, `orphan_sessions == 0`, `signal == 'SIGTERM'`, `signal_utc` inside `[session_started_utc, session_stopped_utc]`.
          - Signed `colab_egress` containing a valid `T4` `session_settled` (`worker_script_sha256` ABSENT, `gpu == 'T4'`, `gpu_cascade_reason == 'tier_8b_capacity_503'`, `conservative_rate_mcu_per_hr == 1500`, `session_cu_milli >= 1`, `effective_dtype in ('uninitialized', 'float16')`; when `'uninitialized'`, requires `0` `intent`/`complete` records and `0` calls/leaves; when `'float16'`, requires valid `intent`/`complete` records each carrying `worker_script_sha256 == WORKER_SHA`).
          - Signed `run_ledger` with `colab_session_settled` commitment for `session_name` and `recovery_interrupted` terminal, interrupted `proof_provenance` (`status == 'interrupted'`), `pipeline-check --through-stage 4` PASS.
          - Cleared lease & inflight CU state (`lease_count == 0`, `inflight_session is None`), `recover_exit_code == 0`, AND `repeat_recover_exit_code == 0` with identical CU ledger / `0` additional charge or launch (idempotence).
2. **`scripts/ar-v050-eval.py`:**
   - Update `colab_model(record, field='model_repo', unstarted=False)` to support `T4` (`float16`, or `uninitialized` when `unstarted=True`).
   - Update cascade checks in BOTH `egress()` and `recovery()` to key by `record['gpu']` and enforce the closed `gpu_cascade_reason` bijection (`T4` MUST have `'tier_8b_capacity_503'`; `L4` optional in `('tier_32b_capacity_503', 'tier_32b_unverified_preflight')`; `H100`/`A100` MUST omit it).
   - Preserve Case 2(b) `GOEDEL` 32B winning-leaf check and `1,375,010 -> tier_32b` live boundary check completely untouched.

---

## 3. Failure Cases & Edge Conditions

1. **T4 VRAM Floor (`14912 MiB` empirical):** `T4` floor MUST be `14 * 1024 MiB`; `14335 MiB` MUST fail closed.
2. **Budget Exhaustion Never Cascades to `T4`:** `STANDARD` with `effective == 54000` or `high == 26001` (or `tier_32b` budget fail) returns `ErrColabBudget` immediately. Even under a synthetic matrix with higher `tier_8b` reserve than `tier_t4`, `tier_t4` is unreachable unless `tier_8b` is affordable AND `refused["L4"] == true`.
3. **Unrelated HTTP 503 or Briefly Allocated VM Never Cascades to `T4`:**
   - HTTP 503 from `/oauth2/token` or `accounts.google.com`, or a 503 string alongside `Assigned`/`Connected`, returns `errColabCLI` (no cascade).
   - If pre-stop `usage` shows `ActiveAssignments > 0` or `sessions` shows the session present before `stop()`, `stopAndFreeze()` settles conservatively (`freezeSettlement`) and does NOT mark `s.refused = true` or cascade to `T4`.
4. **All 4 GPUs Return Assignment 503:** `H100 -> A100 -> L4 -> T4` exhausts in 4 attempts, returns `errCapacity503`, `0` leases, `0` CU billed, `0` egress records (and 4 durable refusal observations in `04_proof/colab_refusals.jsonl`).
5. **Worker-Pin Upgrade Safety & Phase-Specific Digest Enforcement (`W2-T4-R2-02`):**
   - Pre-upgrade `L4` lease with `3bcd714c...` inference records recovers cleanly through `postSettlement()` after upgrade.
   - `3bcd714c...` on `T4`/Kimina inference records, mismatched `intent`/`complete` digests, or any `worker_script_sha256` on `session_settled` MUST be rejected.
6. **Allowlist-Colliding Binder & Generated Projection Round-Trip (`W2-T4-R2-04`):**
   - Host theorem binding `(max : Nat)` or `(p : Nat × Nat)` maps `max -> v0`, `p.fst -> v0.fst` in `feedbackDiagnostic`, AND `ValidateOutboundPayloadForFamily` accepts `v0.fst` across both `goedel_v2` and `kimina_v1`, while rejecting `v0.secretField`, `v0.v1`, and shadowed ambiguous binders (`<id>`).
7. **Kimina Reasoning & Malformed Output Rejection (`W2-T4-R2-05`):**
   - Complete ```` ```lean4 ```` block inside `<think>...</think>` followed by prose or unclosed fence -> `ErrInvalid`.
   - Closing-only draft (`"```lean4\n...\n```\n</think>\nstill thinking..."` with NO opening `<think>`) -> `ErrInvalid`.
   - Unclosed `<think>` -> `ErrInvalid`.
   - `import Mathlib\ntheorem ar_goal_0 ... := by\n  exact ...` after `</think>` -> extracts clean tactic body & alpha-unrenames; extra declaration or `axiom`/`#check`/`sorry` -> `ErrInvalid`.
8. **Malformed Worker Messages / Profile Substitution / Context Overflow (`W2-T4-R2-01`):**
   - Any revision substitution (including old/typo L4 SHA), `T4 + goedel_v2`, `[system, user, user, system]`, extra keys, or empty content -> rejected before inference.
   - Prompt tokens + `max_tokens > model_len` -> worker raises cleanly; host logs signed `complete` (`0` candidates), settles cleanly, does not cascade or renumber rounds.
9. **Pre-Inference T4 Crash Settlement & Pre-Signal Allocation Proof (`W2-T4-R2-02`, `W2-T4-R2-07`):**
   - `session_settled` with absent `worker_script_sha256`, `effective_dtype: "uninitialized"`, `gpu: "T4"`, `gpu_cascade_reason: "tier_8b_capacity_503"`, `rate: 1500`, `session_cu_milli >= 1`, `0` calls/leaves, AND independent pre-signal `before == [session_name]` passes Go validation, `ar-w2-eval.py --validate-manifest-t4`, and `ar-v050-eval.py recovery()`.
   - Reservation-only interruption (`before == []`, no actual T4 VM allocated) MUST fail `--validate-manifest-t4`!

---

## 4. Verification & Acceptance Criteria

### 4.1 Offline L1 (`make verify-ci` in `df3-l1-sandbox:local`, `--read-only --network=none`)
- Canonical `make verify-ci` in `df3-l1-sandbox:local` exits `0`.
- Selected Python suite executes with `--require-complete` (`0` skipped).
- All new offline T4 Go tests (`TestColab*`, `TestLeaf*`, `TestSanitize*`, `TestSchemas*`) execute explicitly with `0` skipped; existing environment-dependent skip guards (`TestLeafRealDomainB` / `AR_V6_TEST_LEAN_ROOT`, Studio pilot tests) are preserved (never weakened), and host execution of `AR_V6_TEST_LEAN_ROOT`-enabled Lean tests is run and recorded in Stage 4/6 evidence.
- `verify_public_hygiene.py` (`--private-denylist`) reports `0` violations.
- Full base-to-candidate tree diff check (`git diff --name-status 2fbc1466b621450c80fd3c584431c9835bb51cfe..HEAD`) shows EVERY added/modified/deleted/renamed path strictly within `AllowedPaths`, clean `git status --porcelain`, and byte-identical materialized `docs/plans/v050/{SPEC,TICKETS}_AR_V050_W2_T4_FALLBACK.md`.

### 4.2 Stage 6 Live `D-118` Acceptance on Real Colab `T4` (`scripts/ar-w2-eval.py --evidence-dir-t4` & `--validate-manifest-t4`)
1. **Live Gate D on `T4`:** Run built `bin/autoresearcher` (`0.5.0`) against frozen `w2_ellipsoidal_support_upper` under live Colab where `L4` returns assignment 503 -> durable `<run>/04_proof/colab_refusals.jsonl` (`ar.colab_refusal.v1`) recorded -> automatic cascade to `tier_t4` (`Tesla T4`, `AI-MO/Kimina-Prover-RL-1.7B @ 1dfd2228...`, `float16`, `gpu_cascade_reason: "tier_8b_capacity_503"`) -> real local Lean 4.35 `VerifyBranchLeaf` pass (`0 sorry`, standard axioms) -> `pipeline-check --through-stage 5` PASS -> `0` orphans.
2. **Live Interrupted `SIGTERM` + `proof-run --recover` on `T4` (Separate Run):** Start a separate live `T4` run, independently capture `colab sessions` showing `before == [session_name]` (confirming real active T4 VM allocation BEFORE signaling), deliver `SIGTERM`, run `bin/autoresearcher proof-run --recover` (exit `0`), verify signed `session_settled` (absent `worker_script_sha256`, `gpu: "T4"`, `rate: 1500`, `session_cu_milli >= 1`), `recovery_interrupted` terminal, `pipeline-check --through-stage 4` PASS, cleared lease/inflight state, post-recovery `colab sessions` empty (`after == []`, `orphan_sessions == 0`), and repeat `proof-run --recover` exit `0` with `0` additional charge or launch.
3. **Executable Evaluator Verdict:** `python3 scripts/ar-w2-eval.py --evidence-dir-t4 <dir> --run-dir <gate_d_run> --recovery-run-dir <sigterm_run> --binary bin/autoresearcher --out <manifest.json>` and `python3 scripts/ar-w2-eval.py --validate-manifest-t4 <manifest.json>` both exit `0` (`PASS`).
