# Specification: Autoresearcher `v0.5.0` Wave 2 — Pre-Lean Critic, Colab `Goedel-Prover-V2` LeafProver, Fail-Closed CU Controller & `4+1` Matrix

- **Version:** Revision 5 (Stage 3 Round 5 Final Sign-Off — DeepSeek R4 `APPROVE`; closes all 5 remaining Astra R4 surgical items `W2-R2-01/06/08/09a/09b` + P2 `07777` mask, matrix `poll_interval_sec` single source of truth, and zero-valued `omitzero` integer semantics)
- **Release Target:** `0.5.0.dev2` (Wave 2 of 3 toward `v0.5.0`)
- **Base Commit:** `d0f12d1` (local `main` with Wave 1 `0.5.0.dev1` + independent Wave 3 modules `W3-T01`, `W3-T02`, `W3-T03`)
- **Binding Owner Contract:** `V050_SOTA_PROOF_ENGINE_BRIEF.md` (`v1.3 — FROZEN`, `D-147`) + Owner Wave 2 Decisions (`2026-12-21`):
  1. **`32B / 503` (Approved):** Strict frozen `D3a` GPUs (`H100`, `A100` ONLY — NO `G4`, NO `bitsandbytes`), `tier_32b` fail-closed gated behind `preflight_status == "verified_live"`; Wave 2 Exit Gate (d) explicitly exercises live-verified `L4 + Goedel-Prover-V2-8B` (`dfd02e62...`).
  2. **`Budget cap` (Approved):** Strict `D3a` budget law — on ANY reserve or cumulative run-cap failure, ALWAYS fail closed to `0 CU` local/cloud (**ZERO budget downgrade of `MOONSHOT` or `STANDARD > 1375.00` to `8B`**). Auto-cascade `tier_32b -> tier_8b` (`L4`) ONLY on HTTP `503` or `tier_32b.preflight_status != "verified_live"`, subject to `tier_8b`'s own strict guards.
  3. **`allow_colab` (Approved):** `*bool` (`omitzero`) in `problem.json` — explicit `"allow_colab_prover": false` is irreversible fail-closed deny (`--allow-colab-prover` returns `ErrColabExplicitlyDenied`); `"private_source": true` requires explicit `"allow_colab_prover": true` in `problem.json` (CLI insufficient); contradictory `"private_source": true` + `"public_benchmark": true` rejected fail-closed at intake.
- **Preflight Ground Truth:** `docs/plans/v050/COLAB_RUNTIME_MATRIX.json` (byte-identical to embedded `internal/proof/colab_runtime_matrix.json`, verified by offline L1 test `TestColabRuntimeMatrixMatchesDocs`).

---

## 1. Objectives & Non-Goals

### 1.1 Objectives
1. **`4+1` Cloud + Open-Prover Matrix, `ProofProvenance` v2 & Compatible Foundation APIs (`W2-T01`):**
   - Authorize `"deepseek"` (`opencode-go/deepseek-v4.1-flash`) as up-front primary `STANDARD` prover (`ContributingFamilies: ["deepseek"]`, leaving 3 PC families clean) and in standalone `proof-simplify` (`internal/cli/simplify.go`).
   - Extend Go runner plumbing in `internal/pipeline/herdr.go` (`proofShim`, `bindRequest`) AND `scripts/ar-proof-runner.py` AND `internal/cli/trust.go` (`trust-init`) with canonical role **`"critic"`** (`proof-critic-{openai,google,deepseek}`) and family **`"deepseek"`** (`model: "deepseek-v4.1-flash"`, shims `proof-{strategist,formalizer,critic,simplify-finder,simplify-editor}-deepseek`).
   - Split live launch authorization (`liveProofFamilies`, strictly fixing live `BOUNDED_MOONSHOT` to `["google", "openai"]` and enforcing `len(availablePCFamilies) >= 2` on ALL live launches + `worker_launched` events) from archival verification (`verifyProofFamilies`, retaining `v1`/`v2` archival replay; keeping `LegacyRunAttestation` strictly `{"openai", "google"}`).
   - Upgrade `ProofProvenance` to `ar.proof_provenance.v2` (retaining `v1` verifier with strict absence of v2 JSON members!), preserving backwards-compatible wrapper signatures (`callRunner` → `callRunnerWithOutcome`, `generationFor` → `generationForWithOpenProver`, plus existing `moonshot`/`familyFixture` test helpers) and exporting `PinnedDir.WriteImmutable` in `internal/proof/fs_pin.go` so `W2-T01` compiles and passes offline L1 independently!
   - Preserve `"AR_PRIVATE_HYGIENE_HASHES"` in `cli.AllowedEnvKeys` (`internal/cli/cli.go`) so production CLI never drops an operator-configured privacy denylist.
   - Persist acyclic, cryptographically chained Case 2(b) leaf bindings (`VerifiedLeafBindings []VerifiedLeafBinding` + `RunLedgerEntry.ArtifactSHA256` + `04_proof/leaf_audits/<local_audit_receipt_sha256>.json` + explicit `phase: "session_settled"` CU attribution) and clean `InheritedOpenProverModels` for `imported_verified` runs without fabricating destination compute.
2. **Adversarial `Pre-Lean Proof Critic` (`4b+` & `MOONSHOT` Only, `W2-T02`):**
   - Isolated read-only `"critic"` role (`proof-critic-<family>`, rejecting `--tool-socket`!), strictly `0` calls in `Fast Pass`.
   - Canonical hash projection `BlueprintBranch.CanonicalDigest()` (zeroing `CriticReviewSHA256`, `LineageExhausted`, `ExhaustedPriorCriticSHA256`) computed AFTER `alignRevisions`, `04_proof/candidate_blueprint.json` evidence handoff, atomic `PinnedDir.WriteImmutable` publication to `04_proof/critic_reviews/<wave>_<lineage>_r<rev>.json`, exact `CriticReviewRecord.Verify(policy, contributors)` policy/family/model checks, non-bypassable `(wave_epoch, lineage_id)` budget with distinct replay predicates for directly reviewed (`CriticReviewSHA256`) vs exhausted replacement (`LineageExhausted: true` + `ExhaustedPriorCriticSHA256`) snapshots, and non-resuming `--recover` idempotent reconciliation.
3. **Closed Privacy Sanitizer, Fixed-Point Milli-CU `ColabCUController` & Dual Domain-B `LeafProver` (`W2-T03`):**
   - Exact `ResolveColabAuth(p Problem, cliAllow bool) (ColabAuthDecision, error)` on `*bool` `AllowColabProver` and `*bool` `PrivateSource`.
   - Closed, scope-aware Lean sanitizer + segmented `ValidateOutboundPayload` + exact `verification/gates/verify_public_hygiene.py:176-235` parity (default-file `uid == euid`, `mode == 0600`, `nlink == 1`, `lstat`/`fstat` `samestat`, fail-closed on `0` valid hashes when file exists/explicit, `len(candidate) >= 3`, and zero-dependency exact Unicode NFKC+`casefold` via isolated `python3 -I -S`).
   - Fixed-point milli-CU (`int64`) `ColabCUController`: durable `InflightSession` persisted BEFORE `colab new`, active-session-inclusive `projected_run_total_mcu` checked on every poll (with conservative failed-poll increment), host-wide account billing-lag ledger `<stateDir>/colab_account_lag.json` (`0600`, surviving lock handoff between distinct runs), rate-aware dynamic watchdog margins starting at provisioning through confirmed teardown, host `flock` + `/proc/<pid>/stat` ticks, exact session grammar `ar-leaf-<run8>-<call8>`, absent-from-sessions = confirmed stopped, `colab sessions` failure = fail-closed, independent `context.Background()` bounded teardown context, and live-verified `google.colab.runtime.unassign()` installed BEFORE `uv pip install`.
   - Production Domain-B `bwrap` adapter `VerifyBranchLeaf` in `internal/proof/lsp_sandbox.go` + in-memory assembled snapshot screening `ScreenSnapshotBeforeElaboration` in `internal/proof/tool_proxy.go` supporting BOTH isolated leaf verification (with real structured Lean diagnostics!) AND **single-hole / same-declaration / separate-declaration multi-hole partial-branch assembled verification** by original hole span identity (`sorryAfter == sorryBefore - 1`, `0` errors), writing acyclic content-addressed `04_proof/leaf_audits/<local_audit_receipt_sha256>.json` receipts!
4. **Pipeline Integration, Expired-Admission `--recover` & Closed Wave 2 Live `D-118` Gate (`W2-T04`):**
   - Wire `--allow-colab-prover` & `--private-hygiene-hashes` into `cmdProofRun`, integrate `LeafProver` in `portfolio` mode, wire teardown-only `--recover` reachability even after admission expiry (reconciling Colab orphans, `InflightSession` settlement + `session_settled`, critic files, `complete`-without-ledger, dangling `intent` + receipt-before-completion orphan receipts without permitting renewed compute!), and enforce the closed `ar.w2_acceptance_manifest.v1` schema in `scripts/ar-w2-eval.py` (with Gate (d) explicitly verified on `L4 + Goedel-Prover-V2-8B`!).

### 1.2 Non-Goals
- `Stage 4.5`, `ar-aro-bench`, `export-docx` (already landed on `main @ d0f12d1`).
- Research Studio v2 UI projection (`W3-T04`) and final `0.5.0` 4-case A/B acceptance (`W3-T05`, which owns any post-Wave-2 `COLAB_RUNTIME_MATRIX.json` 32B preflight update prior to Case 2(b)).
- Expanding `D3a` to `G4` or `bitsandbytes`.
- Breaking any historical `v0.4.0` / `v0.5.0.dev1` signed runs (`5/5` archival replay MUST stay 100% green).

---

## 2. Preflight Ground Truth & Frozen Fixtures

### 2.1 Live Preflight Ground Truth (`COLAB_RUNTIME_MATRIX.json`, `ar.colab_runtime_matrix.v2`)
- **Live `L4` (`Goedel-Prover-V2-8B @ dfd02e6271a58375dfbf3ece0175277cf6b6a89a`):** `NVIDIA L4`, `23,034 MiB` VRAM, SM `8.9`, `2,730 mCU/hr`, `vllm 0.35.0` `fp8_per_tensor`, peak `19,268 MiB`, `pass@16` in `47.33s` (`300.44 tok/s`), `3/3` Lean 4.35 PASS (`0 sorry`, standard axioms), `0.29 CU` billed vs `0.38 CU` theoretical (`~115s` lag), persistent kernel & authenticated OAuth2 `upload`/`exec`/`download` verified (`allow_colab_url: false`).
- **Live Autonomous Remote Termination Verified:** `google.colab.runtime.unassign()` autonomously releases the billable server assignment; subsequent `colab sessions` prints `[colab] Pruned 1 stale local session(s).` + `[colab] No active sessions found on server.`. Pre-bootstrap worst-case exposure window (between `colab new` and first `colab exec` installing the remote self-destruct thread) is bounded by `COLAB_RUNTIME_MATRIX.json` `subcommand_timeouts_sec.new (120s) + subcommand_timeouts_sec.exec_init (600s) <= 720s` (`<= 3.00 CU` worst-case on `H100` at `15.00 CU/hr` < `10.00 CU` `reserve_margin_mcu`; `<= 0.60 CU` worst-case on `L4` at `3.00 CU/hr` < `4.00 CU` `reserve_margin_mcu`).
- **Gated `tier_32b` (`Goedel-Prover-V2-32B @ 851bf85d329b0f819e1a44db30e05d16e07d15c0`):** Strict `D3a` `["H100", "A100"]` (`fp8_per_tensor` / `bfloat16`), `preflight_status: "pending_live_preflight_503"`. Controller refuses `tier_32b` unless `preflight_status == "verified_live"`.

### 2.2 Exact Frozen Lean 4.35 Fixtures (Zero Warnings, Verified Locally)
1. **Case 2(b) Frozen Theorem (`docs/plans/v050/fixtures/case2b_btn_aro2.lean`, owned by `W2-T01`):**
   - `Challenge.btn_aro2_ellipsoidal_aarc_duality : Prop`, `1361` bytes, exact SHA-256 **`fef359cdeabead03b6e80a886fe1152304dbc9c244434a15773d532bd88e0008`**.
2. **Wave 2 Stalled-Leaf Fixture (`docs/plans/v050/fixtures/w2_stalled_leaf.json`, owned by `W2-T04`):**
   - `ar.w2_stalled_leaf_fixture.v1`, `target_decl: "w2_ellipsoidal_support_upper"`, `lean_source_sha256` **`4ec87fc39dc6f2f60ad88eb999f960d15c3d6013de7ff181dd01fe292b81b38b`** (`472` bytes; `6/6` baseline tactics `rfl`/`simp`/`linarith`/`nlinarith`/`positivity`/`ring` empirically verified FAIL), canonical JSON SHA-256 **`9a9917e6bc16dba5f65f1305dcb9fd9c72ca3c958e65df87196a0ce50e975534`** (`976` bytes).

---

## 3. Detailed Subsystem Contracts

### 3.1 `ProofProvenance` v2, Acyclic Publication, Semantic Replay & `4+1` Matrix (`W2-T01`)

#### 3.1.1 Signing Domains (`internal/novelty/v3_auth.go`) & Exported Immutable Publication (`internal/proof/fs_pin.go`)
- `V4ProofMeta`: accepts `"ar.proof_provenance.v1"` OR `"ar.proof_provenance.v2"` (`sweep`, `inline = false`).
- `V4CriticReview`: requires `"ar.critic_review.v1"` (`sweep`, `inline = true`).
- Export **`func (d *PinnedDir) WriteImmutable(rel string, data []byte) error`** in `internal/proof/fs_pin.go`: rejects permanent locks/append-only logs identically to `WriteAtomic`, delegates to `d.publish(rel, data, 0600, true)` (`linkat` atomic no-replace, returning an error matching `errors.Is(err, fs.ErrExist)` if target exists!).

#### 3.1.2 Acyclic Receipt + Egress Wire Schema & Exact Cross-Wave `EventDigest()` (`internal/proof/schemas.go`, `logs.go`, `generation.go`)
- **Acyclic Publication Contract (ZERO hash cycle!):**
  1. **`LeafAuditReceipt`** (`ar.leaf_audit_receipt.v1`) contains **NO `egress_event_sha256` field**:
     `{schema_version, run_id, call_id, round, branch_id, node_id, node_revision, leaf_decl, goal_sha256, candidate_index, candidate_sha256, assembled_file, assembled_file_sha256, sorry_before, sorry_after, isolated_passed, assembled_passed, axioms, model_repo, model_revision_sha, gpu, effective_dtype, verified_utc}` (all fields mandatory; `axioms` sorted subset of `{propext, Classical.choice, Quot.sound}`).
     Compute `local_audit_receipt_sha256 := sha256(novelty.Canonical(receipt))` and publish immutably via `PinnedDir.WriteImmutable("04_proof/leaf_audits/" + local_audit_receipt_sha256 + ".json", canonicalReceiptBytes)` **FIRST**!
  2. **`ColabEgressRecord` Complete Pinned JSON Wire Field Table (`schema_version: "ar.colab_egress.v1"`):**
     Every line of `04_proof/colab_egress.jsonl` MUST decode strictly (unknown fields rejected!) into:
     - `schema_version` (`string`, required): `"ar.colab_egress.v1"`
     - `phase` (`string`, required): `"intent" | "complete" | "interrupted" | "session_settled"`
     - `run_id` (`string`, required): non-empty matching run ID
     - `epoch` (`int`, required): `>= 1`
     - `session_name` (`string`, required): matches `^ar-leaf-[a-z0-9]{8}-[a-z0-9]{8}$`
     - `call_id` (`string`, `omitzero`): required non-empty `[a-z0-9]{8,32}` on `intent|complete|interrupted`; **MUST be empty/omitted** on `session_settled`
     - `branch_id` (`string`, `omitzero`): required `^b(?:0[1-9]|[1-9][0-9])$` on `intent|complete|interrupted`; empty on `session_settled`
     - `node_id` (`string`, `omitzero`): required non-empty on `intent|complete|interrupted`; empty on `session_settled`
     - `node_revision` (`int`, `omitzero`): required `>= 1` on `intent|complete|interrupted`; `0` on `session_settled`
     - `leaf_decl` (`string`, `omitzero`): required non-empty on `intent|complete|interrupted`; empty on `session_settled`
     - `goal_sha256` (`string`, `omitzero`): required 64-hex on `intent|complete|interrupted`; empty on `session_settled`
     - `round` (`int`, `omitzero`): `0..3` on `intent|complete|interrupted` (`has_round` / non-negative; `0` on `session_settled`)
     - `allow_colab_prover` (`bool`, required): MUST be `true` on all phases
     - `authorization_source` (`string`, required): `"intake_opt_in" | "cli_flag"`
     - `sanitized_ok` (`bool`, `omitzero`): MUST be `true` on `intent|complete|interrupted`; `false`/omitted on `session_settled`
     - `prompt_sha256` (`string`, `omitzero`): required 64-hex (SHA-256 of exact outbound sanitized JSON payload sent for `(call_id, round)`) on `intent|complete|interrupted`; empty on `session_settled`
     - `worker_script_sha256` (`string`, `omitzero`): required 64-hex matching `ColabWorkerScriptSHA256` on `intent|complete|interrupted`; empty on `session_settled`
     - `model_repo` (`string`, required): pinned HF repo from `COLAB_RUNTIME_MATRIX.json`
     - `model_revision_sha` (`string`, required): pinned 40-hex commit SHA from `COLAB_RUNTIME_MATRIX.json`
     - `gpu` (`string`, required): `"H100" | "A100" | "L4"` (tier-legal against `model_repo`)
     - `effective_dtype` (`string`, required): `"fp8_per_tensor" | "bfloat16"` on `intent|complete|interrupted`; `"fp8_per_tensor" | "bfloat16" | "uninitialized"` on `session_settled` (where `"uninitialized"` is ONLY permitted when `0` `intent`/`complete` records exist for `session_name` — i.e., a paid provisioning/init crash before first inference!)
     - `gpu_cascade_reason` (`string`, `omitzero`): `"" | "tier_32b_unverified_preflight" | "tier_32b_capacity_503"`
     - `elapsed_ms` (`int64`, `omitzero`): `>= 0` on `complete|interrupted|session_settled` (semantically zero-defaulted when omitted by `omitzero`); `0` on `intent`
     - `candidates_returned` (`int`, `omitzero`): `>= 0` on `complete`; `0` on `intent|interrupted|session_settled`
     - `candidates_statically_rejected` (`int`, `omitzero`): `>= 0` on `complete`; `0` otherwise
     - `candidates_attempted_compile` (`int`, `omitzero`): `>= 0` on `complete`; `0` otherwise
     - `candidates_verified` (`int`, `omitzero`): `0 | 1` on `complete`; `0` otherwise
     - `selected_candidate_index` (`*int`, `omitzero`): required `>= 0 && < candidates_returned` iff `phase == "complete" && candidates_verified == 1`; `nil` otherwise
     - `local_audit_receipt_sha256` (`string`, `omitzero`): required 64-hex iff `phase == "complete" && candidates_verified == 1`; empty otherwise
     - `orphan_receipt_sha256` (`string`, `omitzero`): optional 64-hex ONLY on `phase == "interrupted"` (records an uncommitted `04_proof/leaf_audits/<sha>.json` found during `--recover` after crash between receipt write and `complete` append); empty on all other phases!
     - `session_started_utc` (`string`, `omitzero`): required RFC3339Nano UTC ONLY on `phase == "session_settled"`; empty otherwise
     - `session_stopped_utc` (`string`, `omitzero`): required RFC3339Nano UTC (`>= session_started_utc`) ONLY on `phase == "session_settled"`; empty otherwise
     - `elapsed_sec` (`int64`, `omitzero`): `>= 0` ONLY on `phase == "session_settled"` (semantically zero-defaulted when omitted; MUST equal `max(0, ceil((session_stopped_utc - session_started_utc).Seconds()))`); `0` otherwise
     - `conservative_rate_mcu_per_hr` (`int64`, `omitzero`): required `> 0` matching the embedded `COLAB_RUNTIME_MATRIX.json` tier rate for `(model_repo, gpu)` ONLY on `phase == "session_settled"`; `0` otherwise
     - `start_balance_mcu` (`int64`, `omitzero`): `>= 0` ONLY on `phase == "session_settled"`; `0` otherwise
     - `stop_balance_mcu` (`int64`, `omitzero`): `>= 0` ONLY on `phase == "session_settled"`; `0` otherwise
     - `session_cu_milli` (`int64`, `omitzero`): **`0` (omitted) on ALL `intent`, `complete`, and `interrupted` records!** On `phase == "session_settled"` (semantically zero-defaulted when omitted), MUST satisfy durable settlement accounting: `session_cu_milli >= max(max(0, start_balance_mcu - stop_balance_mcu), ceil(elapsed_sec * conservative_rate_mcu_per_hr / 3600))` AND `session_cu_milli >= 1` whenever `elapsed_sec > 0 || start_balance_mcu > stop_balance_mcu` (defeating re-signed zero-CU forgery!).
     - `egress_event_sha256` (`string`, `json:"egress_event_sha256,omitzero"`): empty/omitted on `intent`; required 64-hex equal to `EventDigest()` on `complete`, `interrupted`, and `session_settled`!
     - `timestamp_utc` (`string`, required): RFC3339Nano UTC timestamp
     *(Note: integer fields tagged `,omitzero` — `round`, `elapsed_ms`, `elapsed_sec`, `session_cu_milli`, `start_balance_mcu`, `stop_balance_mcu`, `candidates_*` — are validated semantically as zero-defaulted integers when omitted in canonical JSON.)*
  3. **Exact Unambiguous Canonical Cross-Wave `EventDigest()` (Shared Identically with Wave 3 `W3-T05`!):**
     `EgressEventSHA256` has struct tag `json:"egress_event_sha256,omitzero"`. `EventDigest()` creates a shallow copy with `copy.EgressEventSHA256 = ""`, marshals via `novelty.Canonical(copy)` (which **OMITS the `"egress_event_sha256"` JSON key entirely** — matching `internal/novelty/v3_auth.go:133-136`!), and returns lowercase hex `sha256`! Python consumers (`ar-w2-eval.py`, `ar-v050-eval.py`) MUST delete key `"egress_event_sha256"` (`rec.pop("egress_event_sha256", None)`) before canonical JSON serialization!
     - **Fixed Shared Test Vector:** `W2-T01`, `W2-T03`, and `W3-T05` share a fixed positive fixture asserting byte-exact `(receipt_bytes, local_audit_receipt_sha256, complete_line, complete_egress_event_sha256, open_prover_attempt_ledger, session_settled_line, session_settled_event_sha256, colab_session_settled_ledger, binding)` consistency in publication order!
  4. **`VerifiedLeafBinding`** (inside signed `ProofProvenance.OpenProverModels[]`):
     `{call_id, leaf_decl, branch_id, node_id, node_revision, goal_sha256, candidate_sha256, assembled_file, assembled_file_sha256, local_audit_receipt_sha256, model_repo, model_revision_sha, round, egress_event_sha256}` — where:
     - `local_audit_receipt_sha256 == sha256(04_proof/leaf_audits/<local_audit_receipt_sha256>.json) == complete.LocalAuditReceiptSHA256`,
     - `egress_event_sha256 == complete.EventDigest() == complete.EgressEventSHA256 == ledger.ArtifactSHA256`,
     - and `receipt.{RunID, CallID, Round, BranchID, NodeID, NodeRevision, LeafDecl, GoalSHA256, CandidateSHA256, AssembledFile, AssembledFileSHA256, ModelRepo, ModelRevisionSHA, GPU, EffectiveDtype}` equal the matching fields on `complete` & `binding`!
  5. **`OpenProverAttribution`:**
     `{model_id, model_revision_sha, gpu, effective_dtype, calls, verified_leaves, cumulative_cu_milli, cumulative_cu, verified_leaf_bindings}` (sorted uniquely by `(model_id, model_revision_sha, gpu, effective_dtype)`).
  6. **`ProofProvenance` v2 Added `omitzero` Fields:**
     - `OpenProverModels []OpenProverAttribution` (`json:"open_prover_models,omitzero"` — destination-local Colab compute ONLY)
     - `InheritedOpenProverModels []OpenProverAttribution` (`json:"inherited_open_prover_models,omitzero"` — strictly for `Stage4Mode == "imported_verified"`, copied from authenticated source provenance, NEVER fabricating destination-local attempts!)
     - `CriticReviewsSHA256 string` (`json:"critic_reviews_sha256,omitzero"` — SHA-256 of canonical JSON `map[string]string` keyed by exact relative paths `"04_proof/critic_reviews/<filename>"` → `sha256(fileBytes)`)
     - `ColabEgressSHA256 string` (`json:"colab_egress_sha256,omitzero"` — SHA-256 of raw `04_proof/colab_egress.jsonl` bytes; 0-byte file is forbidden/invalid)
  7. **`RunLedgerEntry.ArtifactSHA256 string` (`json:"artifact_sha256,omitzero"`):** Empty on all pre-v2 events; mandatory 64-hex on every `"critic_reviewed"`, `"open_prover_attempt"`, and `"colab_session_settled"` event.
  8. **No Eager File Creation:** `InitProofLogs` MUST NOT create `04_proof/critic_reviews/`, `04_proof/leaf_audits/`, or `04_proof/colab_egress.jsonl`.

#### 3.1.3 Shared Semantic Replay & Clear Boundary Between `VerifyRunLedger` and `verifyFiles` (`schemas.go`, `logs.go`, `generation.go`, `pipeline/proof.go`)
1. **Strict `v1` Member Absence:** Decode raw JSON object keys before unmarshaling: if `schema_version == "ar.proof_provenance.v1"`, reject presence of ANY v2 key (`open_prover_models`, `inherited_open_prover_models`, `critic_reviews_sha256`, `colab_egress_sha256` — even if empty `[]` or `""`!) AND reject any `04_proof/critic_reviews/`, `04_proof/leaf_audits/`, or `04_proof/colab_egress.jsonl` on disk!
2. **Standalone `ProofProvenance.Validate()`:**
   - Reject `len(ContributingFamilies) > 2`, reject `"deepseek"` paired with any other contributor (no `"deepseek"` in `MOONSHOT`!), reject duplicate families.
   - Validate every `(ModelID, ModelRevisionSHA, GPU, EffectiveDtype)` in `OpenProverModels` and `InheritedOpenProverModels` strictly against the embedded `COLAB_RUNTIME_MATRIX.json` allowlist (pinned HF repos, exact 40-hex SHAs, tier-legal GPUs, `fp8_per_tensor`/`bfloat16`, OR `"uninitialized"` strictly when `Calls == 0 && VerifiedLeaves == 0 && CumulativeCUMilli > 0` for a pre-inference provisioning/init crash settlement!), `VerifiedLeaves == len(VerifiedLeafBindings)`, `CumulativeCUMilli >= 0`, `CumulativeCU == float64(CumulativeCUMilli)/1000.0`, and `Calls >= 1 || (Calls == 0 && VerifiedLeaves == 0 && CumulativeCUMilli > 0)`.
   - When `Stage4Mode == "imported_verified"`: require `len(OpenProverModels) == 0`, `ColabEgressSHA256 == ""`, `CriticReviewsSHA256 == ""`; when `Stage4Mode != "imported_verified"`: require `len(InheritedOpenProverModels) == 0`. Exact equality of `InheritedOpenProverModels` against the authenticated source run's provenance is enforced in `proof-import` and `verifyFiles` (NOT standalone `Validate()`, which has no source run parameter!).
3. **Ledger-Only Verification (`proof.VerifyRunLedger()` & `pipeline.replayLedger()` — NEVER reads physical critic/egress/leaf files so `recoverRun` always reaches reconciliation!):**
   - Bind strictly to the REAL epoch event `epoch_reserved` (`e.Epoch`, `e.Role ∈ {"fast_pass", "blueprint_portfolio"}` from `internal/pipeline/guard.go:168`, `scheduler.go:23-24`!).
   - Track `proofOpen`, `currentEpoch`, `currentMode = e.Role` (updated on `epoch_reserved`), `enrolledFamilies`, and `retiredTabs[tabID] = {role, family, epoch}`:
     - `"worker_launched"` with `Role == "critic"`: requires `proofOpen`, `currentEpoch >= 1`, `currentMode == "blueprint_portfolio"`, `Family ∈ enrolledFamilies`!
     - `"critic_reviewed"`: requires `proofOpen`, `currentEpoch >= 1`, `currentMode == "blueprint_portfolio"`, `Epoch == currentEpoch`, `Family ∈ enrolledFamilies`, `ArtifactSHA256` valid 64-hex, `ControllerTabID` matches a retired `"critic"` worker tab with matching `Family` and `Epoch`, and `Role` parses as canonical `criticLedgerCommitment{LineageID, BranchID, Revision, BlueprintSHA256, Verdict}`!
     - `"open_prover_attempt"`: requires `proofOpen`, `currentEpoch >= 1`, `currentMode == "blueprint_portfolio"`, `Epoch == currentEpoch`, `Family == ""`, `Role == "leaf-prover"`, `ControllerTabID` matches `^ar-leaf-[a-z0-9]{8}-[a-z0-9]{8}$`, `ArtifactSHA256` valid 64-hex!
     - `"colab_session_settled"`: requires `proofOpen`, `currentEpoch >= 1`, `currentMode == "blueprint_portfolio"`, `Epoch == currentEpoch`, `Family == ""`, `Role == "leaf-prover"`, `ControllerTabID` matches `^ar-leaf-[a-z0-9]{8}-[a-z0-9]{8}$`, `ArtifactSHA256` valid 64-hex, and each `ControllerTabID` (`session_name`) may have AT MOST ONE `"colab_session_settled"` entry!
4. **Post-Seal Physical Artifact ↔ Ledger Parity (`bindArtifacts`, `verifyFiles`, `VerifyProvenance`, `pipeline-check`):**
   - Every `04_proof/critic_reviews/*.json` MUST pass `CriticReviewRecord.Verify(policy, p.ContributingFamilies)` (`V4CriticReview` signature, `RunID == p.RunID`, `slices.Contains(p.ContributingFamilies, rec.CriticFamily)`, `policy.ModelToFamily(rec.CriticModel) == rec.CriticFamily`, `rec.WaveEpoch <= guard.WavesCompleted`, canonical filename `<wave>_<lineage>_r<rev>.json`), AND match 1-to-1 with a unique `"critic_reviewed"` ledger entry by `ArtifactSHA256` + `ControllerTabID` + `Role` commitment!
   - **Exhaustive Committed-Snapshot Blueprint Replay Predicates (`W2-R2-06`):** For EVERY committed portfolio branch in `04_proof/blueprint_plan.json` (`BranchID != "fast_pass"`), EXACTLY ONE of the 3 mutually exclusive valid snapshot states MUST hold (any unbound branch with all 3 digest fields empty is **REJECTED**!):
     1. **Directly reviewed (`LineageExhausted == false`, `CriticReviewSHA256 != ""`, `ExhaustedPriorCriticSHA256 == ""`, `SplitParentCriticSHA256 == ""`):** MUST resolve to an authenticated `CriticReviewRecord` in `04_proof/critic_reviews/` whose `BlueprintSHA256 == branch.CanonicalDigest()`, `LineageID == branch.LineageID`, and `sha256(file) == branch.CriticReviewSHA256`!
     2. **Exhausted lineage replacement (`LineageExhausted == true`, `CriticReviewSHA256 == ""`, `ExhaustedPriorCriticSHA256 != ""`, `SplitParentCriticSHA256 == ""`):** MUST resolve to an authenticated `_r1.json` `CriticReviewRecord` in `04_proof/critic_reviews/` with matching `(WaveEpoch, LineageID)` and `Revision == 1` (never crediting the unreviewed replacement branch as directly reviewed!).
     3. **Controller-derived `split_sorry` refinement (`CriticReviewSHA256 == ""`, `ExhaustedPriorCriticSHA256 == ""`, `SplitParentCriticSHA256 != ""`):** produced ONLY when `commitPlan` (`session.go`) mutates `BlueprintBranch.Nodes` via `split != nil` (`split_sorry`) without re-calling the critic (propagating the parent's `CriticReviewSHA256` / `ExhaustedPriorCriticSHA256` / `SplitParentCriticSHA256` across recursive splits!); MUST resolve to an authenticated `CriticReviewRecord` in `04_proof/critic_reviews/` with matching `(WaveEpoch, LineageID)` (preserving provenance without falsely claiming the newly split child nodes were directly critic-reviewed!).
   - Every line in `04_proof/colab_egress.jsonl` (`0`-byte file rejected!) MUST pass `ColabEgressRecord.Validate()` (`Epoch >= 1 && Epoch <= guard.WavesCompleted`). Every `(call_id, round)` MUST be unique with contiguous `round == 0..K`, starting with `"intent"` and ending with EITHER `"complete"` (matched 1-to-1 to a unique `"open_prover_attempt"` ledger entry with exact **`entry.ArtifactSHA256 == rec.EgressEventSHA256 && entry.ControllerTabID == rec.SessionName && entry.Epoch == rec.Epoch`** — covering BOTH `candidates_verified == 1` AND `candidates_verified == 0` complete rounds!) OR `"interrupted"` (ONLY permitted when `p.Status == "interrupted"`, with `0` verified leaves and `0` `open_prover_attempt` entries!).
   - **Session Settlement & Exact CU Cross-Check (Works for Single-Leaf, Reused Multi-Leaf, Pre-Inference Crash & Interrupted Sessions!):**
     Every distinct `session_name` referenced in `04_proof/colab_egress.jsonl` MUST have EXACTLY ONE `phase: "session_settled"` record matched 1-to-1 to a unique signed `"colab_session_settled"` ledger entry with exact **`entry.ArtifactSHA256 == rec.EgressEventSHA256 && entry.ControllerTabID == rec.SessionName && entry.Epoch == rec.Epoch`**! Standalone `ColabEgressRecord.Validate()` enforces durable settlement accounting (`session_cu_milli >= max(max(0, start_balance_mcu - stop_balance_mcu), ceil(elapsed_sec * conservative_rate_mcu_per_hr / 3600))`, `>= 1` whenever `elapsed_sec > 0 || start_balance_mcu > stop_balance_mcu`), and `OpenProverAttribution.CumulativeCUMilli` MUST equal the exact sum of `session_cu_milli` across all `phase: "session_settled"` records for that `(ModelID, ModelRevisionSHA, GPU, EffectiveDtype)`! Pre-inference provisioning/init crash sessions (`0` `intent`/`complete` records for `session_name`, `effective_dtype == "uninitialized"`, `session_cu_milli > 0`) are permitted ONLY when `p.Status == "interrupted"` and attribute `Calls == 0, VerifiedLeaves == 0, CumulativeCUMilli == sum(session_cu_milli)`!
   - **Complete `04_proof/leaf_audits/*.json` Accounting:** Every file in `04_proof/leaf_audits/*.json` MUST have filename `<sha256(file)>.json`, parse as a valid `LeafAuditReceipt`, and be referenced by EITHER a `complete` record's `local_audit_receipt_sha256` (with matching `VerifiedLeafBinding` in `OpenProverModels` and `isolated_passed && assembled_passed` + standard axioms only) OR (only when `p.Status == "interrupted"`) an `interrupted` record's `orphan_receipt_sha256`! Zero unaccounted files!
   - In `pipeline-check` (`internal/pipeline/proof.go`): additionally validate every egress record's `AuthorizationSource` against `admission.ResolveColabAuth(r.problem, ...)` (if `problem.json` has explicit `"allow_colab_prover": false`, ANY egress record fails `pipeline-check`; if `"private_source": true`, `AuthorizationSource` MUST be `"intake_opt_in"`!).
5. **Immutable `validateTransition` Fields:** Across Stage 4.5 simplification (`Gen X -> X+1`), enforce exact equality of `SchemaVersion`, `ProverFamily`, `StrategistFamily`, `ContributingFamilies`, `CriticReviewsSHA256`, `ColabEgressSHA256`, `OpenProverModels`, and `InheritedOpenProverModels`.

#### 3.1.4 Compatible Wrappers, Go Runner Plumbing & Live vs. Archival `4+1` Matrix (`herdr.go`, `import.go`, `proof.go`, `controller.go`, `cli/cli.go`, `cli/simplify.go`, `trust.go`)
- **Zero Breaking Signature Churn in `W2-T01`:**
  - Keep `callRunner(ctx, req) ([]byte, error)` calling new `callRunnerWithOutcome(ctx, req) (runnerOutcome, error)` (`runnerOutcome{TabID, Launched, Retired, Raw}`).
  - Keep `generationFor(meta, guard, graph, files, audit, runID, challenge)` calling new `generationForWithOpenProver(..., openProver, inheritedOpenProver)` so existing callers (`controller.go`, `fixture_test.go`, `proof_v4_test.go`, `simplify_w3_test.go`) compile cleanly!
  - Preserve existing `moonshot(t, r)` and `familyFixture` helper signatures in `internal/pipeline/fixture_test.go` so untouched test files (`check_test.go`, `final_test.go`, `v4_compat_test.go`) remain compilable without edits!
  - Split `liveProofFamilies(p, strategist, policy)` (strictly fixed `["google", "openai"]` on live `MOONSHOT`; `len(availablePCFamilies) >= 2` on ALL live launches & `worker_launched` events!) from `verifyProofFamilies(p, strategist, policy)` (retaining archival single-family `MOONSHOT` & `policy v2` replay, while banning `>= 3` contributors and `"deepseek"` on `MOONSHOT`; keeping `LegacyRunAttestation` strictly `{"openai", "google"}`). Migrate existing live `MOONSHOT` tests in `fixture_test.go` / `controller_test.go` / `proof_v4_test.go` / `herdr_test.go` to 4-family `trust v3` policies and fixed `StrategistFamily: "google"` while preserving explicit archival tests!
- **Go Runner Plumbing (`internal/pipeline/herdr.go`) — Explicitly Required in `W2-T01` (`DS W2-R3-05`, `P2-5`):**
  - Canonical role name is **`"critic"`** (`openShim` at `herdr.go:95` builds `proof-<role>-<family>` → **`proof-critic-openai`**, **`proof-critic-google`**, **`proof-critic-deepseek`**!).
  - Extend `proofShim` (`herdr.go:74`): allow roles `{"formalizer", "strategist", "critic", "simplify-finder", "simplify-editor"}` and families `{"openai", "google", "deepseek"}`.
  - Extend `bindRequest` (`herdr.go:194-201`): add `case "deepseek": req.Model = "deepseek-v4.1-flash"`.
- **CLI Environment Allowlist (`internal/cli/cli.go`):** Add `"AR_PRIVATE_HYGIENE_HASHES"` to `AllowedEnvKeys` so `ScrubEnv()` preserves operator-configured privacy denylists.
- **Standalone Simplifier (`internal/cli/simplify.go`):** Authorize `"deepseek"` in `simplifyShim`.
- **Python Runner & Shims (`scripts/ar-proof-runner.py`, `internal/cli/trust.go`):** `RO = {"strategist", "simplify-finder", "critic"}`, `MODELS` includes `"deepseek": PC["MODELS"]["deepseek"]` (`"deepseek-v4.1-flash"`), explicitly reject `--tool-socket` when `role == "critic"`, allow `04_proof/candidate_blueprint\.json` & `04_proof/critic_reviews/[0-9]+_l[0-9]{2}_r[01]\.json` in `EVIDENCE`, and install additive `proof-{strategist,formalizer,critic,simplify-finder,simplify-editor}-{openai,google,deepseek}` shims (`0700`) in `trust-init`.

---

### 3.2 Adversarial `Pre-Lean Proof Critic` (`internal/pipeline/proof_critic.go`, `W2-T02`)

- **Strict Gating:** Invoked ONLY in `portfolio` mode on `mode ∈ {"blueprint", "replacement"}` (and when `hint_triage` replaces a branch's blueprint content); strictly `0` calls, `0` files, `0` `candidate_blueprint.json` in `Fast Pass`.
- **Canonical Hash Projection (`BlueprintBranch.CanonicalDigest()`):** Hashes canonical JSON of `BlueprintBranch` with `CriticReviewSHA256 = ""`, `LineageExhausted = false`, `ExhaustedPriorCriticSHA256 = ""`, and `SplitParentCriticSHA256 = ""` so the hash computed before stamping review bindings equals `committedBranch.CanonicalDigest()` identically!
- **Exact `(wave_epoch, lineage_id)` State Machine (Exhaustive Directly Reviewed / Exhausted / `split_sorry` Transitions!):**
  - Controller assigns stable `LineageID` (`l01`..`l99`) per portfolio slot; branch replacements (`b01 -> b02`) inherit the slot's `LineageID`, leaving unaffected sibling branches untouched!
  - On `split != nil` (`split_sorry` refinement in `commitPlan`), do NOT re-call the critic; derive the split child branch's binding honestly by clearing `CriticReviewSHA256 = ""` and `ExhaustedPriorCriticSHA256 = ""` and setting `SplitParentCriticSHA256` to the parent's existing non-empty digest (`prior.CriticReviewSHA256`, else `prior.ExhaustedPriorCriticSHA256`, else `prior.SplitParentCriticSHA256`)!
  - Before reviewing a candidate branch (after `alignRevisions`), check existing `_r0.json` and `_r1.json` for `(wave_epoch, lineage_id)`:
    1. Neither `_r0.json` nor `_r1.json` exists → write `04_proof/candidate_blueprint.json`, call `callRunnerWithOutcome` (`Role: "critic"`, `Family: e.problem.ProverFamily`, `ToolSocket: ""`), check `!out.Retired` (fatal error, NEVER fail open!). Publish signed `_r0.json` (`BlueprintSHA256 = branch.CanonicalDigest()`) via `PinnedDir.WriteImmutable` + signed `critic_reviewed` ledger entry (`ArtifactSHA256`, canonical `Role` commitment, `ControllerTabID: out.TabID`). On retired timeout/transport/invalid JSON: synthesize controller-signed `INCONCLUSIVE_FALLBACK` bound to `out.TabID`!
       - If `_r0` verdict ∈ `{"PASS", "INCONCLUSIVE_FALLBACK"}` → stamp `CriticReviewSHA256 = sha256(_r0)`, `LineageExhausted = false`, `ExhaustedPriorCriticSHA256 = ""`, `SplitParentCriticSHA256 = ""`, and commit to Lean!
       - If `_r0` verdict ∈ `{"REVISE_SKETCH", "CONDITION_DEFECT"}` → invoke Strategist ONCE with `_r0.json` in `Evidence`, preserve `LineageID`, align revisions, write updated `candidate_blueprint.json`, run critic at `rev = 1`, publish `_r1.json` (`BlueprintSHA256 = revisedBranch.CanonicalDigest()`) via `WriteImmutable` + signed `critic_reviewed`, stamp `CriticReviewSHA256 = sha256(_r1)`, `LineageExhausted = false`, `ExhaustedPriorCriticSHA256 = ""`, `SplitParentCriticSHA256 = ""`, and proceed unconditionally to Lean!
    2. `_r0.json` exists (`PASS` or `INCONCLUSIVE_FALLBACK`), `_r1.json` does NOT exist, and the branch is replaced later in the same wave (e.g., after falsifier prunes `b01` → replacement `b02` inheriting `l01`, or `hint_triage` replaces a branch's blueprint) → review `b02` using the ONE remaining review at `rev = 1`, publish `_r1.json` (`BlueprintSHA256 = b02.CanonicalDigest()`) + signed `critic_reviewed`, stamp `CriticReviewSHA256 = sha256(_r1)`, `LineageExhausted = false`, `ExhaustedPriorCriticSHA256 = ""`, `SplitParentCriticSHA256 = ""`, and proceed unconditionally to Lean!
    3. `_r1.json` ALREADY exists (lineage budget exhausted!) → do NOT invoke critic (`0` `r2` records ever!), stamp **`CriticReviewSHA256 = ""`, `LineageExhausted = true`, `ExhaustedPriorCriticSHA256 = sha256(_r1)`, `SplitParentCriticSHA256 = ""`**, and proceed unconditionally to Lean! (Preserves `0` extra critic calls AND never falsely claims `b02` itself was reviewed!)
- **Closed `CriticFinding` Validation & `CriticReviewRecord.Verify(policy, contributors)`:** Enforce exact enum categories, severities, length bounds, non-empty findings on `REVISE_SKETCH`/`CONDITION_DEFECT`, empty findings on `INCONCLUSIVE_FALLBACK`, enrolled `CriticFamily`, and `policy.ModelToFamily(CriticModel) == CriticFamily`.

---

### 3.3 Closed Privacy Sanitizer & Segmented Outbound Gate (`D2`, `W2-T03`)

#### 3.3.1 Exact Opt-In Matrix (`internal/admission/problem.go`)
- `Problem` adds `AllowColabProver *bool` (`json:"allow_colab_prover,omitzero"`) and `PrivateSource *bool` (`json:"private_source,omitzero"`). Helper `p.IsPrivateSource() bool` returns `p.PrivateSource != nil && *p.PrivateSource`.
- Reject contradictory `p.IsPrivateSource() && p.PublicBenchmark` in `loadProblem` / `Problem.Validate()`.
- Export **`ResolveColabAuth(p Problem, cliAllow bool) (ColabAuthDecision, error)`**:
  - Explicit `"allow_colab_prover": false`: `cliAllow == true` → `ErrColabExplicitlyDenied`; else `{Allowed: false, Source: "intake_denied"}`.
  - `p.IsPrivateSource()`: explicit `true` → `{Allowed: true, Source: "intake_opt_in"}`; `cliAllow == true` → `ErrColabPrivateRequiresIntakeOptIn`; else `{Allowed: false, Source: "private_default_denied"}`.
  - Non-private: explicit `true` → `{Allowed: true, Source: "intake_opt_in"}`; `cliAllow == true` → `{Allowed: true, Source: "cli_flag"}`; else `{Allowed: false, Source: "default_denied"}`.

#### 3.3.2 Closed Sanitizer & Exact `verify_public_hygiene.py` Denylist Parity (`internal/proof/colab_sanitizer.go`)
1. **Closed Lean Subgoal Rules:** Strip all `--` and nested `/- ... -/` comments; reject ALL non-empty string/raw/interpolated/char literals, guillemets (`«…»`), forbidden commands (`#eval`, `#check`, `#print`, `run_cmd`, `elab`, `macro`, `syntax`, `initialize`, `@[extern]`, `implemented_by`, `unsafe`, `partial`, `axiom`, non-Mathlib `open`/`import`), path patterns, and free `^v[0-9]+$` / `^h[0-9]+$` / `ar_goal_0` collisions. Unicode-aware Lean identifier lexing + capture-avoiding scope-aware α-renaming (`SanitizeMap` kept strictly in host memory).
2. **Exact Authenticated Mathlib Allowlist:** Loaded from verified trust-root `loogle-local` SQLite database (exact declared symbols & namespace segments, NOT broad prefix allowlist) + fixed closed Lean 4 core keyword/type set + bound `v<i>`/`h<i>`/`ar_goal_0`.
3. **100% Verbatim `verification/gates/verify_public_hygiene.py:176-235` Denylist Parity (ZERO new `go.mod` dependencies!):**
   - Resolve denylist path in priority order: `--private-hygiene-hashes` flag (explicit) → `AR_PRIVATE_HYGIENE_HASHES` env (explicit, preserved by `cli.AllowedEnvKeys`) → default `$HOME/.local/state/autoresearcher/private-hygiene-hashes.txt` (`default = true`).
   - Exact `_validate_file` & `_load_denylist` parity (`verify_public_hygiene.py:176-218`):
     - `lstat(path)`: if `ENOENT` and `default == true`, return empty hash set (no error); if `ENOENT` and explicit, **FAIL CLOSED**.
     - Always verify regular file (`S_ISREG`) and readable (`mode & 0o444 != 0`).
     - When `default == true`: additionally require `uid == os.Geteuid()`, exact `mode & 07777 == 0600` (matching Python `stat.S_IMODE` including setuid/setgid/sticky bits so `04600` is rejected!), AND `nlink == 1`!
     - Open with `O_RDONLY | O_NOFOLLOW | O_NONBLOCK`, `fstat(fd)`, re-run the EXACT same file validation on the opened FD, AND verify `samestat(before, opened)` (`dev` and `ino` equal) to eliminate TOCTOU!
     - Parse non-empty non-`#` lines as strict `^[0-9a-f]{64}$`. If **0 valid hashes** (e.g., empty or comment-only file!) → **FAIL CLOSED** (`empty private denylist`, matching `verify_public_hygiene.py:194-196`)!
   - Exact `_private_hits` parity (`verify_public_hygiene.py:221-235`) WITHOUT adding external Go dependencies:
     - Normalize text via isolated stdlib-only `python3 -I -S -c 'import sys, unicodedata; sys.stdout.write(unicodedata.normalize("NFKC", sys.stdin.read()).casefold())'` (fail closed if `python3` errors) — guaranteeing 100% byte-identical NFKC + full Unicode casefold parity with `verify_public_hygiene.py:224` on ligatures (`ﬁ`), fullwidth (`ＡＢＣ`), `ß`, `İ`, and Cyrillic/combining marks inside both host and offline Docker L1!
     - Extract tokens `[0-9A-Za-z\u00C0-\u024F\u0400-\u04FF_-]{3,}`, split on `[-_]` only, **skip any candidate with `len(candidate) < 3`** (`verify_public_hygiene.py:229`), and check lowercase `SHA-256` against the denylist set!
4. **Segmented `ValidateOutboundPayload(req, serializedJSON, runID, problemID, allowlist, privateHashes)` (Rounds `0..3`):**
   - **Fixed Template Boilerplate:** Exact compile-time upstream Goedel-V2 system/instruction template strings are verified byte-equal to the frozen template constants (exempt from the Mathlib identifier allowlist!).
   - **Dynamic Lean & Diagnostic Spans:** Every dynamic subgoal, prior model proof echo, and `<error>...</error>` diagnostic span MUST contain ONLY allowlisted Mathlib/Lean-core/bound identifiers (unknown free identifiers stripped to `<id>` in diagnostics and rejected in subgoals!).
   - **Whole Serialized JSON Bytes:** The ENTIRE final UTF-8 JSON bytes sent to `colab upload` MUST pass path-pattern rejection, secret-pattern rejection (`leaksSecret`), `RunID`/`ProblemID` absence check, and the exact `_private_hits` denylist scan BEFORE upload!

---

### 3.4 Bulletproof Fixed-Point Milli-CU `ColabCUController` (`D3a`, `W2-T03`)

- **Embedded Matrix Single Source of Truth (`internal/proof/colab_matrix_embed.go` + `colab_runtime_matrix.json`):** `//go:embed`, verified byte-identical to `docs/plans/v050/COLAB_RUNTIME_MATRIX.json` by `TestColabRuntimeMatrixMatchesDocs`.
- **Session Naming, Host Lock & Reuse Scope:**
  - Exact session name grammar: `ar-leaf-<run8>-<call8>` (`^ar-leaf-[a-z0-9]{8}-[a-z0-9]{8}$`); lease file `<stateDir>/colab-leases/<session_name>.json` (`0600`); `RunLedgerEntry.ControllerTabID == session_name`.
  - Hold exclusive host `flock` (`<stateDir>/colab.lock`, `0600`) across the ENTIRE active paid GPU lifecycle (`ReconcileOrphans` → `colab usage` → reservation → `colab new` → inference rounds → `colab stop -s` → empty `colab sessions` confirm → account-lag ledger update). Lease records `pid` + Linux `/proc/<pid>/stat` `pid_start_ticks` to prevent PID reuse!
  - Reuse one active Colab session across repair rounds `0..3` of a leaf and across stalled leaves within the same wave batch; tear down cleanly at batch completion, watchdog stop, or wave exit using an **independent bounded teardown context (`context.WithTimeout(context.Background(), 90*time.Second)`)** so an already-canceled root context NEVER aborts `colab stop -s`!
- **Durable Pre-Provision Reservation, Active-Session-Inclusive Accounting & Account-Wide Cross-Run Lag (`W2-R2-01`):**
  - **Per-Run State (`04_proof/.colab_cu_state.json`, `0600`):**
    ```go
    type ColabCUState struct {
        SchemaVersion        string           `json:"schema_version"` // "ar.colab_cu_state.v1"
        CompletedSessionsMCU int64            `json:"completed_sessions_mcu"`
        HighWaterTotalMCU    int64            `json:"high_water_total_mcu"`
        InflightSession      *InflightSession `json:"inflight_session,omitzero"` // written & fsynced BEFORE colab new!
    }
    ```
    where `InflightSession` records `{session_name, tier_name, gpu, reserved_mcu, start_balance_mcu, start_prior_lag_mcu, started_utc, last_ok_poll_utc, conservative_rate_mcu_per_hr, max_observed_rate_mcu_per_hr, high_water_session_mcu}`.
  - **Account-Wide Cross-Run Lag Ledger (`<stateDir>/colab_account_lag.json`, `0600`, protected by `<stateDir>/colab.lock`!):**
    Stores `[]AccountLagEntry{session_name, run_id, settled_unbilled_mcu, settled_utc, expires_utc}` (300s retention window) across ALL runs sharing the Colab account! Whenever Run A settles a session (normal close OR `--recover`), it appends any `unbilled > 0` to `<stateDir>/colab_account_lag.json` and `fsync`s BEFORE releasing `colab.lock`. When Run B acquires `colab.lock`, it prunes entries with `expires_utc <= now` and sums ALL remaining `settled_unbilled_mcu` across every run as `start_prior_lag_mcu`!
  - **Pre-Provision Law:** Write & `fsync` BOTH `<stateDir>/colab-leases/<session>.json` (`state: "creating"`) AND `ColabCUState.InflightSession` (persisting `start_prior_lag_mcu`!) **BEFORE** invoking `colab new`! Fail closed if `.colab_cu_state.json` or `colab_account_lag.json` is corrupt/unreadable or shows a regressed `high_water_total_mcu`!
  - **Every-Poll Active-Session-Inclusive Accounting & Overlapping-Lag Separation (starting immediately at `colab new` through confirmed teardown!):**
    - `effRateMCU = max(tier.ConservativeCUPerHrMCU, inflight.MaxObservedRateMCU, liveUsage.UsageRateMCU)`.
    - On a successful `colab usage` poll at `now`:
      * `raw_balance_drop_mcu = max(0, inflight.StartBalanceMCU - liveUsage.BalanceMCU)`
      * **`current_session_observed_billed_mcu = max(0, raw_balance_drop_mcu - inflight.StartPriorLagMCU)`** (conservatively attributes up to `start_prior_lag_mcu` of the account balance drop to prior sessions' delayed billing so overlapping `A -> B -> C` lag can NEVER under-count Run B's own unbilled CU!)
      * `elapsed_est_mcu = ceil((now - inflight.StartedUTC).Seconds() * effRateMCU / 3600)`
      * `active_accrued_mcu = max(raw_balance_drop_mcu, elapsed_est_mcu, inflight.HighWaterSessionMCU)`
      * `active_unbilled_mcu = max(0, active_accrued_mcu - current_session_observed_billed_mcu)`
      * Update `inflight.HighWaterSessionMCU = active_accrued_mcu` and `inflight.LastOKPollUTC = now`.
    - On a FAILED `colab usage` poll at `now`:
      * Conservatively advance `inflight.HighWaterSessionMCU += ceil((now - inflight.LastOKPollUTC).Seconds() * effRateMCU / 3600)` (monotonic, never under-counts during poll outages!).
    - Advance **`projected_run_total_mcu = max(state.HighWaterTotalMCU, state.CompletedSessionsMCU + inflight.HighWaterSessionMCU)`**, persist `state.HighWaterTotalMCU = projected_run_total_mcu` atomically in `.colab_cu_state.json`!
    - Compute **`effective_balance_mcu = live_balance_mcu - active_unbilled_mcu - sum(unexpired account_lag.settled_unbilled_mcu)`** (`active_unbilled_mcu == 0` when no session is inflight).
  - **Exactly-Once Settlement (normal stop, failed init, ambiguous `colab new` timeout, or recovery from lease):**
    - Poll `colab usage` after confirmed stop (or use conservative elapsed estimate if `colab usage` fails), compute `raw_balance_drop_mcu = max(0, inflight.StartBalanceMCU - stopBalanceMCU)`, `current_session_observed_billed_mcu = max(0, raw_balance_drop_mcu - inflight.StartPriorLagMCU)`, and `settled_mcu = max(raw_balance_drop_mcu, ceil(elapsed_sec * effRateMCU / 3600), inflight.HighWaterSessionMCU)` (with `settled_mcu >= 1` whenever `elapsed_sec > 0 || raw_balance_drop_mcu > 0`).
    - Add `settled_mcu` ONCE to `CompletedSessionsMCU`, advance `HighWaterTotalMCU = max(HighWaterTotalMCU, CompletedSessionsMCU)`, append **`unbilled = max(0, settled_mcu - current_session_observed_billed_mcu)`** (when `> 0`) to account-wide `<stateDir>/colab_account_lag.json` (fresh 300s expiry), clear `InflightSession` atomically, and emit ONE `phase: "session_settled"` egress record (`session_started_utc`, `session_stopped_utc`, `elapsed_sec`, `conservative_rate_mcu_per_hr`, `start_balance_mcu`, `stop_balance_mcu`, `session_cu_milli: settled_mcu`, `effective_dtype: confirmedDtypeOrUninitialized`) + ONE signed `"colab_session_settled"` ledger entry!
- **Exact `SelectTier` & Rate-Aware Watchdog:**
  - Strict `D3a` routing: `Fast Pass` → `Disabled` (`0` CLI calls); `!auth.Allowed` → `ErrColabDisallowed` (`0` CLI calls); `STANDARD && liveBalanceMCU <= 1_375_000` → `tier_8b`, else `tier_32b`.
  - Strict budget check on target tier (NO budget downgrade!): `effective_balance_mcu > 50_000 + target.ReserveMarginMCU` AND `state.HighWaterTotalMCU + target.ReserveMarginMCU <= runCapMCU` (`30_000` / `80_000`).
  - Capacity-only cascade `tier_32b -> tier_8b`: ONLY when `tier_32b.PreflightStatus != "verified_live"` OR all `["H100", "A100"]` return HTTP `503` (checking `tier_8b.PreflightStatus == "verified_live"` AND `tier_8b`'s own strict reserve/cap checks!).
  - **Watchdog (single source of truth from `COLAB_RUNTIME_MATRIX.json`: `pollIntervalSec = matrix.CUPolicy.PollIntervalSec` (`180s`), `usageTimeoutSec = matrix.Transport.SubcommandTimeoutsSec.Usage` (`30s`), `stopTimeoutSec = matrix.Transport.SubcommandTimeoutsSec.Stop` (`60s`), `sessionsTimeoutSec = matrix.Transport.SubcommandTimeoutsSec.Sessions` (`30s`), `pollDelaySec = max(0, actualSinceLastTickSec - pollIntervalSec)`):**
    `dynamicMarginMCU = max(tier.NextPollMarginMCU + tier.TeardownMarginMCU, ceil((pollIntervalSec + pollDelaySec + usageTimeoutSec + stopTimeoutSec + sessionsTimeoutSec) * effRateMCU / 3600))`.
    Stop immediately if **`projected_run_total_mcu + dynamicMarginMCU >= runCapMCU`** OR **`effective_balance_mcu - dynamicMarginMCU <= 50_000`** OR **`>= 2` consecutive `colab usage` poll failures**!
- **Orphan Teardown Semantics (`W2-R2-08`):**
  - Pinned absolute `colab` binary (`O_NOFOLLOW`, owner `0` or `euid`, `mode & 0022 == 0`); explicit per-subcommand timeouts from `COLAB_RUNTIME_MATRIX.json`.
  - `ReconcileOrphans` runs on provisioning startup, shutdown, and `--recover` (carved out from provisioning gate: runs whenever ANY managed lease exists in `<stateDir>/colab-leases/` even if admission expired or `--allow-colab-prover` omitted; when NO managed lease exists, `Fast Pass` and `!auth.Allowed` invoke `0` `colab` CLI calls!).
  - Require `liveUsage.ActiveAssignments == 0` before `colab new`.
  - `colab stop -s <name>` error when `<name>` is confirmed absent from subsequent `colab sessions` = **confirmed stopped success**. Failure of `colab sessions` itself = fail closed `ErrOrphanSessionUnconfirmed`!

---

### 3.5 Domain-B `VerifyBranchLeaf` Adapter, `LeafProver` & Expired-Admission `--recover` (`W2-T03`, `W2-T04`)

- **Pinned Worker (`scripts/ar-colab-worker.py`, `internal/proof/colab_worker_pin.go`):**
  - Compile-time `ColabWorkerScriptSHA256` tested by `TestColabWorkerScriptSHA256MatchesRepo`, verified on disk via `O_NOFOLLOW` before upload.
  - Installs verified **`google.colab.runtime.unassign()`** daemon thread (`900s` idle / `5700s` wall, fallback `os._exit(99)`) in the **VERY FIRST** `colab exec` BEFORE `uv pip install`; supports ONLY `fp8_per_tensor` / `bfloat16` (NO `bitsandbytes`!).
- **Production Domain-B Adapter `VerifyBranchLeaf` (`internal/proof/lsp_sandbox.go`) & Assembled Snapshot Screening (`internal/proof/tool_proxy.go`):**
  - Add **`ScreenSnapshotBeforeElaboration(ctx context.Context, o HelperScreenOptions, assembledFiles map[string][]byte) (ScreenedSolution, error)`** in `internal/proof/tool_proxy.go` that validates the exact assembled byte map against `frozenChallenge` through the exact same static helper parser/screener + falsifier + planned-statement checks without mutating live branch files!
  - `VerifyBranchLeaf` (`internal/proof/lsp_sandbox.go`) reuses `domainArgs()`, `domainBinds`, and `o.Budget.AcquireBatch(ctx)`!
  - **Input:** `LeafVerifyOptions{Screen, Budget, ChallengeSHA256, Obligation LeafObligation, CandidateTactic string, CallID, ModelRepo, ModelRevisionSHA, GPU, EffectiveDtype string, Round, CandidateIndex int}` where `LeafObligation` pins `{BranchID, NodeID, NodeRevision, LeafDecl, SourceFile, SourceSHA256, HoleStart, HoleEnd, HeaderSource, GoalSHA256}`.
  - **Check 1 (Isolated Leaf):** Splice `CandidateTactic` onto `HeaderSource` after `:= by`, run `verifier.ScanStaticForbidden` (`0 sorry`, `0` forbidden), compile isolated module inside Domain-B `bwrap` (`lake env lean` + `leanchecker` verifying exact target type & `{propext, Classical.choice, Quot.sound}` only!). On compile failure, parse real structured Lean compiler diagnostics (`[]LeanDiagnostic{File, Line, Column, Severity, Message}` from Lean stderr/stdout) for sanitized `<error>...</error>` feedback!
  - **Check 2 (Assembled Original Branch — Single-Hole, Separate-Declaration & Same-Declaration Multi-Hole Safe!):**
    - Extract ordered original `sorry` byte spans `[(s_0, e_0), ..., (s_{m-1}, e_{m-1})]` (`m == sorryBefore`) in `snapshot.Files[SourceFile]` (`sha256 == SourceSHA256`), asserting target hole index `k` matches `[HoleStart, HoleEnd]`.
    - Splice `CandidateTactic` into `[s_k, e_k]` (`delta = len(CandidateTactic) - (e_k - s_k)`), asserting zero edits outside `[s_k, e_k]`.
    - Verify `sorryAfter == sorryBefore - 1` AND the remaining `m - 1` `sorry` spans in the assembled file equal the exact shifted spans `{(s_j, e_j) : j < k} ∪ {(s_j + delta, e_j + delta) : j > k}` (zero newly introduced `sorry`s!).
    - Re-screen the assembled snapshot via **`ScreenSnapshotBeforeElaboration`** + `verifier.ScanStaticForbidden` (`len(forbidden) == 0`).
    - Compile complete assembled branch inside Domain-B `bwrap`: require `exitCode == 0` and `0` errors; if `sorryAfter == 0`, run `leanchecker` confirming `{propext, Classical.choice, Quot.sound}` only; if `sorryAfter > 0` (separate-declaration OR same-declaration multi-hole!), permit `declaration uses 'sorry'` warnings ONLY on declarations that still contain `>= 1` preserved original hole span `j != k` (rejecting any `sorry` warning on a declaration with `0` preserved original holes or in `Challenge.lean`!).
    - Return canonical **`LeafAuditReceipt`** (`ar.leaf_audit_receipt.v1`, acyclic — NO `egress_event_sha256`!) + `AssembledSource` + `AssembledFileSHA256`. On Check 2 failure, original branch stays **byte-identical** and `VerifiedLeaves` is NOT incremented!
- **Acyclic Durable Publication Order (`LeafProver` → `proof_v4.go` / `worker.go`):**
  1. Append `phase: "intent"` (with `prompt_sha256`, `worker_script_sha256`, `sanitized_ok: true`, `session_cu_milli: 0`) to `04_proof/colab_egress.jsonl` BEFORE upload.
  2. Scan returned candidates deterministically `0..N-1`; stop immediately on first Check-1 + Check-2 winner (suppressing remaining batch candidates & repair rounds).
  3. On winner (or round exhaustion):
     - If winner: compute `local_audit_receipt_sha256 := sha256(canonical(receipt))` and write `04_proof/leaf_audits/<local_audit_receipt_sha256>.json` via `PinnedDir.WriteImmutable` **FIRST**;
     - Construct `phase: "complete"` (carrying `local_audit_receipt_sha256` if winner, `session_cu_milli: 0`), compute `egress_event_sha256 := rec.EventDigest()`, append to `04_proof/colab_egress.jsonl`;
     - Append signed `"open_prover_attempt"` ledger entry (`ArtifactSHA256 == egress_event_sha256`);
     - **ONLY AFTER** durable receipt + egress + ledger exist, atomically apply the verified tactic to the branch file (`InputSHA256` check)!
  4. On session teardown (batch/wave end, watchdog, or `--recover`): settle CU once → append `phase: "session_settled"` (`session_cu_milli: settled_mcu`, `egress_event_sha256: EventDigest()`) → append signed `"colab_session_settled"` ledger entry (`ArtifactSHA256 == egress_event_sha256`)!
- **Expired-Admission Teardown-Only `--recover` Path (`internal/pipeline/controller.go` & `proof_v4.go`, `W2-R2-08`):**
  - In `runEngine` (`internal/pipeline/controller.go`): when `opts.Recover == true`, validate `r.intake()` + run-ID/policy integrity (allowing expired `< 24h` falsification/clearance age!), acquire `.run_mutation.lock`, pin `root`, and dispatch strictly to `e.recoverRun()` — **NEVER** invoking `executeProof` or permitting renewed compute!
  - Inside `recoverRun` (`internal/pipeline/proof_v4.go`, BEFORE `recovery_interrupted` & `sealStop`):
    1. Reconcile Colab orphans (`ColabCUController.ReconcileOrphans`), settle any open `InflightSession` / stale lease into `.colab_cu_state.json` + `<stateDir>/colab_account_lag.json`, and emit `phase: "session_settled"` + signed `"colab_session_settled"` ledger entry for any unsettled `session_name`!
    2. Reconcile orphaned signed `04_proof/critic_reviews/*.json` files missing their `"critic_reviewed"` ledger entry idempotently.
    3. Reconcile `04_proof/colab_egress.jsonl` & `04_proof/leaf_audits/*.json`:
       - Idempotently append missing `"open_prover_attempt"` for any verified `phase: "complete"` record (including `candidates_verified == 0`!).
       - **Idempotent Dangling-Intent Definition (`W2-R2-08`):** A `(call_id, round)` `phase: "intent"` record is **dangling** iff it has **NEITHER** a matching `phase: "complete"` **NOR** a matching `phase: "interrupted"` record! If an earlier `--recover` already appended a valid `phase: "interrupted"` record (e.g., before crashing prior to `sealStop`), a second `--recover` MUST validate the existing terminal record and NEVER append a duplicate!
       - For each truly dangling `phase: "intent"` record, scan `04_proof/leaf_audits/*.json` for matching `(call_id, round)`; if an uncommitted receipt exists (crash between receipt write and `complete` append!), bind its digest onto `phase: "interrupted"` via `orphan_receipt_sha256` (NEVER splicing the uncommitted candidate into branch files!) and append `phase: "interrupted"` (`session_cu_milli: 0`, `egress_event_sha256: EventDigest()`) so `sealStop` cleanly seals interrupted runs!

---

## 4. Verification Plan & Closed Wave 2 Acceptance Manifest (`ar.w2_acceptance_manifest.v1`)

### 4.1 Per-Ticket Offline Docker L1 (`df3-l1-sandbox:local make verify-ci`)
Each ticket passes offline `make verify-ci` EXIT 0 with its own suites (`W2-T01`: `test_proof_runner.py` + `TestColabRuntimeMatrixMatchesDocs` + fixed acyclic `(receipt, egress, ledger, binding)` vector; `W2-T02`: `proof_critic_test.go` + updated `proof_v4_test.go`/`herdr_test.go`/`controller_host_test.go`; `W2-T03`: adds `test_colab_worker.py` + `TestColabWorkerScriptSHA256MatchesRepo` + `tool_proxy_test.go`; `W2-T04`: adds `test_w2_eval.py` for the complete Wave 2 suite).

### 4.2 Closed Wave 2 Live `D-118` Acceptance Manifest (`scripts/ar-w2-eval.py`, `ar.w2_acceptance_manifest.v1`)
Persisted to `~/.local/state/autoresearcher/v050-w2-acceptance/ACCEPTANCE_MANIFEST.json`, independently recomputing `passed` (non-zero exit on any missing/stale/failed gate):
- **Top-level:** `schema_version: "ar.w2_acceptance_manifest.v1"`, `engine_version: "0.5.0.dev2"`, `git_head_sha`, `passed`, `gates: {gate_a_fast_pass, gate_b_privacy, gate_c_critic, gate_d_live_l4_leaf, gate_e_matrix_replay}`.
- **`gate_a_fast_pass`:** Production `Fast Pass` invocation under instrumented subprocess trace proving `colab_subprocess_count == 0`, `critic_calls == 0`, `critic_reviews_dir_absent == true`, `colab_egress_absent == true`.
- **`gate_b_privacy`:** Exact `ResolveColabAuth` matrix checks (explicit `false` + CLI fails; `private_source: true` + CLI fails; `private_source + public_benchmark` fails), production CLI entry test with unreadable/malformed/0-hash `AR_PRIVATE_HYGIENE_HASHES` failing closed + default-file `0644`/hardlink failing closed, hostile Unicode NFKC+`casefold` parity canary (`ﬁ`, `ＡＢＣ`, `ß`, `İ`, `<3`-char subtoken guard), AND hostile canary across rounds `0..3` recording outbound JSON digests (`prompt_sha256`) with `leaked_tokens == 0`.
- **`gate_c_critic`:** Real non-fallback critic revision sequence (`r0` + `r1` file SHA-256s, signed `critic_reviewed` `ArtifactSHA256` join, `verdict != "INCONCLUSIVE_FALLBACK"`, replacement-cap proof `max_rev == 1` across `b01 -> b02` and `PASS -> replacement`, distinct `CriticReviewSHA256` vs `LineageExhausted + ExhaustedPriorCriticSHA256` verification), PLUS separate `INCONCLUSIVE_FALLBACK` test AND re-signed semantic tamper rejection!
- **`gate_d_live_l4_leaf` (Explicitly `L4 + Goedel-Prover-V2-8B`!):** Production **`proof-run` portfolio pipeline** run against frozen `docs/plans/v050/fixtures/w2_stalled_leaf.json` (`json_file_sha256 == 9a9917e6...`, `lean_source_sha256 == 4ec87fc3...`, `6/6` baseline tactics verified failing) executing on **`L4 + Goedel-Prover-V2-8B` (`dfd02e62...`)** (any optional 32B evidence is supplementary only and NEVER substitutes for Gate (d)!), verifying acyclic end-to-end join across signed `ProofEnvelope.Provenance.OpenProverModels[].VerifiedLeafBindings` ↔ `04_proof/leaf_audits/<local_audit_receipt_sha256>.json` ↔ `04_proof/colab_egress.jsonl` (`intent` → `complete` → `session_settled`) ↔ signed `open_prover_attempt` & `colab_session_settled` `ArtifactSHA256` ↔ `pipeline-check --through-stage 5`, PLUS explicit before/after `colab sessions` inventories for BOTH normal exit AND `SIGTERM` crash recovery (`orphan_sessions == 0`)!
- **`gate_e_matrix_replay`:** `4+1` positive/negative runs (`STANDARD openai/deepseek`, `MOONSHOT google+openai` leaving `anthropic`+`deepseek` PC-clean), `--recover` non-resuming crash reconciliation at EVERY boundary (including **expired-admission teardown-only `--recover`**, critic-without-ledger, complete-without-ledger, intent-without-complete, two consecutive recoveries across crash-after-interrupted without duplicating terminal records, receipt-before-completion `orphan_receipt_sha256`, `inflight` CU settlement + `session_settled`, paid-before-first-intent pre-inference settlement, multi-leaf reused-session CU attribution), cross-run account billing-lag tests covering BOTH immediate `Run A -> Run B` handoff AND **3-run overlapping `Run A -> Run B -> Run C` lag proving Run C's reserve rejection after Run A's lag expires while Run B's unbilled charge remains active**, active-session watchdog cap test (`26,000 + 3,700 + 400 >= 30,000`), re-signed semantic tamper tests (`fast_pass` critic/colab events, impossible epoch, reused call_id, missing `session_settled` / zero-CU elapsed settlement, mismatched ledger `ControllerTabID`/`Epoch`, wrong CU total, unauthorized tuple, v1 empty v2 member, unbound portfolio branch & post-split/exhausted-lineage mismatch), `v2` source-import test (`InheritedOpenProverModels` with `0` fabricated destination attempts), full host `-tags=host_lean -race` + `.venv` pytest, outgoing range hygiene (`0` violations), AND exact 5-run historical archival inventory recording per-run `{run_id, through_stage, archive_manifest_sha256, tree_sha256_before, tree_sha256_after, passed}` (`0` mutations across all 5!).
