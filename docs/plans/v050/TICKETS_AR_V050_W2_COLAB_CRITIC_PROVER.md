# Atomic Tickets: Autoresearcher `v0.5.0` Wave 2 (`W2-T01` – `W2-T04`)

- **Spec Reference:** `SPEC_AR_V050_W2_COLAB_CRITIC_PROVER.md` (Revision 5)
- **Repository:** `autoresearcher`
- **Base SHA:** `d0f12d1` (local `main` with Wave 1 `0.5.0.dev1` + independent Wave 3 modules `W3-T01`, `W3-T02`, `W3-T03`)
- **Rule (`D-103`):** Every ticket executes in its own isolated git worktree, strictly respects `AllowedPaths`, passes offline rootless Docker L1 `make verify-ci` (`df3-l1-sandbox:local`, serialized 1 container at a time), and receives dual blind cross-family Stage 5 `5A+5B` review (`GPT-6.3 Astra` / `DeepSeek v4.1 Flash` / `Gemini 4 Neon`, protecting `Claude Opus 5.5` `<10%`).

---

## Ticket `W2-T01` — Foundation: Matrix & Fixtures, Acyclic `ProofProvenance` v2 + `LeafAuditReceipt` + `WriteImmutable`, `4+1` Matrix, Go/Python `critic`/`deepseek` Shims & `cli.AllowedEnvKeys`

- **Priority:** P0 (Phase A Foundation; compiles & passes offline L1 independently, unblocking parallel `W2-T02` + `W2-T03`)
- **Depends On:** None (branches from `main @ d0f12d1`)
- **Parallelizable With:** None (Phase A)
- **Worker Model:** `openai/gpt-6.3-astra`
- **AllowedPaths:**
  - `VERSION`
  - `pyproject.toml`
  - `internal/version/version.txt`
  - `internal/version/version_test.go`
  - `docs/plans/v050/COLAB_RUNTIME_MATRIX.json` (new — byte-identical to `internal/proof/colab_runtime_matrix.json`)
  - `docs/plans/v050/SPEC_AR_V050_W2_COLAB_CRITIC_PROVER.md` (new — hygiene-clean materialized Rev 5 spec)
  - `docs/plans/v050/TICKETS_AR_V050_W2_COLAB_CRITIC_PROVER.md` (new — hygiene-clean materialized Rev 5 tickets)
  - `docs/plans/v050/fixtures/case2b_btn_aro2.lean` (new — exact SHA-256 `fef359cdeabead03b6e80a886fe1152304dbc9c244434a15773d532bd88e0008`)
  - `internal/proof/colab_runtime_matrix.json` (new — embedded single source of truth)
  - `internal/proof/colab_matrix_embed.go` (new — `//go:embed`, schema validation, milli-CU types)
  - `internal/proof/colab_matrix_embed_test.go` (new — includes `TestColabRuntimeMatrixMatchesDocs`)
  - `internal/proof/fs_pin.go` (ONLY export `PinnedDir.WriteImmutable`)
  - `internal/proof/fs_pin_test.go` (test `WriteImmutable` atomic no-replace + lock/log rejection)
  - `internal/novelty/v3_auth.go`
  - `internal/novelty/v3_auth_test.go`
  - `internal/admission/problem.go`
  - `internal/admission/problem_test.go`
  - `internal/admission/evaluate.go`
  - `internal/admission/evaluate_test.go`
  - `internal/proof/schemas.go`
  - `internal/proof/schemas_test.go`
  - `internal/proof/logs.go`
  - `internal/proof/logs_test.go`
  - `internal/proof/generation.go`
  - `internal/proof/commit_test.go`
  - `internal/pipeline/proof.go`
  - `internal/pipeline/proof_v4.go`
  - `internal/pipeline/controller.go` (ONLY live `liveProofFamilies` launch check migration)
  - `internal/pipeline/controller_test.go` (migrate live `MOONSHOT` fixtures to `trust v3` + fixed `["google","openai"]`, retaining separate archival tests)
  - `internal/pipeline/fixture_test.go` (same live vs archival migration; MUST preserve existing `moonshot(t,r)` and `familyFixture` helper signatures for untouched test files!)
  - `internal/pipeline/proof_v4_test.go` (same live `MOONSHOT` fixture migration)
  - `internal/pipeline/import.go`
  - `internal/pipeline/import_test.go`
  - `internal/pipeline/herdr.go`
  - `internal/pipeline/herdr_test.go`
  - `internal/pipeline/v4_family_test.go`
  - `internal/cli/cli.go` (ONLY add `"AR_PRIVATE_HYGIENE_HASHES"` to `AllowedEnvKeys`)
  - `internal/cli/cli_test.go` (test `"AR_PRIVATE_HYGIENE_HASHES"` survives `ScrubEnv()`)
  - `internal/cli/trust.go`
  - `internal/cli/trust_test.go`
  - `internal/cli/simplify.go`
  - `internal/cli/simplify_test.go`
  - `scripts/ar-proof-runner.py`
  - `engine/tests/test_proof_runner.py`
- **Requirements:**
  1. Stamp `0.5.0.dev2` across `VERSION`, `pyproject.toml`, `internal/version/version.txt`, `internal/version/version_test.go`; materialize hygiene-clean `COLAB_RUNTIME_MATRIX.json` (byte-identical to `internal/proof/colab_runtime_matrix.json`, tested by `TestColabRuntimeMatrixMatchesDocs`), `case2b_btn_aro2.lean` (`fef359cd...`), and Wave 2 Rev 5 spec/tickets.
  2. Export `PinnedDir.WriteImmutable(rel string, data []byte) error` in `internal/proof/fs_pin.go` (atomic `linkat` no-replace, rejecting locks/append-only logs).
  3. Add `"AR_PRIVATE_HYGIENE_HASHES"` to `AllowedEnvKeys` in `internal/cli/cli.go` + test in `cli_test.go`.
  4. `internal/novelty/v3_auth.go`: accept `v1` & `v2` in `V4ProofMeta`; add `V4CriticReview = "autoresearcher/v4/critic-review/v1\x00"` (`sweep`, inline).
  5. `internal/admission/problem.go` & `evaluate.go`: authorize `"deepseek"` on `STANDARD` (`WorkerTemplate()` → `"pi-deepseek-persist"`), reject on `MOONSHOT`; add `AllowColabProver *bool` and `PrivateSource *bool` (`omitzero`), reject `IsPrivateSource() && PublicBenchmark`, export `ResolveColabAuth(p Problem, cliAllow bool) (ColabAuthDecision, error)`.
  6. `internal/proof/schemas.go`, `logs.go`, `generation.go`:
     - Add acyclic `LeafAuditReceipt` (`ar.leaf_audit_receipt.v1`, NO `egress_event_sha256`!), `VerifiedLeafBinding`, `OpenProverAttribution` (allowing `Calls == 0 && VerifiedLeaves == 0 && CumulativeCUMilli > 0` + `"uninitialized"` dtype strictly for pre-inference crash settlements!), `CriticFinding`, `CriticReviewRecord` (with `LineageID`, `Validate`, `Verify(policy, contributors)`), full pinned `ColabEgressRecord` wire schema (`ar.colab_egress.v1`, `phase: "intent"|"complete"|"interrupted"|"session_settled"`, mandatory `prompt_sha256` & `worker_script_sha256`, `orphan_receipt_sha256`, durable settlement billing fields `{session_started_utc, session_stopped_utc, elapsed_sec, conservative_rate_mcu_per_hr, start_balance_mcu, stop_balance_mcu, session_cu_milli}` defeating zero-CU forgery, `egress_event_sha256,omitzero`, `EventDigest()` omitting `"egress_event_sha256"` key before `novelty.Canonical`, `Validate`), `BlueprintBranch.{LineageID, CriticReviewSHA256, LineageExhausted, ExhaustedPriorCriticSHA256, SplitParentCriticSHA256, CanonicalDigest()}` (exhaustive 3-state mutual exclusion rejecting any unbound portfolio branch!), `RunLedgerEntry.ArtifactSHA256` (`omitzero`), and `ProofProvenance` v2 (`OpenProverModels`, `InheritedOpenProverModels`, `CriticReviewsSHA256`, `ColabEgressSHA256`).
     - Include a concrete positive acyclic test vector in `schemas_test.go` / `commit_test.go` proving exact publication order `(receipt -> local_audit_receipt_sha256 -> complete -> complete_egress_event_sha256 -> open_prover_attempt_ledger -> session_settled -> session_settled_event_sha256 -> colab_session_settled_ledger -> binding)`, plus negative fixtures for missing branch binding, post-split mismatch, re-signed zero-CU settlement, mismatched ledger `ControllerTabID`/`Epoch`, and positive fixture for paid-before-first-intent pre-inference settlement!
     - Enforce strict `v1` JSON member absence (rejecting even `"open_prover_models": []` in `v1`!), standalone v2 matrix/tuple validation in `ProofProvenance.Validate()` (keeping source-provenance comparison in `proof-import`/`verifyFiles`), ledger-only replay guards in `VerifyRunLedger()` / `replayLedger()` bound strictly to `epoch_reserved.Role == "blueprint_portfolio"` (NEVER reading physical critic/egress files inside `VerifyRunLedger` so `recoverRun` always reaches reconciliation!), full post-seal bidirectional parity (explicit `entry.ControllerTabID == rec.SessionName && entry.Epoch == rec.Epoch` equality!) + complete `04_proof/leaf_audits/*.json` accounting + exact `session_settled` CU cross-check + exhaustive 3-state directly-reviewed/exhausted/split-derived predicates in `bindArtifacts`/`verifyFiles`, frozen immutable v2 fields in `validateTransition`, `LegacyRunAttestation` restricted to `{"openai","google"}`, and zero eager file creation in `InitProofLogs`.
  7. `internal/pipeline/{proof,proof_v4,controller,import,herdr}.go`:
     - Keep backwards-compatible wrappers `callRunner` (calling `callRunnerWithOutcome`) and `generationFor` (calling `generationForWithOpenProver`) AND preserve `moonshot`/`familyFixture` helper signatures in `fixture_test.go`!
     - **Explicitly extend `internal/pipeline/herdr.go`:** add `"critic"` to `proofShim` allowed roles (`openShim` opens `proof-critic-<family>`), add `"deepseek"` to `proofShim` allowed families AND `bindRequest` (`case "deepseek": req.Model = "deepseek-v4.1-flash"`), and add unit test in `herdr_test.go` invoking `invokeProofShim` for BOTH `role="critic"` and `family="deepseek"`!
     - Split `liveProofFamilies` (live `MOONSHOT` strictly fixed `["google","openai"]`, unconditional `len(availablePCFamilies) >= 2` on all live launches & `worker_launched`) from `verifyProofFamilies` (retaining archival replay); migrate live `MOONSHOT` test fixtures while retaining archival tests.
     - Implement clean `publishImport` `InheritedOpenProverModels` preservation (`0` fabricated destination attempts!) + `v2` source-import test; fix `replayLedger`/`recoverRun` strategist recovery with legacy fallback; add `AuthorizationSource` check in `pipeline-check` + negative tests for `fast_pass` critic/colab ledger events and zero-attribution paid sessions!
  8. `internal/cli/simplify.go`, `trust.go`, `scripts/ar-proof-runner.py`, `engine/tests/test_proof_runner.py`: enable `"deepseek"` in `simplifyShim`; add `"critic"` to `RO` and `"deepseek"` to `MODELS` in `ar-proof-runner.py`, reject `--tool-socket` when `role == "critic"`, allow `candidate_blueprint.json` + `critic_reviews/<wave>_<lineage>_r[01].json` in `EVIDENCE`; install additive `proof-{strategist,formalizer,critic,simplify-finder,simplify-editor}-{openai,google,deepseek}` shims (`0700`) in `trust-init`.
- **Verification:** Offline Docker L1 `make verify-ci` EXIT 0 (`W2-T01` compiles and passes completely independently before Phase B!).

---

## Ticket `W2-T02` — Adversarial `Pre-Lean Proof Critic` (`4b+` / `MOONSHOT`, Lineage Cap, Distinct Directly-Reviewed vs Exhausted Snapshots)

- **Priority:** P0 (Phase B — parallel with `W2-T03`)
- **Depends On:** `W2-T01`
- **Parallelizable With:** `W2-T03` (100% disjoint `AllowedPaths`!)
- **Worker Model:** `opencode-go/deepseek-v4.1-flash`
- **AllowedPaths:**
  - `internal/pipeline/proof_critic.go` (new)
  - `internal/pipeline/proof_critic_test.go` (new)
  - `internal/pipeline/session.go` (strategist→critic hook, `LineageID` assignment/inheritance, `candidate_blueprint.json`, revision & `hint_triage` helpers)
  - `internal/pipeline/scheduler.go` (`LineageID` propagation across branch replacement)
  - `internal/pipeline/scheduler_test.go`
  - `internal/pipeline/worker.go` (ONLY read-only `evidence()` support for `critic_reviews/*.json` & `candidate_blueprint.json`)
  - `internal/pipeline/proof_v4_test.go` (update fake actors + role-specific `assertEpochs` assertions cleanly for `"critic"` turns)
  - `internal/pipeline/herdr_test.go` (provision `proof-critic-*` shim & role-specific IPC launch expectations)
  - `internal/pipeline/v4_host_test.go` (update portfolio fake actor for `"critic"` role)
  - `internal/pipeline/controller_host_test.go` (handle `req.Role == "critic"` with read-only `PASS` critic JSON before formalizer dispatch while preserving all real Lean, Vault, APOLLO, and concurrency assertions!)
- **Requirements:**
  1. Implement `internal/pipeline/proof_critic.go` strictly gated on `e.mode == portfolio` and `mode ∈ {"blueprint", "replacement"}` (plus `hint_triage` blueprint replacements; strictly `0` calls/files/`candidate_blueprint.json` in `Fast Pass`!).
  2. Compute `BlueprintBranch.CanonicalDigest()` AFTER `alignRevisions`, write `04_proof/candidate_blueprint.json`, call `callRunnerWithOutcome` (`Role: "critic"`, `ToolSocket: ""`, `Family: e.problem.ProverFamily`), fail closed on `!out.Retired`, publish signed `CriticReviewRecord` via `PinnedDir.WriteImmutable` + signed `critic_reviewed` ledger entry (`ArtifactSHA256`, canonical `Role` commitment, `out.TabID`), synthesizing signed `INCONCLUSIVE_FALLBACK` ONLY on retired timeout/transport/invalid JSON!
  3. Implement exact `(wave_epoch, lineage_id)` transition table:
     - `r0=REVISE_SKETCH/CONDITION_DEFECT -> 1 revision -> r1` (`CriticReviewSHA256 = sha256(r1)`, `LineageExhausted = false`);
     - `r0=PASS -> later replacement -> r1` (`CriticReviewSHA256 = sha256(r1)`, `LineageExhausted = false`);
     - exhausted `r1` -> `0` extra critic calls, commit with **`CriticReviewSHA256 = ""`, `LineageExhausted = true`, `ExhaustedPriorCriticSHA256 = sha256(r1)`, `SplitParentCriticSHA256 = ""`** leaving unaffected siblings intact!
     - `split_sorry` refinement (`split != nil` in `commitPlan`) -> `0` extra critic calls, clear `CriticReviewSHA256`/`ExhaustedPriorCriticSHA256`, carry parent's existing non-empty critic digest in **`SplitParentCriticSHA256`** across recursive splits!
     - Export `reconcileOrphanCriticReviews` helper for non-resuming `--recover` in `W2-T04`.
- **Verification:** `proof_critic_test.go` (Fast Pass `0` calls/files, real non-fallback `r0->r1`, `PASS -> replacement`, exhausted replacement vs directly reviewed vs `split_sorry` recursive-split predicates + missing-binding & post-split replay fixtures, `hint_triage` mutation, `MOONSHOT` `openai` critic, retired fallback vs non-retired fatal error, crash reconciliation, re-signed policy/family/model negative checks) + offline Docker L1 `make verify-ci` EXIT 0.

---

## Ticket `W2-T03` — Closed Privacy Sanitizer, Fixed-Point Milli-CU `ColabCUController`, Domain-B `VerifyBranchLeaf` & `LeafProver`

- **Priority:** P0 (Phase B — parallel with `W2-T02`)
- **Depends On:** `W2-T01`
- **Parallelizable With:** `W2-T02` (100% disjoint `AllowedPaths`!)
- **Worker Model:** `openai/gpt-6.3-astra`
- **AllowedPaths:**
  - `internal/proof/colab_sanitizer.go` (new)
  - `internal/proof/colab_sanitizer_test.go` (new)
  - `internal/proof/colab_cu.go` (new)
  - `internal/proof/colab_cu_test.go` (new)
  - `internal/proof/colab_worker_pin.go` (new — compile-time `ColabWorkerScriptSHA256` + `TestColabWorkerScriptSHA256MatchesRepo`)
  - `internal/proof/colab_prover.go` (new)
  - `internal/proof/tool_proxy.go` (add `ScreenSnapshotBeforeElaboration` for assembled byte-map screening without touching live branch files)
  - `internal/proof/tool_proxy_test.go` (unit tests for `ScreenSnapshotBeforeElaboration`)
  - `internal/proof/lsp_sandbox.go` (add `VerifyBranchLeaf` Domain-B `bwrap` adapter for isolated leaf + single-hole / same-declaration / separate-declaration multi-hole partial-branch verification & real Lean diagnostic parser)
  - `internal/proof/leaf_prover.go` (new)
  - `internal/proof/leaf_prover_test.go` (new)
  - `scripts/ar-colab-worker.py` (new)
  - `engine/tests/test_colab_worker.py` (new — pure stdlib)
  - `Makefile` (ONLY append `engine/tests/test_colab_worker.py` to `CI_PYTEST_STDLIB_TESTS`)
- **Requirements:**
  1. **`colab_sanitizer.go`:** Closed Lean sanitizer + 100% verbatim `verify_public_hygiene.py:176-235` denylist parity (default-file missing = empty; default-file present requires `uid == geteuid()`, exact `mode & 07777 == 0600` rejecting setuid `04600`, `nlink == 1`; explicit missing/unreadable/malformed/0-valid-hashes = FAIL CLOSED; `lstat`/`fstat` `samestat` on `O_NOFOLLOW` FD; `python3 -I -S` `unicodedata.normalize("NFKC", s).casefold()` with ZERO `go.mod` edits; `[-_]` split skipping `len < 3`) + segmented `ValidateOutboundPayload` + locked `AppendColabEgress` (all 4 phases `intent|complete|interrupted|session_settled`, recording `prompt_sha256` & `worker_script_sha256`).
  2. **`colab_cu.go`:** Fixed-point milli-CU `ColabCUState` with durable `InflightSession` (persisting `start_prior_lag_mcu`!) written BEFORE `colab new`, active-session-inclusive `projected_run_total_mcu` updated & checked on every poll (plus conservative failed-poll increment!), overlapping-lag separation (`current_session_observed_billed_mcu = max(0, raw_balance_drop_mcu - start_prior_lag_mcu)`) + account-wide cross-run billing-lag ledger `<stateDir>/colab_account_lag.json` (`0600`, surviving lock handoff between distinct runs), matrix-sourced rate-aware dynamic watchdog margins starting at provisioning through confirmed teardown (`context.Background()` bounded teardown context!), exactly-once settlement emitting `phase: "session_settled"` (with full durable billing proof fields + truthful `"uninitialized"` pre-inference crash support!), host `flock` + `/proc/<pid>/stat` ticks, exact grammar `ar-leaf-<run8>-<call8>`, strict `D3a` routing (NO budget downgrade, `503`/unverified-tier-only cascade to `L4`, `ActiveAssignments == 0` guard, absent-from-sessions = stopped success, `colab sessions` failure = fail-closed, orphan teardown carve-out).
  3. **`scripts/ar-colab-worker.py`, `colab_worker_pin.go`, `tool_proxy.go`, `lsp_sandbox.go` (`VerifyBranchLeaf`), `colab_prover.go`, `leaf_prover.go`:**
     - Pinned `ar-colab-worker.py` (`ColabWorkerScriptSHA256` tested by `TestColabWorkerScriptSHA256MatchesRepo`) installing verified `google.colab.runtime.unassign()` self-destruct BEFORE `uv pip install`, strictly `fp8_per_tensor`/`bfloat16` (NO `bitsandbytes`!).
     - Production `ScreenSnapshotBeforeElaboration` in `tool_proxy.go` + `VerifyBranchLeaf` in `lsp_sandbox.go` executing Check 1 (isolated leaf + `leanchecker` + real structured Lean diagnostic parser) AND Check 2 (assembled single-hole, separate-declaration multi-hole, AND same-declaration multi-hole branch verified by exact shifted original hole spans, `sorryAfter == sorryBefore - 1`, `0` errors), returning acyclic `LeafAuditReceipt` (`ar.leaf_audit_receipt.v1`) persisted via `PinnedDir.WriteImmutable` to `04_proof/leaf_audits/<local_audit_receipt_sha256>.json` FIRST before constructing & hashing `complete`!
     - `LeafProver`: deterministic candidate scan `0..N-1`, stops immediately on first Check-1+Check-2 winner, keeps branch byte-identical on post-splice failure, runs up to `K <= 3` sanitized `<error>` repair rounds, and exposes idempotent `ReconcileEgressRecords` helper (treating an intent as dangling ONLY when it has NEITHER `complete` NOR `interrupted` — handling complete-without-ledger, dangling intent, receipt-before-completion `orphan_receipt_sha256`, repeated consecutive interrupted recovery without duplication, and unsettled `session_settled`) for `--recover`.
- **Verification:** `colab_sanitizer_test.go` (hostile canaries rounds `0..3`, segmented payload, default `0644`/`04600`/hardlink fail-closed, explicit 0-hash/empty fail-closed, hostile Unicode NFKC+casefold parity verified byte-identical to Python gate, `<3`-char subtoken guard), `colab_cu_test.go` (cross-run `Run A -> Run B` AND overlapping `Run A -> Run B -> Run C` billing-lag fixtures, active-session watchdog `26,000 + 3,700 + 400 >= 30,000`, failed-poll conservative increment, first-poll crash, crash-after-new pre-inference lease settlement, multi-leaf reused-session `session_settled` attribution, absent-session stop, `colab sessions` fail-closed, PID reuse, `Fast Pass`/!auth = `0` CLI), `leaf_prover_test.go` (separate-declaration AND same-declaration multi-hole fixtures, acyclic publication vector including `session_settled`, two consecutive `--recover` invocations across crash-after-interrupted boundary, `let`/instance context, post-splice failure byte-identical, later Stage 4.5 simplification preserving `leaf_audits/<sha>.json` & `OpenProverModels`), `test_colab_worker.py` + offline Docker L1 `make verify-ci` EXIT 0.

---

## Ticket `W2-T04` — Pipeline Integration, CLI Flags, Expired-Admission `--recover` & Closed Wave 2 Live `D-118` Eval Harness

- **Priority:** P0 (Phase C Integration & Live Verification Harness)
- **Depends On:** `W2-T02`, `W2-T03`
- **Parallelizable With:** None (Phase C)
- **Worker Model:** `openai/gpt-6.3-astra`
- **AllowedPaths:**
  - `internal/pipeline/controller.go`
  - `internal/pipeline/proof_v4.go`
  - `internal/pipeline/worker.go`
  - `internal/pipeline/proof_v4_test.go`
  - `internal/pipeline/v4_family_test.go`
  - `internal/pipeline/v4_host_test.go`
  - `internal/cli/pipeline.go`
  - `internal/cli/pipeline_test.go`
  - `docs/plans/v050/fixtures/w2_stalled_leaf.json` (new — exact `lean_source_sha256: 4ec87fc3...`, `json_file_sha256: 9a9917e6...`)
  - `scripts/ar-w2-eval.py` (new — closed `ar.w2_acceptance_manifest.v1` evaluator)
  - `engine/tests/test_w2_eval.py` (new — pure stdlib)
  - `Makefile` (ONLY append `engine/tests/test_w2_eval.py` to `CI_PYTEST_STDLIB_TESTS`)
- **Requirements:**
  1. Wire `AllowColabProver` & `PrivateHygieneHashesPath` into `ProofOptions` (`controller.go`) and `--allow-colab-prover` + `--private-hygiene-hashes` flags into `cmdProofRun` (`internal/cli/pipeline.go`), testing actual CLI entry path (including `AR_PRIVATE_HYGIENE_HASHES` surviving `ScrubEnv()` and failing closed on missing/unreadable/malformed/0-hash file!).
  2. Integrate `LeafProver` into `proof_v4.go` & `worker.go` strictly in `portfolio` mode (asserting `e.mode != fastPass`), persisting acyclic `04_proof/leaf_audits/<local_audit_receipt_sha256>.json` → `colab_egress.jsonl` (`complete`, `session_cu_milli: 0`) → signed `open_prover_attempt` (`ArtifactSHA256`) BEFORE atomic branch splice, emitting `phase: "session_settled"` + signed `"colab_session_settled"` on every session close, and aggregating `OpenProverModels` into `generationForWithOpenProver` (`publishWin`, `sealStop`).
  3. Wire teardown-only **`--recover` reachability even after admission expiry** into `runEngine` (`controller.go`, checking `r.intake()` + policy/run-ID without requiring `< 24h` fresh live admission and NEVER permitting renewed compute!) and complete idempotent non-resuming reconciliation into `recoverRun` (`proof_v4.go`, BEFORE `recovery_interrupted` & `sealStop`, under `RunMutation` lock): `ColabCUController.ReconcileOrphans` + `InflightSession` settlement + `session_settled` (including paid-before-first-intent provisioning crash!) + `reconcileOrphanCriticReviews` + `ReconcileEgressRecords` (handling critic-without-ledger, complete-without-ledger, truly dangling intents lacking BOTH `complete` AND `interrupted`, receipt-before-completion `orphan_receipt_sha256`, and repeated consecutive `--recover` invocations without duplicating terminal records!). Test expired-admission `--recover`, paid-before-first-intent settlement, and two consecutive interrupted recoveries through the production CLI!
  4. Commit frozen `docs/plans/v050/fixtures/w2_stalled_leaf.json` (`9a9917e6...`) and implement `scripts/ar-w2-eval.py` + `engine/tests/test_w2_eval.py` enforcing the closed `ar.w2_acceptance_manifest.v1` schema across all 5 Wave 2 Exit Gates (a)–(e) (with Gate (d) explicitly verified through production `proof-run` portfolio integration on **`L4 + Goedel-Prover-V2-8B`**, and Gate (e) explicitly verifying the 3-run overlapping `Run A -> Run B -> Run C` billing-lag fixture asserting Run C's fail-closed reserve rejection!).
- **Verification:** Offline Docker L1 `make verify-ci` EXIT 0, full host `-tags=host_lean -race`, host `.venv` pytest, `5/5` archival replay (`0` mutations), live `scripts/ar-w2-eval.py` `passed: true` + `0` active `colab sessions`.
