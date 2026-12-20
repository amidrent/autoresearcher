# Autoresearcher `v0.5.0` Wave 1 — Atomic Implementation Tickets (Revision 4)

- **Companion Spec:** `SPEC_AR_V050_W1_FALSIFIER_SEMANTIC.md` (Revision 4)
- **Integration Branch:** `feat/v050-w1-falsifier-semantic` (branched from `main @ 3c190c1dc9da79a4adf648d0d707838fcefb1447`)
- **Commit Identity:** `amidrent` (GitHub noreply address; zero personal email headers)
- **Model Routing (`D-144`, `D-150`):** Use `openai/gpt-6.3-astra` and `opencode-go/deepseek-v4.1-flash` via `hc-space "Autoresearcher" --bg`. NEVER spawn `neon-worker` / `agy gemini-4-neon` (`D-144`) or `deepseek-v4-pro` (`D-150`).
- **Dependency Graph:**
  - **Phase A (Prerequisite):** `W1-T01` (`0.5.0.dev1` stamp + hygiene-clean `docs/plans/v050/` docs + Extended Mathematical IR `ar.sublemma_ir.v2` with derived `v1` helpers & explicit `W1-R1-12` activation guard). Merged first.
  - **Phase B (Parallel after `W1-T01`, then clean integration + fresh full L1 & Stage 5 on exact integrated SHA):**
    - `W1-T02`: Cycle-free `verifier.VerifyRefutation` + Ed25519-signed `KernelReplayEnvelope` (retaining full Lean bytes) + monotonic `<= 30s` 3-Stage Falsifier (`Stage A/B/C <= 5s`, `Replay >= 15s`) + legacy `v1` live-recovery migration + crash-consistent `04_proof/falsify_warnings.jsonl`.
    - `W1-T03`: Git-tree source-authenticated + Ed25519-signed (`novelty.V4SemanticIndex`) trust-root offline `mathlib-semantic` index (`Xenova/bge-small-en-v1.5` INT8 ONNX in Domain-B `bwrap`), lexical-row-authenticated hybrid RRF (`k = 60`), closed `ar_tools`, CLI & `Makefile`.
    - *Shared files (`internal/novelty/v3_auth.go`, `v3_auth_test.go`, `internal/proof/tool_proxy.go`, `tool_proxy_test.go`, `internal/cli/proof_tools.go`, `proof_tools_test.go`, `Makefile`):* merged cleanly onto `feat/v050-w1-falsifier-semantic` with full fresh L1 & Stage 5 on the exact integrated SHA.
  - **Phase C (Verification & Live `D-118` Gate):** `W1-T04` (Frozen 20-sublemma & 20-query fixtures + isolated paired evaluator `scripts/ar-w1-eval.py` + Stage 5 dual blind review `5A+5B` + Stage 6 live `D-118` Wave 1 exit gate).

---

## `W1-T01` — `0.5.0.dev1` Stamp, Plan Docs & Extended Mathematical IR (`ar.sublemma_ir.v2` + Activation Guard)

- **Worker Family:** `openai` (`openai/gpt-6.3-astra`) in isolated worktree.
- **Depends On:** None (branches from `main @ 3c190c1`).
- **AllowedPaths:**
  - `VERSION`
  - `pyproject.toml`
  - `internal/version/version.txt`
  - `internal/version/version_test.go`
  - `docs/plans/v050/SPEC_AR_V050_W1_FALSIFIER_SEMANTIC.md`
  - `docs/plans/v050/TICKETS_AR_V050_W1_FALSIFIER_SEMANTIC.md`
  - `internal/proof/lean_to_falsify.go`
  - `internal/proof/falsifier.go` (ONLY the `W1-R1-12` `ar.sublemma_ir.v2` activation guard)
  - `internal/proof/falsifier_test.go`
  - `engine/v6/lean_to_falsify.py`
  - `engine/v6/sublemma_falsifier.py` (ONLY the `W1-R1-12` `ar.sublemma_ir.v2` activation guard)
  - `engine/tests/test_sublemma_falsifier.py`
- **Deliverables:**
  1. Stamp `0.5.0.dev1` across `VERSION`, `pyproject.toml`, `internal/version/{version.txt,version_test.go}` and materialize approved hygiene-clean `docs/plans/v050/{SPEC,TICKETS}_AR_V050_W1_FALSIFIER_SEMANTIC.md`.
  2. Implement `ar.sublemma_ir.v2` in exact canonical-JSON lockstep across `internal/proof/lean_to_falsify.go` and `engine/v6/lean_to_falsify.py` per Spec §2.1–§2.4:
     - Byte-identical `ar.sublemma_ir.v1` preservation (`typedDigest = 2d6f5a58...`) PLUS derived runtime helpers `IsDiscrete()`, `IsHardPrunable()`, `EffectiveDomainTags()` (`W1-R2-02`).
     - Distinct `PiVec` (`Fin n → ℝ`, `pi_norm` sup norm) vs `EuclidVec` (`EuclideanSpace ℝ (Fin n)`, `euclid_norm` L2 norm), `Bool`, `Fin k`, `Mat`, constrained `RealFun`/`VecFun`, inline `(h : P)`, dimension inference on `∑ i, ...`, `∀ i, ...`, `∃ i, ...`, active-scope shadowing rejection vs disjoint sibling binder reuse (`W1-R2-03`), deterministic classification, and `witnessTypedV2` (supporting zero-variable `False` `{}` as well as composite JSON rational arrays).
  3. **`W1-R1-12` Safety Guard:** Reject `ar.sublemma_ir.v2` with `inconclusive_unsupported` in BOTH `falsifier.go` and `sublemma_falsifier.py` until `W1-T02` activates kernel replay; add regression test on `∀ i : Fin 2, i = 0 ∨ i = 1`.
  4. Frozen golden canonical IR JSON + SHA-256 tests covering exact `D1`, `D4`, `F5` strings (`W1-R2-03`), `F1`/`F2` derived `v1` helpers, `PiVec` vs `EuclidVec`, nested sums, `Mat`/PSD, `ConvexOn`, `Bool`/`Fin`, and negative controls (`∀ f : ℝ → ℝ, f 1 = 2`, active-scope shadowing, mixed `PiVec`/`EuclidVec`, comments).
- **Completion Gate:** Offline Docker L1 `make verify-ci` EXIT 0 + `verify_public_hygiene.py --check-range 3c190c1..HEAD` 0 violations.

---

## `W1-T02` — `verifier.VerifyRefutation`, Signed Replay Envelopes, 3-Stage `<= 30s` Falsifier & Non-Blocking Warnings

- **Worker Family:** `openai` (`openai/gpt-6.3-astra`) in isolated worktree.
- **Depends On:** `W1-T01`.
- **AllowedPaths:**
  - `internal/novelty/v3_auth.go` (ONLY adding `V4KernelReplay` domain)
  - `internal/novelty/v3_auth_test.go`
  - `internal/v6/verifier/verifier.go`
  - `internal/v6/verifier/verifier_test.go`
  - `internal/v6/verifier/verifier_host_test.go`
  - `internal/proof/schemas.go`
  - `internal/proof/fs_pin.go`
  - `internal/proof/fs_pin_test.go`
  - `internal/proof/logs.go`
  - `internal/proof/logs_test.go`
  - `internal/proof/generation.go`
  - `internal/proof/falsifier.go`
  - `internal/proof/kernel_replay.go` (new)
  - `internal/proof/falsifier_test.go`
  - `internal/proof/host_lean_test.go`
  - `internal/proof/tool_proxy.go`
  - `internal/proof/tool_proxy_test.go`
  - `internal/pipeline/controller.go`
  - `internal/pipeline/proof.go`
  - `internal/pipeline/proof_v4.go`
  - `internal/pipeline/scheduler.go`
  - `internal/pipeline/session.go`
  - `internal/pipeline/worker.go`
  - `internal/pipeline/proof_v4_test.go`
  - `internal/cli/proof_tools.go`
  - `internal/cli/proof_tools_test.go`
  - `engine/v6/sublemma_falsifier.py`
  - `scripts/ar-falsify-num.py` (new)
  - `engine/tests/test_sublemma_falsifier.py`
  - `engine/tests/test_falsify_num_unit.py` (new — pure stdlib, added to `CI_PYTEST_STDLIB_TESTS`)
  - `engine/tests/test_falsify_num_host.py` (new — host `.venv` `numpy`/`scipy`/`cvxpy` + real `bwrap`/`prlimit`, NOT in `CI_PYTEST_STDLIB_TESTS`)
  - `Makefile`
- **Deliverables:**
  1. **Cycle-Free `verifier.VerifyRefutation` & `ExpectedTypeSHA256` (`internal/v6/verifier/verifier.go`):** Implement `RefutationOptions` and `VerifyRefutation` (ZERO import of `internal/proof`, `R2-04`!) reusing `auditor.lean` `helperMode`, fixed minimal `Challenge.lean`, `ScanStaticForbidden`, 3-stage `bwrap --unshare-net` + explicit `prlimit --cpu/--as` + pidfd reaping, `auditor.lean`, `leanchecker`, populating `Receipt.ExpectedTypeSHA256`. Add unit tests asserting effective `bwrap`/`prlimit` argv + host tests on `¬ (∀ n : ℕ, n = 0)` and contradictory-hypothesis/forged-axiom rejection.
  2. **Authenticated `KernelReplayEnvelope`, Schemas & Legacy Recovery Migration (`novelty/v3_auth.go`, `schemas.go`, `fs_pin.go`, `logs.go`, `generation.go`, `proof.go`, `scheduler.go`, `session.go`, `tool_proxy.go`):**
     - Add `novelty.V4KernelReplay` domain (signed by `sweep.ed25519`), `KernelReplayReceipt` (retaining exact `LeanStatement`, `ChallengeSource`, `ExpectedTypeSource`, `SolutionSource`, `Witness`, `VerifierReceipt` with exact byte-equality check against `CanonicalExpectedModule`, rejecting trailing `∨ True` mutations per `W1-R3-04`!), `KernelReplayEnvelope` with `VerifyForScreen(policy, screen)` enforcing exact `KernelReplaySHA256`, `StatementRef`, and `Witness` equality (`W1-R3-01`), `ar.sublemma_screen.v2` (permitting `SolverBackend == ""` on `inconclusive_unsupported`/`inconclusive_translation_mismatch` per `W1-R3-03`, and `{}` witness on zero-var `False`), and `FalsifyWarning` with `EvidenceKind` (`exact_unsat` | `numerical_phase1` | `numerical_violation`, `W1-R2-04`).
     - Reserve `falsify_warnings.jsonl` in `fs_pin.go:293`, `InitProofLogs`, `checkEvidence`, and `.simplify_work`.
     - Implement monotonic `r + 1` re-screen migration in `alignRevisions` & `helperGate.binding`, quarantine of legacy `v1` falsified obstructions in live `absorbObstructions`, idempotent re-append of missing obstructions after step-(3)/(4) crash, and fail-closed `VerifyForScreen` enforcement on live recovery and sealed `>= 0.5.0` runs (`W1-R2-06`, `W1-R2-07`, `W1-R3-01`, `R2-03`).
  3. **Monotonic `<= 30s` 3-Stage Falsifier (`falsifier.go`, `kernel_replay.go`, `sublemma_falsifier.py`, `scripts/ar-falsify-num.py`, `controller.go`, `proof_tools.go`, `worker.go`):**
     - Remove `W1-T01` guard and implement the 100% total routing table (Spec §3.1): strict `<= 5s` per search stage (ZERO explicit-kind 10s exceptions, discrete-only Stage A ALWAYS, immediate `inconclusive_timeout` if replay exhausts `deadline`, immediate `inconclusive_unreplayed`/Stage-inconclusive if `searchDeadline` expired while `deadline` remains per `W1-R3-02`), `15s` replay reserve, cycle-free `Budget.AcquireBatch` around Stage A & `VerifyRefutation` (`R2-04`), and `ToolProxy.Dispatch` `p.stop()` before Lean helper screening.
     - Stage A (`Plausible`): imports `Plausible` + `Mathlib.Data.{Nat,Int}.Notation` (`W1-R2-08`), distinguishes `Found a counter-example!` from elaboration errors, skips to Stage B on absent runtime/elaboration error under `auto`.
     - Stage B (`Z3`/`SymPy`/`finite_grid`): fixed-dim `v2` (`PiVec` sup norm, `EuclidVec` L2 norm, exact PSD via symmetry + ALL `2^n - 1` principal minors `n <= 3`), `H`-unsat check emitting `exact_unsat` warning (`W1-R1-08`, `W1-R2-04`), safe `RLIMIT_CPU` clamp (`W1-R1-07`).
     - Stage C (`scripts/ar-falsify-num.py`): 4 bounded strategies, deterministic `point_scale`, `normalized_hypothesis_residual`, `normalized_margin` formulas (`W1-R3-06`), symmetry-enforced PSD residuals, quantifier-aware `∀ u, ∃ y` inner feasibility (`>= 32` outer samples, `D4` 50/50 recourse → `general_numeric_violation`, `D5` → `0` warnings), strict precedence classifier, `ℚ` rationalization.
     - Single-owner crash-consistent write order in `helperGate.screenOne` (signed envelope → idempotent warnings → screen → obstruction), preserving 2-return `ScreenSubLemma`/`Check`, plus `--include-diagnostics` in `cmdSublemmaFalsify` and read-only warning surfacing in `worker.go`.
  4. **Tests:** Offline unit tests (`make verify-ci`) covering every row of the total routing table (asserting `Validate()` + canonical round-trip on EVERY screen including `SolverBackend == ""` per `W1-R3-03`), fake-clock tests across BOTH `searchDeadline` and `deadline` (`W1-R3-02`), zero-var `False`, `exact_unsat` tiny-infeasibility `x ≤ -1/1000000`, `D4` 50/50 recourse & `D5` true recourse, actual computed `point_scale`/`normalized_hypothesis_residual`/`normalized_margin` at scales `1` and `10^4` (`W1-R3-06`), trailing-`∨ True` expected-module tamper rejection (`W1-R3-04`), BOTH unsigned fabricated AND genuinely signed-but-mismatched (`StatementRef`/`Witness`) replay receipt rejection on recovery (`W1-R3-01`), legacy `v1` interrupted-run migration to `r+1` (`W1-R2-07`), crash-boundary dedup & step-(3)/(4) obstruction re-append, no-warning control recovery parity, 3-slot `Budget` concurrency during replay; PLUS real host `-tags=host_lean` tests proving exact `F1` succeeds via Stage A (`"plausible"`) without Stage B fallback (`W1-R2-08`), `PiVec` vs `EuclidVec` Lean parity, and real `VerifyRefutation` + `leanchecker`!
- **Completion Gate:** Offline Docker L1 `make verify-ci` EXIT 0 + host `-tags=host_lean -race ./internal/novelty ./internal/v6/verifier ./internal/proof ./internal/pipeline ./internal/cli` PASS + host `pytest engine/tests/test_sublemma_falsifier.py engine/tests/test_falsify_num_unit.py engine/tests/test_falsify_num_host.py` PASS.

---

## `W1-T03` — Source-Authenticated & Signed Trust-Root Offline Semantic Mathlib4 Index (`mathlib-semantic`)

- **Worker Family:** `deepseek` (`opencode-go/deepseek-v4.1-flash`) in isolated worktree.
- **Depends On:** `W1-T01`.
- **Host Prerequisite (Executed by Team Lead BEFORE `W1-T03` host gate, outside offline L1 — `W1-R1-17`):** Install `onnxruntime==1.32.0` + `tokenizers==0.23.3` into host `~/projects/autoresearcher/.venv` and run `--provision-model` once.
- **AllowedPaths:**
  - `internal/novelty/v3_auth.go` (ONLY adding `V4SemanticIndex` domain)
  - `internal/novelty/v3_auth_test.go`
  - `internal/proof/local_loogle.go` (`ErrLoogleSyntaxIneligible` sentinel + git-tree-authenticated `ReadPinnedDeclarations`)
  - `internal/proof/local_loogle_test.go`
  - `internal/proof/semantic_mathlib.go` (new)
  - `internal/proof/semantic_mathlib_test.go` (new)
  - `internal/proof/semantic_mathlib_host_test.go` (new)
  - `internal/proof/tool_proxy.go`
  - `internal/proof/tool_proxy_test.go`
  - `internal/cli/cli.go`
  - `internal/cli/proof_tools.go`
  - `internal/cli/proof_tools_test.go`
  - `scripts/ar-proof-runner.py`
  - `engine/v6/semantic_mathlib.py` (new)
  - `engine/tests/test_semantic_mathlib_unit.py` (new — pure stdlib, added to `CI_PYTEST_STDLIB_TESTS`)
  - `engine/tests/test_semantic_mathlib_host.py` (new — host `.venv` `onnxruntime`/`tokenizers` + real `bwrap --unshare-net`, NOT in `CI_PYTEST_STDLIB_TESTS`)
  - `engine/tests/test_proof_runner.py`
  - `Makefile`
- **Deliverables:**
  1. **Cryptographic Trust Domain (`internal/novelty/v3_auth.go`):** Add `V4SemanticIndex` (signed by `sweep.ed25519`) + positive/negative/cross-domain tests.
  2. **Git-Tree Source Authentication & Signed Build (`local_loogle.go`, `semantic_mathlib.go`, `semantic_mathlib.py`):**
     - `ReadPinnedDeclarations(ctx, leanRoot)` verifies `manifestPin`, verifies `git rev-parse --verify <rev>^{commit} == <rev>`, rejects ANY dirty/untracked `Mathlib/` working-tree file via `git status --porcelain --untracked-files=all -- Mathlib` before & after, and extracts `Mathlib/**/*.lean` blobs directly from pinned git commit tree objects (`ls-tree` + `cat-file --batch` + blob SHA verification) + `prelude_sha256` (`W1-R2-09`, `R2-05`).
     - Pin `Xenova/bge-small-en-v1.5 @ ea104d...` sizes/SHA-256s/canonical manifest; implement HTTPS-only `--provision-model` with `0600` temp file + exact SHA verification before atomic rename; implement strictly offline single-thread deterministic `--build` in Domain-B `runDomain` sealing immutable SQLite (including authenticated FTS5 `declarations`) + external Ed25519-signed `.receipt.json` (`SemanticIndexEnvelope` binding `sqlite_sha256` AND `loogle_sqlite_sha256` per `W1-R3-05`).
  3. **Tamper-Proof Query, Full Lexical Inventory Authentication & `ar_tools`:**
     - Verify `.receipt.json` Ed25519 signature against `clearance-policy.json`, verify ONNX model SHA-256s, verify `sqlite_sha256 == Receipt.SQLiteSHA256` (full cache key + post-query `checkFile`), execute `semantic_mathlib.py query` in Domain-B `runDomain` (`--unshare-net`, `prlimit --cpu=10:10 --as=2147483648:2147483648`). Package-internal `semanticQueryFunc` only (never CLI/JSON overridable).
     - Hybrid RRF (`k = 60`): verify `sha256(<manifest-sha>.sqlite) == Receipt.LoogleSQLiteSHA256` BEFORE querying lexical DB or accepting `0`-hit fallback (`W1-R3-05`), AND cross-check EVERY returned `LoogleHit(name, module, signature, line)` against the signed semantic SQLite `entries` table; dense-only fallback ONLY on authenticated `0` hits or `ErrLoogleSyntaxIneligible`; ALL integrity/tamper errors FAIL CLOSED!
     - Register `"mathlib-semantic"` in `ToolProxy.Dispatch` (`ErrInvalid` on unknown/malformed args, `query <= 1024B`, `limit 1..50`, `hybrid bool`), update `scripts/ar-proof-runner.py` & `test_proof_runner.py`, add CLI `autoresearcher mathlib-semantic`, add `build-mathlib-semantic` + `verify-ci-cover` `-timeout=20m` in `Makefile`.
  4. **Security & Tamper Tests:**
     - Offline `make verify-ci`: coordinated SQLite entry + `metadata.vectors_sha256` replacement → REJECTED by Ed25519 `.receipt.json`; unchanged-HEAD Mathlib working-tree edit → REJECTED at build time (`W1-R2-09`, `R2-05`); metadata-preserving lexical-row replacement in `loogle-local` DB (BOTH fabricated-row AND deleted-final-match zero-hit cases, `W1-R3-05`!) → REJECTED in hybrid mode; cold-cache & warm-cache tamper detection; stale `manifest_sha256`/`mathlib_rev`/`embed_model_sha256` → REJECTED; symlink/hardlink/mode `0644` → REJECTED; unknown `ar_tools` args → `ErrInvalid`.
     - Host `host_lean` + `test_semantic_mathlib_host.py`: real `onnxruntime` INT8 inside real `bwrap --unshare-net`!
- **Completion Gate:** Offline Docker L1 `make verify-ci` EXIT 0 + host `-tags=host_lean -race ./internal/novelty ./internal/proof ./internal/cli` PASS + host `pytest engine/tests/test_semantic_mathlib_unit.py engine/tests/test_semantic_mathlib_host.py engine/tests/test_proof_runner.py` PASS.

---

## `W1-T04` — Frozen Evaluation Fixtures, Isolated Paired Evaluator, Stage 5 Dual Blind Review & Stage 6 Live `D-118` Gate

- **Owner:** Team Lead + cross-family blind reviewers (`5A` + `5B`, strictly `openai/gpt-6.3-astra` & `opencode-go/deepseek-v4.1-flash`, zero `neon-worker`/`deepseek-v4-pro`).
- **Depends On:** `W1-T02` and `W1-T03` cleanly integrated onto `feat/v050-w1-falsifier-semantic` with green integrated L1.
- **AllowedPaths:**
  - `docs/plans/v050/fixtures/w1_falsifier_20.json` (new)
  - `docs/plans/v050/fixtures/w1_semantic_queries_20.json` (new)
  - `scripts/ar-w1-eval.py` (new)
- **Deliverables:**
  1. Freeze `w1_falsifier_20.json` (exact `6 T + 5 F + 5 D + 4 U = 20` items per Spec §5.1, with `D4` 50/50 recourse → `general_numeric_violation` and `D5` true recourse → `0` warnings) and `w1_semantic_queries_20.json` (20 queries with every `relevant_decls` entry verified verbatim against pinned `c58b47ad...` index BEFORE freezing).
  2. Implement `scripts/ar-w1-eval.py` running strict isolated `v0.4.0 @ fe4f429` (ephemeral worktree + `fe4f429` Go binary + `fe4f429` Python sources + isolated real `.venv` + `15s` CLI flags, `W1-R2-10`) vs candidate `v0.5.0-w1` (`30s` `--include-diagnostics`), recording all binary/script/fixture SHA-256s, retaining all per-statement normalized outputs, per-query top-10 ranked lists, warning/restart recovery evidence, AND full `KernelReplayReceipt` JSONs with independent exact-byte `CanonicalExpectedModule` check, hash recomputation, and `StatementRef`/`Witness`/`KernelReplaySHA256` association check (`W1-R3-01`, `W1-R3-04`, `R2-06`).
  3. Complete Stage 5 dual blind review (`5A` + `5B` cross-family) on exact integrated `0.5.0.dev1` SHA → unanimous `APPROVE` (`0 P0`, `0 P1`).
  4. Execute full Stage 6 Live `D-118` Wave 1 Exit Gate:
     - Build full 219,712-row source-authenticated & Ed25519-signed semantic Mathlib4 index.
     - Run idempotent `autoresearcher trust-init --dir ~/.local/state/autoresearcher/trust` (6/6 keys byte-for-byte unchanged, installed `ar-proof-runner.py` exposes `mathlib-semantic`).
     - Run `scripts/ar-w1-eval.py` → all numeric thresholds pass (`inconclusive_unsupported <= 25%`, `>= 2` kernel-replayed `HARD_PRUNE` independently verified from source bytes, `>= 1` non-pruning `SOFT_WARNING`, `D5` `0` warnings, `0` false `HARD_PRUNE` on `6/6` Group T; `Hit@10 >= 0.80` hybrid, `Hit@10 >= 0.70` dense, `macro_recall@10` logged, all tamper/source-sub/offline tests PASS).
     - Run offline Docker L1 `make verify-ci` (with `AR_PRIVATE_HYGIENE_HASHES` & `.lake` mask), host `-tags=host_lean -race`, host `pytest --require-complete`, `5/5` historical archival replay (`BTN-STD-1`, `Quasar-GD`, `bsu-t1`, `bsu-t2`, `moonshot-tuza-1981`, 0 mutated files), and outgoing range hygiene `3c190c1..HEAD` (`0` violations).
     - Write `~/.local/state/autoresearcher/v050-w1-acceptance/ACCEPTANCE_MANIFEST.json`, fast-forward local `main`, report Wave 1 milestone, and immediately advance to Wave 2!
