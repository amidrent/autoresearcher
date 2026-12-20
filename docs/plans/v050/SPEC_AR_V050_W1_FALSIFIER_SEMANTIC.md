# Autoresearcher `v0.5.0` Wave 1 — Sound 3-Stage Falsifier & Trust-Root Semantic Mathlib4 Specification (Revision 4)

- **Status:** Stage 2 Revision 4 — Hard 3-Round Stage 3 Complete (all `W1-R3-01..W1-R3-06` and DeepSeek R3 P2 notes closed)
- **Target Release:** `v0.5.0` Wave 1 (development stamp `0.5.0.dev1` on `feat/v050-w1-falsifier-semantic`)
- **Base Commit (`main`):** `3c190c1dc9da79a4adf648d0d707838fcefb1447` (`v0.4.1`)
- **Paired Historical Baseline Commit (`D-147` §4 Wave 1):** `fe4f429a8fc025f4545b367d0ce6bb10167dad10` (`v0.4.0`)
- **Governing Brief & Locked Owner Decisions (`D-147` + 2026-12-20 Owner Decisions):**
  1. **Replay Refutation Theorem (`W1-R1-02`, Locked):** Amend `D-147` Q5 replay obligation to the logically sound refutation theorem **`¬ (<exact original Lean statement>)`** proved by exhibiting a concrete feasible witness `x₀`. Both counterexamples (`∀ n : ℕ, n = 0` and contradictory hypotheses) are mandatory regression tests.
  2. **Strict Aggregate `<= 30s` Budget (`F-03`, Locked):** Single monotonic `<= 30s` total wall-clock cap inclusive of Stage A + Stage B + Stage C + Mandatory Lean 4 Kernel Replay. Every stage obeys strict caps with **ZERO explicit-kind exceptions** (`W1-R2-01`, `R2-01`): `Stage A <= 5s` (discrete-only, `0s` for non-discrete), `Stage B <= 5s`, `Stage C <= 5s` (total search `<= 15s`), guaranteeing **`>= 15s` reserved for Lean + `leanchecker` replay** inside the `30s` cap (unused search seconds flow directly into replay).
  3. **Semantic Retrieval Metric (`W1-R1-16` / `F-11`, Locked):** Target **`Hit@10 >= 0.80`** (`>= 16/20` queries having `|relevant_decls ∩ top10| >= 1`) in default `hybrid=true`, with mandatory **`Hit@10 >= 0.70`** (`>= 14/20`) sanity floor in pure dense `hybrid=false`, plus transparent `macro_recall@10 = mean(|relevant_decls ∩ top10| / min(10, |relevant_decls|))` logging.
- **Version Policy:** `W1-T01` stamps `0.5.0.dev1` across `VERSION`, `pyproject.toml`, and `internal/version/{version.txt,version_test.go}`, and materializes hygiene-clean `docs/plans/v050/{SPEC,TICKETS}_AR_V050_W1_FALSIFIER_SEMANTIC.md`. Final `0.5.0` release stamp waits until Wave 3 completion.

---

## 1. Goals, Non-Goals & Core Invariants

### Goals
1. **Extended Mathematical IR (`W1-T01`):** Extend `internal/proof/lean_to_falsify.go` and `engine/v6/lean_to_falsify.py` in canonical-JSON lockstep to `ar.sublemma_ir.v2` (`Bool`, `Fin k`, distinct `PiVec` sup-norm vs `EuclidVec` L2-norm vectors, `Mat`, constrained `RealFun`/`VecFun`, inline hypotheses, inferred `fin_sum`/`fin_forall`/`fin_exists`, disjoint sibling binder reuse, exact classification), preserving `ar.sublemma_ir.v1` bytes **100% unchanged** (with derived runtime helpers `IsDiscrete()` / `IsHardPrunable()`) AND gating `ar.sublemma_ir.v2` safely off in legacy falsifiers until `W1-T02` activates mandatory kernel replay (`W1-R1-12`).
2. **Sound 3-Stage Falsifier + `verifier.VerifyRefutation` + Signed Replay Envelopes + Non-Blocking Warnings (`W1-T02`):**
   - Implement cycle-free **`verifier.VerifyRefutation`** (`internal/v6/verifier/verifier.go`) reusing `auditor.lean` `helperMode` (`V6Expected` + `V6ExpectedSource` + `Solution.Vault.ar_refute_<sha8>.refutation`), `ScanStaticForbidden`, 3-stage `bwrap --unshare-net` + explicit `prlimit --cpu/--as` + PID-namespace reaping, `leanchecker`, and recording `ExpectedTypeSHA256` directly in `verifier.Receipt`. `internal/proof/kernel_replay.go` acquires `proof.Budget.AcquireBatch(ctx)` around the call (zero import cycle, `R2-04`).
   - Persist controller-signed **`KernelReplayEnvelope`** (`ar.kernel_replay_envelope.v1`, signed via `novelty.V4KernelReplay` using `sweep.ed25519`) under `04_proof/replay_receipts/<kernel_replay_sha256>.json` containing the full `ExpectedType`, `Source`, and `Challenge` Lean texts + `VerifierReceipt` so EVERY hash and theorem identity is cryptographically authenticated AND independently recomputable (`W1-R2-06`, `R2-06`).
   - Enforce archival vs live separation (`ar.sublemma_screen.v1` read-only archival vs `ar.sublemma_screen.v2` live) with monotonic revision-advancing (`r + 1`) recovery migration and quarantine of legacy `v1` falsified obstructions (`W1-R2-07`, `R2-03`).
   - Enforce monotonic `<= 30s` total cascade (`Stage A <= 5s`, `Stage B <= 5s`, `Stage C <= 5s`, `Replay >= 15s`) with a 100% total routing table (`W1-R2-01`, `R2-01`, `R2-02`), exact all-principal-minors PSD, quantifier-aware recourse, `EvidenceKind`-typed `FalsifyWarning` (`exact_unsat` | `numerical_phase1` | `numerical_violation`, `W1-R2-04`), and crash-consistent single-owner persistence in `04_proof/falsify_warnings.jsonl`.
3. **Source-Authenticated & Signed Trust-Root Offline Semantic Mathlib4 (`W1-T03`):** Provision pinned `Xenova/bge-small-en-v1.5` @ `ea104dacec62c0de699686887e3f920caeb4f3e3` INT8 ONNX model; extract Mathlib declarations strictly from verified git commit tree objects `<pin.rev>` while rejecting any dirty working-tree modifications (`W1-R2-09`, `R2-05`); build single-threaded deterministic SQLite index sealed by external Ed25519-signed `.receipt.json` (`novelty.V4SemanticIndex`); serve strictly offline in Domain-B `bwrap --unshare-net`; and authenticate EVERY hybrid `LoogleLocal` hit against the signed semantic index entries (`W1-R2-09`).
4. **Isolated Reproducible Wave 1 `D-118` Exit Gate (`W1-T04`):** Freeze exact 20-sublemma (`w1_falsifier_20.json`) and 20-query (`w1_semantic_queries_20.json`) fixtures, run `scripts/ar-w1-eval.py` comparing isolated `v0.4.0 @ fe4f429` (own worktree + Python sources + `.venv` + `15s` CLI flags, `W1-R2-10`) vs `v0.5.0-w1`, verify every retained replay receipt from source bytes, refresh installed trust-root runners cleanly without key rotation, and verify all offline, host-Lean, archival-replay, and public-hygiene gates.

### Non-Goals
- `Pre-Lean Proof Critic`, Colab `Goedel-Prover-V2` / `ColabCUController`, `ProofProvenance` v2 → **Wave 2**.
- `Stage 4.5` pass-2 relaxation, `ar-aro-bench.py`, `export-docx`, Studio v2 UI projection → **Wave 3**.
- Modifying `verification/lean/lake-manifest.json`.

---

## 2. Extended Mathematical IR Contract (`W1-T01`)

### 2.1 Dual-Schema Compatibility, Wire Format & Derived `v1` Helpers (`W1-R1-06`, `W1-R2-02`)
Both `internal/proof/lean_to_falsify.go` and `engine/v6/lean_to_falsify.py` MUST produce byte-identical canonical JSON (`novelty.Canonical` / `json.dumps(..., sort_keys=True, ensure_ascii=False, separators=(",", ":"))`) and identical SHA-256 digests on every accepted statement.

- **`ar.sublemma_ir.v1` (Byte-Identical Scalar Path):** Any closed proposition expressible strictly in the `v1` scalar grammar (`ℝ`/`ℤ`/`ℕ`, scalar arithmetic, `abs`, `sqrt`, `min`, `max`, boolean connectives, pure outer `∀`, zero-variable `True`/`False`) MUST emit `schema_version: "ar.sublemma_ir.v1"` with all `v2`-only fields omitted via `,omitzero` (preserving `typedDigest = 2d6f5a58c8b84a96c1005b66b928760d026c4eab0a96b8bd7921a0157c5d87c5` and `TestExactModelBinding`).
- **Derived Runtime Classification Helpers for `v1` & `v2` (`W1-R2-02`):** Without modifying serialized `v1` JSON bytes, both Go and Python expose identical derived classification methods on `SubLemmaIR`:
  - `ir.IsDiscrete() bool`: for `v2`, returns `slices.Contains(ir.DomainTags, "discrete")`; for `v1`, returns `true` iff `len(ir.Variables) > 0`, EVERY variable has `Sort ∈ {"Nat","Int"}`, and NO term in `Assumptions` or `Conclusion` has `Sort == "Real"` or `Op == "sqrt"`. (Thus `F1: ∀ n : ℕ, n > 2 → n * n < 2 * n + 3` remains byte-identical `v1` AND `ir.IsDiscrete() == true`!)
  - `ir.IsHardPrunable() bool`: for `v2`, returns `ir.HardPrunable != nil && *ir.HardPrunable`; for `v1`, ALWAYS returns `true`! (Thus `F2: ∀ n : ℕ, n = 0` and `False` both have `ir.IsHardPrunable() == true`!)
  - `ir.EffectiveDomainTags() []string`: for `v2`, returns `ir.DomainTags`; for `v1`, returns `["discrete"]` if `ir.IsDiscrete()` else `nil`.
- **`ar.sublemma_ir.v2` Struct:**
  ```go
  const (
      SubLemmaIRSchema   = "ar.sublemma_ir.v1"
      SubLemmaIRSchemaV2 = "ar.sublemma_ir.v2"
  )

  type IRVariable struct {
      Name string `json:"name"`
      // Closed enum: "Real"|"Int"|"Nat"|"Bool"|"Fin"|"PiVec"|"EuclidVec"|"Mat"|"RealFun"|"VecFun"
      Sort string `json:"sort"`
      DimM string `json:"dim_m,omitzero"` // Fin k -> "k"; PiVec/EuclidVec/VecFun -> "n"; Mat -> "m"
      DimN string `json:"dim_n,omitzero"` // Mat -> "n"
  }

  type SubLemmaIR struct {
      SchemaVersion   string       `json:"schema_version"`
      Variables       []IRVariable `json:"variables"`
      Assumptions     []*IRTerm    `json:"assumptions"`
      Conclusion      *IRTerm      `json:"conclusion"`
      Dimensions      []string     `json:"dimensions,omitzero"`
      QuantifierClass string       `json:"quantifier_class,omitzero"`
      HardPrunable    *bool        `json:"hard_prunable,omitzero"`
      DomainTags      []string     `json:"domain_tags,omitzero"`
  }
  ```

### 2.2 Closed Extended Grammar, Norm Distinction & Scoped Binders (`W1-R1-06`, `W1-R2-03`, `R2-07`)
- **Input Limits & Scoping Rules (`W1-R2-03`):** `<= 16384` UTF-8 bytes, `<= 1024` tokens, nesting depth `<= 64`, `<= 24` outer variables and `<= 16` simultaneously active scoped binders; comments (`--`, `/-`) rejected fail-closed.
  - **Active-Scope Shadowing vs Disjoint Sibling Reuse:** Re-binding a name that is currently active in an enclosing outer or inner scope is **REJECTED fail-closed** (`ErrUnsupportedStatement`). Re-using a local index name in **disjoint sibling scopes** after the earlier scoped binder has closed (e.g. `(∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → (∑ i, (x i) ^ 2) ≥ 1 / 2`) IS **explicitly ALLOWED**, because scoped binders pop off the lexical scope stack when their body finishes and never enter top-level `Variables`!
- **Distinct Normed Vector Types (`W1-R1-06`):**
  - `Fin <n> → ℝ` → `Sort: "PiVec", DimM: "<n>"`; `‖x‖` / `norm x` lowers to `pi_norm` (`max_{i < n} |x i|`).
  - `EuclideanSpace ℝ (Fin <n>)` → `Sort: "EuclidVec", DimM: "<n>"`; `‖x‖` / `norm x` lowers to `euclid_norm` (`Real.sqrt (∑ i : Fin n, (x i) ^ 2)`).
  - Mixing `PiVec` and `EuclidVec` without element indexing (`x i`) is rejected as a sort conflict.
- **Supported Binders & Inline Hypotheses:** `ℝ`/`Real`, `ℤ`/`Int`, `ℕ`/`Nat`, `Bool`, `Fin <k>` (`1..16` or bound `Nat`), `Fin <n> → ℝ` (`PiVec`), `EuclideanSpace ℝ (Fin <n>)` (`EuclidVec`), `Matrix (Fin <m>) (Fin <n>) ℝ` (`Mat`, `1..8` or bound `Nat`), constrained `ℝ → ℝ` (`RealFun`) / `(Fin <n> → ℝ) → ℝ` (`VecFun`) ONLY when referenced by `convex_on`/`concave_on`/`is_linear_map` (unconstrained `∀ f : ℝ → ℝ, f 1 = 2` rejected!), plus inline hypothesis binders `(h : <Prop>)` desugared left-to-right into `Assumptions`.
- **Canonical Term Shapes & Dimension Inference (`W1-R2-03`, `R2-07`):**
  - Indexing/algebra/predicates: `vec_get`, `mat_get`, `fun_apply`, `v_add`, `v_sub`, `v_smul`, `m_add`, `m_sub`, `m_smul`, `transpose`, `mul_vec`, `mat_mul`, `trace`, `dot`, `pi_norm`, `euclid_norm`, `pos_semidef`, `pos_def`, `is_symmetric`, `convex_on`, `concave_on`, `is_linear_map`, canonical sets `set_univ`, `set_icc`, `set_ici`, `set_comp` (`Value: "<var>:<sort>[:<dim>]"`).
  - **Bounded Index Quantifiers & Sums with Identical Dimension Inference:**
    - `fin_sum`: `∑ i : Fin <n>, <body>` OR `∑ i, <body>`
    - `fin_forall`: `∀ i : Fin <n>, <Prop>` OR `∀ i, <Prop>` (or `∀ (i : Fin <n>), <Prop>`)
    - `fin_exists`: `∃ i : Fin <n>, <Prop>` OR `∃ i, <Prop>` (or `∃ (i : Fin <n>), <Prop>`)
    - **Unambiguous Dimension Inference Rule:** When the type annotation `: Fin <n>` is omitted on `∑ i, ...`, `∀ i, ...`, or `∃ i, ...`, the parser inspects the unique `Fin <n>` index dimension required by vector/matrix indexing of `i` in the body (or the unique vector/square-matrix dimension in active scope if only one exists). If `0` or `>= 2` conflicting dimensions are inferred → fail closed (`ErrUnsupportedStatement`). The canonical `Value` ALWAYS records the fully resolved `"<i_name>:Fin:<n>"`!
  - Continuous/discrete existential: `exists` (`∃ (y : <Sort>), <Prop>` or `∃ y : <Sort>, <Prop>`, `Value: "<y_name>:<sort>[:<dim_m>[:<dim_n>]]"`).

### 2.3 Deterministic Classification Algorithm (`F-12`)
For every `ar.sublemma_ir.v2` IR:
1. **`Dimensions`:** Distinct outer `Nat` variable names appearing in any `DimM`/`DimN`, ordered by first appearance in `Variables`.
2. **`QuantifierClass`:** `"exists"` if `len(Variables) == 0` and conclusion op is `exists`/`fin_exists`; else `"forall_exists"` if any `exists`/`fin_exists` appears anywhere in the formula; else `"bounded_forall"` if any `fin_forall` appears; else `"universal"`.
3. **`DomainTags`:** Sorted unique subset of `{"convex","discrete","matrix","polyhedral","psd","recourse","soc","vector"}`: `"discrete"` iff `len(Variables) > 0`, all outer & scoped vars in `{"Nat","Int","Bool","Fin"}`, no `Real` sort or `sqrt`/`pi_norm`/`euclid_norm`; `"vector"` on `PiVec`/`EuclidVec`; `"matrix"` on `Mat`/matrix ops; `"psd"` on `pos_semidef`/`pos_def`; `"soc"` on comparison of `euclid_norm` (or `sqrt(fin_sum(x^2))`) vs scalar; `"convex"` on `convex_on`/`concave_on`/`is_linear_map`; `"polyhedral"` on `fin_forall` linear vector inequalities, `fin_sum` vector constraints, or `mul_vec` inequalities; `"recourse"` iff `QuantifierClass == "forall_exists"`.
4. **`HardPrunable`:** `true` iff `QuantifierClass ∈ {"universal","bounded_forall"}`, no `RealFun`/`VecFun` vars, no `convex_on`/`concave_on`/`is_linear_map`, every literal `PiVec`/`EuclidVec` dim `<= 8`, every literal `Mat` dim `<= 4`, and every symbolic dim in `Dimensions` is an outer `Nat` variable in `Variables`. Otherwise `false`.

### 2.4 Canonical Composite Witness Wire Encoding & `W1-T01` Safety Guard (`W1-R1-12`, `W1-R1-13`, `W1-R2-02`)
- **Exact Key Equality (`witnessTypedV2`):** `len(w) == len(ir.Variables)` (including `0 == 0` for zero-variable propositions like `False` — `W1-R2-02`!), every key `v.Name ∈ w` matches its exact typed encoding:
  - `Real`: canonical reduced rational `^-?[0-9]{1,256}(/[1-9][0-9]{0,255})?$` (decimal literals normalized to exact fractions).
  - `Int`: `^-?[0-9]{1,256}$`; `Nat`: `^(0|[1-9][0-9]{0,255})$`; `Bool`: `"true"|"false"`.
  - `Fin <k>`: integer `0 <= val < resolved_k` (`1 <= resolved_k <= 16`).
  - `PiVec` / `EuclidVec` (dim `1..16`): compact JSON array string of `n` canonical `Real` rationals (`["1/2","-3","0"]`).
  - `Mat` (`m × n`, `1..8`): compact row-major JSON 2D array string of `m × n` canonical `Real` rationals (`[["1","0"],["0","2"]]`).
  - `RealFun` / `VecFun`: NEVER valid in `Witness`; allowed ONLY in `FalsifyWarning.CandidatePoint` (`^fn:[a-z0-9_.,:=()+\-*/^ ]{1,96}$`).
- **`W1-T01` Activation Guard (`W1-R1-12`):** `W1-T01` guards BOTH `internal/proof/falsifier.go` and `engine/v6/sublemma_falsifier.py` so any `ar.sublemma_ir.v2` IR returns `inconclusive_unsupported` until `W1-T02` lands `witnessTypedV2` + mandatory kernel replay.

---

## 3. Unified 3-Stage Falsifier, `verifier.VerifyRefutation` & Non-Blocking Warnings (`W1-T02`)

### 3.1 Monotonic `<= 30s` Budget & 100% Total Routing Table (`F-03`, `W1-R2-01`, `R2-01`, `R2-02`)
- **Single Monotonic Deadline:** `maxSolverTime = 30 * time.Second` (`internal/proof/falsifier.go:26`, `internal/cli/proof_tools.go:63-71`: default `30s`, valid `(0, 30s]`). `deadline = start.Add(f.Timeout)`.
- **Strict Sub-Caps (ZERO Explicit-Kind Exceptions!):**
  - `searchDeadline = start.Add(min(15*time.Second, f.Timeout/2))` (for `f.Timeout == 30s`, `searchDeadline` is `start + 15s`, guaranteeing **`>= 15s` reserved for Lean + `leanchecker` replay**!).
  - **Stage A (`Plausible`):** `capA = min(5s, time.Until(searchDeadline))` — discrete-only (`ir.IsDiscrete() == true` ALWAYS; `0s` for non-discrete even under `Kind == "plausible"`!).
  - **Stage B (`Z3` / `SymPy` / `finite_grid`):** `capB = min(5s, time.Until(searchDeadline))`. Domain-B launcher sets `prlimit --cpu=6:6 --as=2147483648:2147483648`; `sublemma_falsifier.py` clamps `RLIMIT_CPU` soft limit to `min(inherited_hard, ceil(timeout))` and NEVER attempts to raise hard limit.
  - **Stage C (`numpy` / `scipy` / `cvxpy`):** `capC = min(5s, time.Until(searchDeadline))`. Domain-B launcher sets `prlimit --cpu=6:6 --as=2147483648:2147483648`.
  - **Kernel Replay (`verifier.VerifyRefutation`):** Receives `time.Until(deadline)` (with `f.Timeout == 30s` and `searchDeadline = start + 15s`, reserving `15s` minus Go/sandbox scheduling overhead for Lean + `leanchecker`, and up to `~29.5s` on fast witnesses!).
  - **Deadline & Search-Window Exhaustion Rules (`W1-R2-01`, `W1-R3-02`):**
    1. Whenever `time.Until(deadline) <= 0` (including when an early-stage kernel replay consumes the aggregate `deadline`), the cascade terminates IMMEDIATELY with `Verdict: "inconclusive_timeout"` — NEVER starts another stage past `deadline`.
    2. Whenever `time.Until(searchDeadline) <= 0` while `time.Until(deadline) > 0` (e.g., Stage A found a candidate at `t=4s` and kernel replay failed cleanly at `t=17s`), NO further search stage may start: if a candidate witness failed replay, terminate IMMEDIATELY with `Verdict: "inconclusive_unreplayed"` and that candidate stage's `SolverBackend`; otherwise terminate with the completed stage's inconclusive verdict (`inconclusive_timeout` / `inconclusive_unknown` / `inconclusive_error`) and its `SolverBackend`.
    3. If parent `ctx` is canceled before `deadline`, return `ctx.Err()` immediately.

#### Exhaustive Total Routing Table (`R2-02`, `W1-R2-01`)
Every invocation emits **exactly ONE `SubLemmaScreenRecord` (`schema_version: "ar.sublemma_screen.v2"`)**:

| `s.Kind` | Allowed Stages | Outcome / Condition | Final `Verdict` | `SolverBackend` | `FalsifyWarning`? |
|---|---|---|---|---|---|
| any | Translate | `ErrUnsupportedStatement` | `inconclusive_unsupported` | `""` | No |
| any | Translate | `ErrTranslationMismatch` (incl. `unsupported_abstract`) | `inconclusive_translation_mismatch` | `""` | No |
| `plausible` | A only | `!ir.IsDiscrete()` | `inconclusive_unsupported` (0s) | `""` | No |
| `plausible` | A only | Lean runtime absent / elaboration error | `inconclusive_error` | `"plausible"` | No |
| `plausible` | A only | candidate & `ir.IsHardPrunable()` & replay PASS | `falsified` | `"plausible"` | No |
| `plausible` | A only | candidate & `ir.IsHardPrunable()` & replay timeout | `inconclusive_timeout` | `"plausible"` | No |
| `plausible` | A only | candidate & (`!ir.IsHardPrunable()` or replay FAIL) | `inconclusive_unreplayed` | `"plausible"` | No |
| `plausible` | A only | no counterexample / search timeout | `inconclusive_unknown` / `inconclusive_timeout` | `"plausible"` | No |
| `smt2_structured` / `sympy` / `finite_grid` | B only (NEVER C) | exact `unsat`/SymPy `false` + `H` feasible, or `finite_grid` feasible > 0 & 0 violations | `survived` | matching B (`"z3"`/`"sympy"`/`"finite_grid"`) | No |
| `smt2_structured` / `sympy` | B only | `H ∧ ¬C` unsat AND `H` unsat (`W1-R1-08`) | `inconclusive_empty_domain` | matching B | Yes (`infeasible_hypotheses`, `evidence_kind: "exact_unsat"`) |
| `finite_grid` | B only | `EvaluatedFeasiblePoints == 0` | `inconclusive_empty_domain` | `"finite_grid"` | No |
| `smt2_structured` / `sympy` / `finite_grid` | B only | candidate + pre-filter pass & `ir.IsHardPrunable()` & replay PASS | `falsified` | matching B | No |
| `smt2_structured` / `sympy` / `finite_grid` | B only | candidate & (`!ir.IsHardPrunable()`, pre-filter FAIL, or replay FAIL) | `inconclusive_unreplayed` | matching B | No |
| `smt2_structured` / `sympy` / `finite_grid` | B only | solver timeout / replay timeout | `inconclusive_timeout` | matching B | No |
| `smt2_structured` / `sympy` / `finite_grid` | B only | v2 construct not exactly lowered / solver unknown / solver error | `inconclusive_unknown` / `inconclusive_error` | matching B | No |
| `numeric` | C only (NEVER A/B) | rationalized candidate + pre-filter & `ir.IsHardPrunable()` & replay PASS | `falsified` | `"numeric"` | No |
| `numeric` | C only | Phase-I infeasible (`0` feasible + min norm residual `> 1e-3`) | `inconclusive_empty_domain` | `"numeric"` | Yes (`infeasible_hypotheses`, `evidence_kind: "numerical_phase1"`) |
| `numeric` | C only | violation (`margin > 1e-3`, `r_norm < 1e-9`) & (`!ir.IsHardPrunable()`, rationalization FAIL, exact pre-filter FAIL, or replay FAIL/timeout) | `inconclusive_unreplayed` (or `inconclusive_timeout` if replay hit deadline) | `"numeric"` | Yes (`boundary_only_failure` / `direction_inverted` / `general_numeric_violation`, `evidence_kind: "numerical_violation"`) |
| `numeric` | C only | 0 violations / solver inconclusive / timeout / error | `inconclusive_unknown` / `inconclusive_timeout` / `inconclusive_error` | `"numeric"` | No |
| `auto` | A (iff `ir.IsDiscrete()`) → B → C | Stage A candidate & `ir.IsHardPrunable()` & replay PASS | `falsified` | `"plausible"` | No |
| `auto` | A → B → C | Stage A runtime absent / elaboration error / no counterexample / timeout / non-prunable / replay FAIL | if `time.Until(deadline) <= 0`: `inconclusive_timeout` (`"plausible"`); else if `time.Until(searchDeadline) <= 0`: `inconclusive_unreplayed` if candidate failed replay else Stage A inconclusive (`"plausible"`); else **continue to Stage B** (set `sawUnreplayedCandidate=true` ONLY if Stage A actually produced a candidate that failed replay) | — | No |
| `auto` | B → C | Stage B exact `unsat` + `H` feasible | `survived` | `"z3"` | No |
| `auto` | B → C | Stage B `H` unsat | `inconclusive_empty_domain` | `"z3"` | Yes (`infeasible_hypotheses`, `evidence_kind: "exact_unsat"`) |
| `auto` | B → C | Stage B candidate & `ir.IsHardPrunable()` & replay PASS | `falsified` | `"z3"` | No |
| `auto` | B → C | Stage B inapplicable-v2 / `inconclusive_*` / non-prunable / pre-filter or replay FAIL | if `time.Until(deadline) <= 0`: `inconclusive_timeout` (`"z3"`); else if `time.Until(searchDeadline) <= 0`: `inconclusive_unreplayed` if candidate failed pre-filter/replay else Stage B inconclusive (`"z3"`); else **continue to Stage C** (set `sawUnreplayedCandidate=true` ONLY if Stage B actually produced a candidate that failed pre-filter/replay) | — | No |
| `auto` | C | Stage C rationalized candidate & `ir.IsHardPrunable()` & replay PASS | `falsified` | `"numeric"` | No |
| `auto` | C | Stage C Phase-I infeasible | `inconclusive_empty_domain` | `"numeric"` | Yes (`infeasible_hypotheses`, `evidence_kind: "numerical_phase1"`) |
| `auto` | C | Stage C violation not kernel-replayed | `inconclusive_unreplayed` (or `inconclusive_timeout` if replay hit deadline) | `"numeric"` | Yes (`defect_class`, `evidence_kind: "numerical_violation"`) |
| `auto` | C | Stage C 0 violations / unknown / timeout / error | if `sawUnreplayedCandidate`: `inconclusive_unreplayed`; else `inconclusive_unknown` / `inconclusive_timeout` / `inconclusive_error` | stage backend | No |

### 3.2 Exact Stage Details
- **Stage A (`Plausible` in Domain-B `bwrap`, `<= 5s`, `W1-R2-08`):**
  - Pre-screens `s.LeanStatement` via `verifier.ScanStaticForbidden`. Acquires `f.Budget.AcquireBatch(ctx)` if `f.Budget != nil`.
  - Loads pinned Lean runtime via `loadLeanRuntime(f.Runtime)` (verifying `Plausible` `.olean`). Under `Kind == "auto"`, runtime unavailability cleanly skips to Stage B without failing `Check`; under explicit `Kind == "plausible"`, returns `inconclusive_error`.
  - Controller-synthesized scratch module (empirically verified on `F1` at `1.95s`!):
    ```lean
    import Plausible
    import Mathlib.Data.Nat.Notation
    import Mathlib.Data.Int.Notation

    example : <exact verbatim s.LeanStatement> := by
      plausible
    ```
  - Mounted RO via FD bind into `runDomain` (`--unshare-net`, `prlimit --cpu=6:6 --as=4294967296:4294967296`, `/opt/lean/bin/lean -M 3072 -j 1`).
  - **Diagnostic Distinction (`W1-R2-08`):** Because `plausible` reports counterexamples via `Lean.throwError`, Stage A explicitly distinguishes: (1) output contains `"Found a counter-example!"` → parse binder lines until `"-------------------"`, validate via `witnessTypedV2`, route to Kernel Replay; (2) output contains `"Unable to find a counter-example"` or exit 0 → `inconclusive_unknown`; (3) any other Lean elaboration/import error → `inconclusive_error`.
- **Stage B (`Z3` / `SymPy` / `finite_grid` in Domain-B `bwrap`, `<= 5s`):**
  - Lowers `v1` and fixed-dim `v2` (`Bool`, `Fin k` `0 <= x < k`, `PiVec` dim `<= 8` sup norm `max_i |x_i|`, `EuclidVec` dim `<= 8` L2 norm, `Mat` `<= 3×3` in Z3 with exact `pos_def` via symmetry + leading minors `> 0`, and **exact `pos_semidef` via symmetry + ALL `2^n - 1` nonempty principal minors `>= 0`**).
  - Any construct not exactly lowered (`Mat >= 4×4`, symbolic dims, `convex_on`/`concave_on`/`is_linear_map`, `exists`/`fin_exists`) returns `"inconclusive_unknown"` immediately (under `Kind == "auto"`, Go cascades to Stage C; under explicit Stage B kinds, Go terminates `"inconclusive_unknown"`!).
  - **Hypothesis Feasibility Check:** Whenever Z3 returns `unsat` on `H ∧ ¬C` AND `len(ir["assumptions"]) > 0`, Stage B immediately checks satisfiability of `H` alone (`H sat` → `"survived"`; `H unsat` → `"inconclusive_empty_domain"` + `infeasible_hypotheses: true` → Go emits `FalsifyWarning{EvidenceKind: "exact_unsat"}`; `H unknown/timeout` → `"inconclusive_unknown"`).
  - Exact `Fraction`/interval pre-filter (`replay_witness`) extended to all Stage B `v2` ops + `4×4` Bareiss/Laplace all-principal-minors PSD check.
- **Stage C (`scripts/ar-falsify-num.py` in Domain-B `bwrap`, `<= 5s`):**
  - Mounted RO via FD bind alongside `engine/v6/lean_to_falsify.py` and `.venv` `site-packages` (`--unshare-net`, `prlimit --cpu=6:6 --as=2147483648:2147483648`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, SHA-256 deterministic seed, independent `ir_sha256` verification).
  - 4 deterministic bounded strategies: `<= 256` interior/random samples (symbolic dims `n ∈ {1,2,3,4}`; constrained `RealFun`/`VecFun` basis `‖x‖²`, `|x|`, `max(0, aᵀx+b)`, `½xᵀQx+cᵀx` PSD `Q`, `aᵀx+b`), `<= 64` boundary/degenerate points, `<= 32` ill-conditioned points (`1e-4..1e4`), `<= 8` `scipy.optimize.minimize`/`cvxpy` restarts (`<= 200` evals/restart; `cvxpy` requires `OPTIMAL`/`OPTIMAL_INACCURATE` + independent residual recomputation).
  - **Deterministic Normalization Definitions (`W1-R1-09`, `W1-R3-06`):**
    - `point_scale(x) = max(1.0, max_abs_entry(x))` (`>= 1.0`, where `max_abs_entry(x)` is the maximum absolute scalar/vector/matrix entry across all instantiated numeric variables at candidate point `x`).
    - Raw hypothesis violation `r_hyp(x) = max_i max(0.0, violation(H_i(x)))` (for `a ≤ b` / `a < b`: `max(0, a - b)`; for `a = b`: `|a - b|`; for `pos_semidef(A)`: `r_psd(A) = max(max_{i,j} |A_ij - A_ji|, max(0, -λ_min((A+Aᵀ)/2)))`; for `pos_def(A)`: `max(max_{i,j} |A_ij - A_ji|, max(0, 1e-9 - λ_min((A+Aᵀ)/2)))`).
    - `normalized_hypothesis_residual(x) = r_hyp(x) / point_scale(x)`. A point `x` is numerically feasible iff `normalized_hypothesis_residual(x) < 1e-9`.
    - Raw conclusion violation `raw_violation(x)` (for `lhs ≤ rhs` / `lhs < rhs`: `max(0, lhs - rhs)`; for `lhs = rhs`: `|lhs - rhs|`; for `pos_semidef(A)`: `r_psd(A)`).
    - `normalized_margin(x) = raw_violation(x) / max(1.0, |lhs(x)|, |rhs(x)|)` (for PSD conclusion: `r_psd(A) / max(1.0, ||A||_F)`; for inner recourse `∃ y`: minimum over `y` of `max(r_inner_i(u, y) / max(1.0, |lhs|, |rhs|))`). A violation is significant iff `normalized_margin(x) > 1e-3`.
  - Exact `PiVec` sup norm vs `EuclidVec` L2 norm, quantifier-aware `∀ u, ∃ y` inner feasibility solving (`cvxpy` DCP feasibility or `<= 16`-start `scipy.optimize` over `y` for fixed `u`, requiring `>= 32` feasible outer samples before classification so `general_numeric_violation` vs `direction_inverted` is deterministic!).
  - Strict precedence: (1) `infeasible_hypotheses` (`numerical_phase1`, `0` feasible + min norm residual `> 1e-3`) → (2) `boundary_only_failure` (`>= 1` strictly-interior point with slack `> 1e-6 * point_scale` holds, `0` strictly-interior points violate `> 1e-3`, `>= 1` boundary/degenerate point violates `> 1e-3`) → (3) `direction_inverted` (`>= 10` feasible points evaluated, `>= 95%` violate `> 1e-3`) → (4) `general_numeric_violation`.
  - Exact `ℚ` rationalization (`Fraction(v).limit_denominator(1024)` + exact pre-filter) on `ir.IsHardPrunable()` violations → candidate witness to Kernel Replay.

### 3.3 Dedicated `verifier.VerifyRefutation`, Cycle-Free `Budget` & Authenticated `KernelReplayEnvelope` (`W1-R2-06`, `R2-04`, `R2-06`)
1. **Cycle-Free `verifier.VerifyRefutation` (`internal/v6/verifier/verifier.go`):**
   - `internal/v6/verifier` does NOT import `internal/proof` (zero import cycle, `R2-04`!).
   - Add `ExpectedTypeSHA256 string \`json:"expected_type_sha256,omitempty"\`` directly onto `verifier.Receipt` (populated by `VerifyRefutation` from the exact compiled `V6Expected.lean` bytes checked by `auditor.lean`'s `V6ExpectedSource` marker!).
   - `RefutationOptions{LeanRoot string, Timeout time.Duration, Slug string, Decl string, StatementSHA256 string, ExpectedType []byte, Source []byte, MaxCPUSeconds int, MaxASBytes int64}`:
     - Uses exact `auditor.lean` `helperMode` (`Slug = "ar_refute_" + StatementSHA256[:8]`, `Decl = "Solution.Vault." + Slug + ".refutation"`, `V6Expected` + `V6ExpectedSource`).
     - Minimal deterministic empty `Challenge.lean` (`"-- ar-refutation-challenge\n"`, SHA-256 constant known to both verifier & evaluator, ZERO `Preflight` clearance needed).
     - Enforces `ScanStaticForbidden` on Challenge + Expected + Solution, 3-stage `bwrap --unshare-net --unshare-pid --die-with-parent --new-session --json-status-fd` with `/usr/bin/prlimit --cpu=<MaxCPUSeconds>:<MaxCPUSeconds> --as=<MaxASBytes>:<MaxASBytes> --` + pidfd reaping, `auditor.lean`, and `leanchecker`!
   - **Budget Coordination (`R2-04`):** `internal/proof/kernel_replay.go` acquires `lease, err := f.Budget.AcquireBatch(ctx)` (with `defer lease.Close()`) AROUND the `verifier.VerifyRefutation` call whenever `f.Budget != nil` (exact same cycle-free pattern as `internal/proof/vault.go:323-328`)! In `ToolProxy.Dispatch`, if `p.session != nil` and `p.gate.needsScreen(target)` detects unscreened helpers, `ToolProxy` calls `p.stop()` BEFORE calling `p.gate.screen` so total concurrent Lean processes stay within `Budget`.
2. **Retained Source Bytes & Ed25519-Signed `KernelReplayEnvelope` (`W1-R2-06`, `R2-06`):**
   - Add `novelty.V4KernelReplay V3Domain = "autoresearcher/v4/kernel-replay/v1\x00"` in `internal/novelty/v3_auth.go` (signed by `sweep.ed25519`).
   ```go
   const (
       KernelReplayReceiptSchema  = "ar.kernel_replay_receipt.v1"
       KernelReplayEnvelopeSchema = "ar.kernel_replay_envelope.v1"
   )

   type KernelReplayReceipt struct {
       SchemaVersion      string            `json:"schema_version"`
       StatementRef
       LeanStatement      string            `json:"lean_statement"`
       ChallengeSource    string            `json:"challenge_source"`    // exact bytes, <= 4 KiB
       ExpectedTypeSource string            `json:"expected_type_source"` // exact bytes, <= 64 KiB, contains `def V6Expected : Prop := ¬ (<LeanStatement>)`
       SolutionSource     string            `json:"solution_source"`      // exact bytes, <= 64 KiB
       ExpectedTypeSHA256 string            `json:"expected_type_sha256"`
       SourceSHA256       string            `json:"source_sha256"`
       Witness            map[string]string `json:"witness"`
       VerifierReceipt    verifier.Receipt  `json:"verifier_receipt"`
   }

   type KernelReplayEnvelope struct {
       SchemaVersion string              `json:"schema_version"`
       Receipt       KernelReplayReceipt `json:"receipt"`
       Signature     []byte              `json:"signature"` // Ed25519 by sweep.ed25519 under V4KernelReplay
   }
   ```
   - `KernelReplaySHA256 = sha256(canonical(KernelReplayReceipt))`.
   - **`KernelReplayReceipt.Validate()` verifies ALL bindings independently from retained bytes (`W1-R3-04`):**
     1. `sha256(LeanStatement) == StatementRef.LeanStatementSHA256`;
     2. Re-translate `LeanStatement` deterministically via `TranslateLeanStatement(LeanStatement)` to obtain `ir` and its deterministic canonical import set `CanonicalReplayImports(ir)` — then require **EXACT byte-for-byte equality** `ExpectedTypeSource == CanonicalExpectedModule(CanonicalReplayImports(ir), LeanStatement)` (lines: sorted fixed imports + blank line + exact single declaration `def V6Expected : Prop := ¬ (` + `LeanStatement` + `)\n`, ZERO extra declarations or trailing logical connectives such as `∨ True`!) AND `sha256(ExpectedTypeSource) == ExpectedTypeSHA256 == VerifierReceipt.ExpectedTypeSHA256`;
     3. `sha256(SolutionSource) == SourceSHA256 == VerifierReceipt.SolutionFiles[0].SHA256` (exact 1 solution file) and `ChallengeSource == "-- ar-refutation-challenge\n"` with `sha256(ChallengeSource) == VerifierReceipt.ChallengeSHA256`;
     4. `VerifierReceipt.TargetDecl == "Solution.Vault.ar_refute_" + StatementRef.LeanStatementSHA256[:8] + ".refutation"`;
     5. `VerifierReceipt.{Status == "verified", ComparatorPass, LeancheckerPass, SandboxEnforced, SorryCount == 0}` and `standardAxioms(VerifierReceipt.Axioms)`;
     6. `witnessTypedV2(ir, Witness)` passes (exact key match with the deterministically re-translated `ir`, including `{}` for zero-variable `False`!).
   - **`KernelReplayEnvelope.VerifyForScreen(policy novelty.Policy, screen SubLemmaScreenRecord)` (`W1-R3-01` — P0 Closure):**
     Every live reuse, recovery, obstruction-consumption, or post-run verification of a `v2` `"falsified"` screen MUST verify ALL of the following atomically:
     1. `SchemaVersion == KernelReplayEnvelopeSchema` and `e.Receipt.Validate() == nil`;
     2. `novelty.VerifyV3(policy, novelty.V4KernelReplay, e.Receipt, e.Signature) == true`;
     3. Recomputed `sha256(canonical(e.Receipt)) == screen.KernelReplaySHA256`;
     4. `e.Receipt.StatementRef == screen.StatementRef` (exact `NodeID`, `NodeRevision`, AND `LeanStatementSHA256` equality!);
     5. `maps.Equal(e.Receipt.Witness, screen.Witness)` (exact witness equality!).
     Any valid signed envelope belonging to a different statement, revision, or witness MUST be rejected fail-closed!
   - Controller runs (`04_proof/replay_receipts/<sha>.json`) ALWAYS persist signed `KernelReplayEnvelope` (using `Authority` = `TrustDir` + `Policy`). Unauthenticated or mismatched JSON files in an interrupted run are **cryptographically rejected** on recovery (`W1-R2-06`, `W1-R3-01`)! Standalone CLI `--include-diagnostics` returns unsigned `KernelReplayReceipt` on stdout (with full source bytes so `ar-w1-eval.py` independently recomputes `CanonicalExpectedModule`, every SHA-256, and exact witness/statement equality!).

### 3.4 Archival vs Live Discrimination, Legacy Recovery Migration & Crash-Consistent Warning Persistence (`W1-R2-04`, `W1-R2-07`, `W1-R3-01`, `W1-R3-03`, `R2-03`)
1. **`SubLemmaScreenRecord` (`ar.sublemma_screen.v1` archival vs `ar.sublemma_screen.v2` Wave 1+):**
   - `Validate()` (`W1-R3-03`):
     - `SchemaVersion ∈ {"ar.sublemma_screen.v1","ar.sublemma_screen.v2"}`;
     - `SolverBackend`: MUST be `""` when `Verdict ∈ {"inconclusive_unsupported", "inconclusive_translation_mismatch"}`; MUST be in `{"plausible","z3","sympy","finite_grid","numeric"}` when `Verdict ∈ {"falsified","survived"}` (and for `Verdict == "survived"`, restricted strictly to `{"z3","sympy","finite_grid"}`); for all other `inconclusive_*` verdicts, MUST be either `""` or one of `{"plausible","z3","sympy","finite_grid","numeric"}`;
     - If `SchemaVersion == "ar.sublemma_screen.v2"` and `Verdict == "falsified"` → `hashes(KernelReplaySHA256) && SandboxEnforced && WitnessReplayed && Witness != nil` (empty map `{}` valid for zero-variable `False`!);
     - If `Verdict != "falsified"` → `KernelReplaySHA256 == "" && !WitnessReplayed && len(Witness) == 0`.
2. **Explicit Live-Recovery Migration for Interrupted Pre-Wave-1 Runs (`W1-R2-07`, `W1-R3-01`, `R2-03`):**
   - `loadScreens`, `checkNodeEvidence`, and `alignRevisions` keep strictly increasing `NodeRevision` (`prev.NodeRevision < r.NodeRevision`) with ZERO relaxation of uniqueness!
   - **`alignRevisions` (`internal/pipeline/scheduler.go`):** When loading `falsify_log.jsonl` into the live `e.screened` cache, **NEVER caches** any `ar.sublemma_screen.v1` `"falsified"` screen (nor any `v2` `"falsified"` screen whose `04_proof/replay_receipts/<sha>.json` fails `KernelReplayEnvelope.VerifyForScreen(policy, screen)`!). For any planned node whose latest logged screen is an unauthenticated/legacy `v1` `"falsified"` at revision `r`, `alignRevisions` advances the planned node's `NodeRevision` to `r + 1` so `screenPlan` (`session.go`) calls `screenOne` cleanly at fresh monotonic revision `r + 1`!
   - **`helperGate.binding` & `screenOne` (`internal/proof/tool_proxy.go`):** When `prev := h.latest[ref.NodeID]` has `prev.Verdict == "falsified"` with `prev.SchemaVersion == "ar.sublemma_screen.v1"`, `binding()` allocates `ref.NodeRevision = prev.NodeRevision + 1` (even when `LeanStatementSHA256` is unchanged!), so `screenOne` runs fresh Wave 1 kernel-replayed screening and appends the superseding `ar.sublemma_screen.v2` record at `r + 1` without ever conflicting with revision `r`! If a `v2` `"falsified"` screen already exists at `ref`, `screenOne` verifies `KernelReplayEnvelope.VerifyForScreen(policy, r)` BEFORE reusing it or idempotently re-appending a missing `ObstructionEvent` (closing the crash window between steps (3) and (4)!).
   - **`absorbObstructions` (`internal/pipeline/scheduler.go`):** During live execution/recovery, if an `ObstructionEvent{Reason: "falsified"}` matches an archival `ar.sublemma_screen.v1` screen at revision `r`, `absorbObstructions` **quarantines/skips** it (`e.observed++`, does NOT mark node `"falsified"` or unmaterialize it, leaves append-only log intact!). If an `ObstructionEvent{Reason: "falsified"}` matches an `ar.sublemma_screen.v2` screen whose `KernelReplayEnvelope` is missing or fails `VerifyForScreen(policy, screen)` → **FAILS CLOSED** with an error (`W1-R2-06`, `W1-R3-01`)!
   - **`checkNodeEvidence` / `resolveObstructions` (`internal/pipeline/proof.go`):** On sealed runs with `EngineVersion >= 0.5.0`, every active `n.Status == "falsified"` node MUST reference an `ar.sublemma_screen.v2` screen + `KernelReplayEnvelope.VerifyForScreen(policy, screen)` PASS (while historical `v0.4.0`/`v0.4.1` archival runs with `EngineVersion < 0.5.0` remain 100% read-only compatible!).
3. **`FalsifyWarning` (`04_proof/falsify_warnings.jsonl`, `ar.falsify_warning.v1`, `W1-R2-04`):**
   ```go
   type FalsifyWarning struct {
       SchemaVersion                string            `json:"schema_version"`
       StatementRef
       BranchID                     string            `json:"branch_id"`
       WarningID                    string            `json:"warning_id"` // "warn-" + sha256(branch:node:rev:stmt_sha:defect_class)
       DefectClass                  string            `json:"defect_class"`
       EvidenceKind                 string            `json:"evidence_kind"` // "exact_unsat"|"numerical_phase1"|"numerical_violation"
       SolverBackend                string            `json:"solver_backend"` // "numeric"|"z3"|"sympy"
       IRSHA256                     string            `json:"ir_sha256"`
       NormalizedMargin             float64           `json:"normalized_margin"`
       NormalizedHypothesisResidual float64           `json:"normalized_hypothesis_residual"`
       PointScale                   float64           `json:"point_scale"`
       CandidatePoint               map[string]string `json:"candidate_point,omitzero"`
       Detail                       string            `json:"detail"` // <= 512 UTF-8 bytes
       TimestampUTC                 string            `json:"timestamp_utc"`
   }
   ```
   - **Exact Validation Rules (`W1-R2-04`):**
     - `EvidenceKind == "exact_unsat"`: `DefectClass == "infeasible_hypotheses"`, `SolverBackend ∈ {"z3","sympy"}`, `NormalizedMargin == 0`, `NormalizedHypothesisResidual == 0`, `PointScale == 1.0`.
     - `EvidenceKind == "numerical_phase1"`: `DefectClass == "infeasible_hypotheses"`, `SolverBackend == "numeric"`, `NormalizedMargin == 0`, `NormalizedHypothesisResidual > 1e-3`, `PointScale >= 1.0`.
     - `EvidenceKind == "numerical_violation"`: `DefectClass ∈ {"boundary_only_failure","direction_inverted","general_numeric_violation"}`, `SolverBackend == "numeric"`, `NormalizedMargin > 1e-3`, `0 <= NormalizedHypothesisResidual < 1e-9`, `PointScale >= 1.0`.
   - **Single-Owner Crash-Consistent Write Order under `.helper_screen.lock`:** (1) write signed `replay_receipts/<sha>.json` atomically (`0600` + fsync) → (2) idempotently append deduplicated warnings to `falsify_warnings.jsonl` (reserved in `fs_pin.go:293`, initialized in `InitProofLogs` and `.simplify_work`) → (3) append `ar.sublemma_screen.v2` record to `falsify_log.jsonl` → (4) idempotently append `ObstructionEvent` to `obstructions.jsonl`. Preserve 2-return `ScreenSubLemma` and `Check` signatures!

---

## 4. Source-Authenticated & Signed Trust-Root Offline Semantic Mathlib4 (`W1-T03`)

### 4.1 Pinned ONNX Model, Git-Tree Source Authentication & Signed Index Receipt (`W1-R2-09`, `R2-05`)
- **Pinned Model (`Xenova/bge-small-en-v1.5` @ `ea104dacec62c0de699686887e3f920caeb4f3e3`):**
  - `model_int8.onnx` (`33,760,831` B, SHA-256 `bf64d05457cb391fa88d045faf5927a15ea36d96228ddf23ea970087afdc1197`), `tokenizer.json` (`711,396` B, SHA-256 `d241a60d5e8f04cc1b2b3e9ef7a4921b27bf526d9f6050ab90f9267a1f9e5c66`), `config.json` (`683` B, SHA-256 `fa73f90bf92c8cace1fbcb709626306f2bdbc9ea3e5b5f94b440df9b6aa56350`).
  - Canonical manifest (RFC 8785 / `novelty.Canonical` == `json.dumps(..., sort_keys=True, separators=(",",":"))`) hashed to compiled-in `PinnedEmbedModelSHA256`; stored under `<trustDir>/mathlib-index/models/<PinnedEmbedModelSHA256>/` (`0700`/`0600`, `nlink==1`, zero symlinks).
  - `--provision-model`: HTTPS-only pinned URLs, rejects non-HTTPS redirects, enforces exact byte length + SHA-256 in `0600` temp file under `<trustDir>/mathlib-index/models/` BEFORE atomic rename.
- **Git-Tree Source Content Authentication at Build Time (`W1-R2-09`, `R2-05`):**
  - `ReadPinnedDeclarations(ctx, leanRoot)` in `internal/proof/local_loogle.go` does NOT trust unchecked working-tree `.lean` files!
  - Before extraction, Go verifies:
    1. `manifestPin(leanRoot)` → `(manifest_sha256, mathlib_rev)`;
    2. `git -C <mathlib> rev-parse --verify <mathlib_rev>^{commit} == <mathlib_rev>` AND `git -C <mathlib> status --porcelain --untracked-files=all -- Mathlib` is **EMPTY** (rejects ANY working-tree modification or untracked file under `Mathlib/` even when `.git/HEAD` is unchanged!);
    3. Reads every `Mathlib/**/*.lean` blob directly from the pinned git commit tree via `git -C <mathlib> ls-tree -r -z <mathlib_rev> Mathlib` + `git -C <mathlib> cat-file --batch`, verifying `git` blob SHA-1 matches the tree entry AND re-checking `manifestPin` + `git status --porcelain -- Mathlib` AFTER extraction!
    4. Also hashes `Init.Prelude` (`prelude_sha256`) and computes canonical `declarations_sha256` over sorted `(module, line, name, signature)`.
- **Deterministic Build & Ed25519 Signed Receipt (`novelty.V4SemanticIndex`, `W1-R3-05`):**
  - Runs `engine/v6/semantic_mathlib.py build` strictly offline in Domain-B `runDomain` (`--unshare-net`, `intra_op_num_threads=1`, `inter_op_num_threads=1`), builds BOTH the semantic `entries` table AND an authenticated FTS5 `declarations` table (exact same `loogle-local` schema populated from the exact same git-authenticated `ReadPinnedDeclarations` stream!) inside the single immutable SQLite artifact `<trustDir>/mathlib-index/<manifest-sha>-<PinnedEmbedModelSHA256>.sqlite` (`0600`, `PRAGMA journal_mode=OFF`), AND ALSO seals `loogle_sqlite_sha256` (if the companion `<manifest-sha>.sqlite` is built/present from the same authenticated declarations) into the external Ed25519-signed `<trustDir>/mathlib-index/<manifest-sha>-<PinnedEmbedModelSHA256>.receipt.json` (`0600`) under `novelty.V4SemanticIndex` binding `manifest_sha256`, `mathlib_rev`, `prelude_sha256`, `declarations_sha256`, `embed_model_id`, `embed_model_rev`, `embed_model_sha256`, `dims: 384`, `quantization: "int8_symmetric_unit_norm"`, `row_count`, `vectors_sha256`, `sqlite_sha256`, and `loogle_sqlite_sha256`.

### 4.2 Tamper-Proof Offline Query, Authenticated Lexical Completeness & `ar_tools` (`W1-R2-09`, `W1-R3-05`, `F-10`)
- On EVERY query: verify Ed25519 `.receipt.json` against `clearance-policy.json`, verify `manifestPin`, verify all 3 ONNX model files (`0600`, exact SHA-256), open SQLite via `PinnedDir.openRegular` (`0600`, `nlink==1`, `ro&immutable=1&_pragma=trusted_schema(OFF)`), verify `sqlite_sha256 == Receipt.SQLiteSHA256` + `metadata` match (cache key includes `(trustDir, dbPath, dev, ino, ctime, size, manifest, model, sqlite_sha256)` + post-query `checkFile` FD recheck!), and run `semantic_mathlib.py query` inside Domain-B `runDomain` (`--unshare-net`, `prlimit --cpu=10:10 --as=2147483648:2147483648`). `semanticQueryFunc` is strictly package-internal (never CLI/JSON overridable).
- **Hybrid RRF (`k = 60`) with Full Lexical Inventory Authentication (`W1-R2-09`, `W1-R3-05`, `F-10`):**
  - BEFORE running lexical matching (or accepting a `0`-hit fallback!), Go verifies lexical database integrity cryptographically:
    - If `Receipt.LoogleSQLiteSHA256 != ""`, Go verifies `sha256(<trustDir>/mathlib-index/<manifest-sha>.sqlite) == Receipt.LoogleSQLiteSHA256` (AND re-checks FD via `checkFile` after lexical search!) — so deleting/altering ANY row in `<manifest-sha>.sqlite` (including removing the final matching declaration so `LoogleLocal` would return `0` hits!) FAILS CLOSED BEFORE `LoogleLocal` runs (`W1-R3-05`)!
    - Additionally, `searchIndex` runs against the authenticated FTS5 `declarations` table and cross-checks EVERY returned `LoogleHit(name, module, signature, line)` against the signed semantic SQLite `entries` table!
  - Dense-only fallback is permitted ONLY when the lexical DB passed full cryptographic authentication AND lexical search returned `0` hits OR `ErrLoogleSyntaxIneligible` (from `parseType`); ALL integrity, tamper, stale-manifest, or I/O errors FAIL CLOSED!
- **Closed `ar_tools` (`"mathlib-semantic"`):** Valid proof roles only; `query <= 1024B`, `limit ∈ [1, 50]` (default 10), `hybrid` bool (default true); unknown/malformed args return `ErrInvalid` (matching `ToolProxy.loogle`); hits validated (`Score` finite `[-1.0, 2.0]`, `Sources ⊆ ["semantic","loogle"]`); update `scripts/ar-proof-runner.py` description.
- **Host Provisioning Ordering:** Install pinned `onnxruntime==1.32.0` + `tokenizers==0.23.3` into host `.venv` and run `--provision-model` BEFORE `W1-T03`'s `host_lean` tests (kept strictly outside offline Docker L1 `make verify-ci`).

---

## 5. Frozen Benchmarks, Isolated Evaluator & Stage 6 Live `D-118` Exit Gate (`W1-T04`)

### 5.1 Frozen 20-Sublemma Convex/Matrix/Optimal-Control/ARO Fixture (`w1_falsifier_20.json`)
Committed hygiene-clean BEFORE live evaluation (`6 T + 5 F + 5 D + 4 U = 20`):
- **Group T (`6` known-true):** T1 scalar convex quadratic lower bound, T2 `PiVec` sup-norm coordinate bound, T3 `EuclidVec` squared norm nonnegativity, T4 2×2 `Matrix.PosSemidef A → 0 ≤ Matrix.trace A`, T5 `Fin 3 → ℝ` simplex affine bound, T6 discrete 1-step Bellman monotonicity. **Gate: `0` false `HARD_PRUNE`!**
- **Group F (`5` known-false, ALL strictly `hard_prunable: true`, ZERO `exists`):**
  - `F1` (Stage A `Plausible`): `∀ n : ℕ, n > 2 → n * n < 2 * n + 3`
  - `F2` (Stage B `Z3`, `W1-R1-02` regression): `∀ n : ℕ, n = 0`
  - `F3` (Stage B `Z3`, 2×2 PSD sign bug): `∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.PosSemidef → 0 ≤ A 0 1`
  - `F4` (Stage B/C rationalized `ℚ`, `EuclidVec` L2 norm): `∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ 1 → x 0 + x 1 ≤ 1`
  - `F5` (Stage C rationalized `ℚ`, disjoint sibling `i` scopes): `∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → (∑ i, (x i) ^ 2) ≥ 1 / 2`
  - **Gate: `>= 2` caught via `HARD_PRUNE` with retained `KernelReplayReceipt` verified from source bytes (`ComparatorPass && LeancheckerPass && SandboxEnforced && SorryCount == 0 && standardAxioms`)!**
- **Group D (`5` defective-hypothesis / recourse / advisory):**
  - `D1` (`infeasible_hypotheses`, `exact_unsat`, `W1-R1-02`/`W1-R1-08`): `∀ x : Fin 3 → ℝ, (∀ i, 1 ≤ x i) → (∑ i, x i) = 1 → x 0 ≤ 0` → `inconclusive_empty_domain` + `FalsifyWarning{DefectClass: "infeasible_hypotheses", EvidenceKind: "exact_unsat"}` (`0` `HARD_PRUNE`!).
  - `D2` (`boundary_only_failure`, `numerical_violation`): `ConvexOn` Slater boundary defect holding on strict interior `x > 0`, failing at boundary `x = 0`.
  - `D3` (`direction_inverted`, `numerical_violation`): flipped convex inequality on `ConvexOn ℝ Set.univ f`.
  - `D4` (`general_numeric_violation`, `numerical_violation`, `W1-R2-05` fixed — exact 50% interior feasible / 50% interior infeasible!): `∀ u : Fin 2 → ℝ, (∀ i, -1 ≤ u i ∧ u i ≤ 1) → ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ y + u 0 ≤ 1 / 2 ∧ y - u 0 ≥ 1 / 2` (feasible via `y = 1/2` for all `u 0 ∈ [-1, 0]`, infeasible for all `u 0 ∈ (0, 1]`!).
  - `D5` (True ARO recourse negative control, `W1-R1-11`): `∀ u : ℝ, ∃ y : ℝ, y = u` → `0` warnings!
  - **Gate: `>= 1` defective hypothesis caught via `SOFT_WARNING`, `D5` emits `0` warnings, and `0` nodes pruned across controller restart (matching no-warning control)!**
- **Group U (`4` intentionally abstract):** out-of-grammar topology/category/measure claims → `inconclusive_unsupported` (`4/20 = 20% <= 25%`).

### 5.2 Frozen 20-Query Mathlib4 Semantic Eval (`w1_semantic_queries_20.json`)
Every declaration in `relevant_decls` empirically verified verbatim against pinned `c58b47ad...` Mathlib4 index BEFORE freezing!
- Deduplicate top-10 by `(name, module)`.
- `Hit@10` = `(# queries with |relevant_decls ∩ top10_names| >= 1) / 20`.
- `macro_recall@10` = `(1/20) * ∑_q |relevant_decls_q ∩ top10_names_q| / min(10, |relevant_decls_q|)`.
- **Pass Conditions:** `Hit@10 >= 0.80` (`>= 16/20`, default `hybrid=true`), `Hit@10 >= 0.70` (`>= 14/20`, pure dense `hybrid=false`), `macro_recall@10` logged for both, ANY missing/error/malformed query FAILS immediately!

### 5.3 Isolated Paired Evaluator (`scripts/ar-w1-eval.py`) & Stage 6 Exit Gate (`W1-R2-10`, `R2-06`)
1. **Strict Baseline vs Candidate Isolation (`W1-R2-10`):**
   - `scripts/ar-w1-eval.py` checks out clean `fe4f429` into an ephemeral isolated worktree (`baseline_wt`), builds `fe4f429`'s static Go binary inside `baseline_wt`, provisions an isolated real `.venv` (`z3-solver`, `sympy`, NO symlinks to candidate!) inside `baseline_wt/.venv`, invokes `fe4f429`'s binary with `cwd=baseline_wt` and `fe4f429`'s native CLI (`sublemma-falsify --input - --branch-id fast_pass --timeout 15s`, NO `--include-diagnostics`), and records SHA-256s of BOTH `fe4f429`'s Go binary AND `fe4f429`'s `engine/v6/{lean_to_falsify,sublemma_falsifier}.py`!
   - Invokes candidate `v0.5.0-w1` binary inside the candidate checkout with `sublemma-falsify --input - --branch-id fast_pass --timeout 30s --include-diagnostics`, saving all screens, warnings, timings, AND full `KernelReplayReceipt` JSONs (`falsifier_eval/receipts/*.json`), and independently verifying exact byte equality against `CanonicalExpectedModule`, every SHA-256 (`ExpectedTypeSHA256`, `SourceSHA256`, `ChallengeSHA256`, `LeanStatementSHA256`), AND exact `StatementRef`/`Witness`/`KernelReplaySHA256` match with the screen (`W1-R3-01`, `W1-R3-04`, `R2-06`)!
2. **Semantic Retrieval + Tamper + Installed Runner Verification:**
   - Evaluates all 20 queries in `hybrid=true` and `hybrid=false`, saving full top-10 ranked lists + `Hit@10` + `macro_recall@10`; verifies coordinated SQLite+metadata tamper rejection, unchanged-HEAD Mathlib source-substitution build rejection, metadata-preserving lexical-row tamper rejection (BOTH fabricated-row AND deleted-final-match zero-hit cases, `W1-R3-05`!), and `bwrap --unshare-net` offline execution.
   - Runs idempotent `autoresearcher trust-init --dir ~/.local/state/autoresearcher/trust` (verifies 6/6 trust keys unchanged and installed `ar-proof-runner.py` exposes `mathlib-semantic`).
3. **Final Release Hygiene & Regression Gates:**
   - Offline Docker L1 `make verify-ci` (with `AR_PRIVATE_HYGIENE_HASHES` & `.lake` mask), host `-tags=host_lean -race`, host `pytest --require-complete`, `5/5` historical `v0.4.0`/`v0.4.1` archival replay (`BTN-STD-1`, `Quasar-GD`, `bsu-t1`, `bsu-t2`, `moonshot-tuza-1981`, 0 mutated files), and outgoing range hygiene `3c190c1..HEAD` (`0` violations).
   - Write `~/.local/state/autoresearcher/v050-w1-acceptance/ACCEPTANCE_MANIFEST.json`, fast-forward local `main`, report Wave 1 milestone, and immediately advance to Wave 2!
