# Specification: Autoresearcher `v0.5.0` Wave 3 — Stronger Stage 4.5 Simplifier, Offline `ARO` Bench + `AroBenchOracle`, Sealed `export-docx`, Thin Studio v2 Projection & Final `0.5.0` A/B Suite

- **Version:** Revision 5 (Stage 3 Round 5 Final Sign-Off — closes Astra R4 sole residual item `W3-R2-02` builtin/ARO precedence; `R2-03` & `R2-05` & DeepSeek R3 already `APPROVE`)
- **Release Target:** `0.5.0` (Wave 3 of 3 — Final `v0.5.0` release stamp)
- **Base Commit (Independent Modules `W3-T01..W3-T03`):** `a31f1247f6162e68843d737608882d35294d1ce7` (`0.5.0.dev1`; `W3-T04` and `W3-T05` integrate after Wave 2 `0.5.0.dev2` lands on local `main`)
- **Binding Owner Contract:** `V050_SOTA_PROOF_ENGINE_BRIEF.md` (`v1.3 — FROZEN`, `D-147`: `Q1`, `Q6+D3b`, `Q8`, §4 Wave 3) and Wave 1 locked metric amendment `W1-R1-16/F-11` (`hybrid Hit@10 >= 0.80`, `dense Hit@10 >= 0.70`, `macro_recall@10` logged)
- **Approved Execution Mode:** Smart pipeline (`W3-T01`, `W3-T02`, `W3-T03` implemented in parallel with Wave 2 in isolated worktrees, serialized offline Docker L1 verification)

---

## 1. Objectives & Strict Independence Boundaries

### 1.1 Objectives
1. **Stronger `Stage 4.5 Simplifier` (`D3b`, `W3-T01`):**
   - Preserve existing Tier-2 entry trigger (`SolutionLOC > 300 || CaseSplitCount >= 12 || RepetitionGroupCount > 0`) and existing `<= 500 LOC` pass-2 trigger (`after > 300 && >= 10%` net reduction).
   - For large proofs **`> 500 LOC` measured strictly at Tier-2 entry (`Tier2LOCBefore`, after Tier 1 deterministic compression)**: trigger pass 2 whenever pass 1 was promoted with **`>= 2%` OR `>= 15 LOC` net LOC reduction** and `remaining >= verifyReserve` (no `after > 300` veto in the `> 500` regime, matching frozen `D3b`).
   - Preserve atomic pass-1 retention on pass-2 failure and preserve existing declaration-count-only improvement semantics.
   - Mechanically enforce **private-only structural folding** in `antiGolf` across all Lean declaration kinds, preserving exact signatures for non-private `theorem`/`lemma` AND preserving exact normalized full declaration bodies for non-private `def`/`abbrev`/`structure`/`class`/`inductive`/`instance`/`opaque` (preventing inferred-type or structure-field drift and prohibiting newly introduced public helpers).
2. **Offline `ARO` Numerical Benchmark Harness + `AroBenchOracle` Contour-0 Route (`W3-T02`):**
   - Freeze a complete public multi-stage robust resource-allocation minimization problem (`I1..I6`, $T \in \{2, 3, 4\}$, exact vertex counts `4, 8, 24, 12, 48, 24`) comparing 5 exact policies (`static_ro`, `adr` with lower-triangular $W$ including diagonal, full-information `k_adapt` $K=2$ MILP, `ccg` exact separation, `ou_aro` causal non-anticipative LP) via `HiGHS` with explicit non-`assert` fail-closed checks (active under `-O`).
   - Pin the released `scripts/ar-aro-bench.py` digest independently in `internal/paper/schemas.go` (`AroBenchScriptSHA256`, verified against repo in offline L1), wire `AroBenchOracle = "aro_bench_oracle"` into production `draftOracle()`, `paperTables()`, `checkOracles()`, and `authorizeOracle()` via the single admission-compatible predicate `isAroBenchProblem(p)` (`p.DomainProfile == "optimization"` AND token-delimited `"aro"`/`"aro<N>"` in `p.RunID`/`p.ProblemID`), execute dual `-B` and `-B -O` offline `bwrap --unshare-net` replay with descriptor-pinned read-only site-packages and deterministic single-thread BLAS/HiGHS env, and enforce closed full-table coverage in `internal/tablecheck/check.go`.
3. **Sealed-Run `LaTeX -> .docx` Export (`autoresearcher export-docx`, `W3-T03`):**
   - Implement a dedicated `proof.AcquireRunMutationReadOnly` (preserving existing `AcquireRunMutationShared` mutual exclusion untouched!) and an immutable `pipeline.LoadVerifiedExportBundle` handoff (running Stage 1..7 verification inside `export_bundle.go` under `AcquireRunMutationReadOnly` without editing `check.go`) returning verified bytes directly from the sealed final-round v3/v4 snapshot (`07_referee/rounds/r<N>/snapshot/` + verified `BuildMetaV2.FigureInputs`).
   - Enforce the exact frozen two-value approval allowlist **`{READY_FOR_ARXIV, ARCHIVE_ONLY}`** on the effective Stage 7 verdict (direct `pc_decision.json.Outcome`, OR authenticated `AW-01` terminal `owner_override.json` targeting `{READY_FOR_ARXIV, ARCHIVE_ONLY}`; reject drafts, `REVISE`, un-overridden `FATAL_REJECT`, legacy pre-v4 runs, unsealed, or mutated runs).
   - Pin approved `pandoc` executable by open FD + SHA-256 membership in the compile-time constant `ApprovedPandocSHA256s` (`3dd273647f0265cb439f22976d5366a54b071a3783f6fec50838b47fb53d701b`, Ubuntu Noble `pandoc 3.1.3+ds-2`; optional `--pandoc-sha256` may ONLY narrow, NEVER bypass `ApprovedPandocSHA256s`), bind via `--ro-bind-fd` into offline `bwrap --unshare-net`, validate the staged `.docx` with a strict pure-Go OOXML validator (**unconditional** non-empty native OMML math, actual rendered bibliography entries, paragraph-joined cross-reference checks, `>= 90%` source-Cyrillic word coverage, bounded ZIP/XML), assert unchanged pre-publish run-tree digest, and publish atomically to a descriptor-pinned external output parent with a closed `ExportReceipt` (`ar.export_docx.v1`).
4. **Thin Research Studio v2 Projection (`W3-T04`, integrates after Wave 2 lands):**
   - Add closed, allowlisted read-only DTO projections (`FalsifyWarningProjection`, `CriticReviewProjection`, `OpenProverSummary`) in `internal/studio/scanner.go` & `server.go` using a separate bounded `<= 4 MiB` optional capture budget, exact `FalsifyWarning` producer field mapping (`defect_class`, `normalized_margin`), `proof_graph.json` node mapping, `ProofEnvelope.Provenance.OpenProverModels` unwrapping, signature/path scrubbing, and thin additive rendering in `apps/studio/src/{model.ts,Worklog.tsx,Workspace.tsx,Inspector.tsx}`.
5. **Frozen 4-Case Live `D-118` A/B Suite (`v0.5.0` vs `v0.4.0`) & Final `0.5.0` Stamp (`W3-T05`):**
   - Stamp **`0.5.0`** across `VERSION`, `pyproject.toml`, `internal/version/version.txt`, and `internal/version/version_test.go`; materialize hygiene-clean Wave 3 spec and tickets in `docs/plans/v050/`; guarantee ownership of `docs/plans/v050/fixtures/case2b_btn_aro2.lean` (`fef359cdeabead03b6e80a886fe1152304dbc9c244434a15773d532bd88e0008`) and `docs/plans/v050/fixtures/case4_aro_moonshot.lean` (`149dc665617d54f39f787f289489288ce22a4b37cf38b01851fa66bd13060b03`); deliver `scripts/ar-v050-eval.py` enforcing closed evidence schemas, exact full 64-hex fixture digests, complete Stage 5 parent verification + authenticated `VerifiedLeafBindings` `Goedel-Prover-V2-32B` leaf-to-kernel join in Case 2(b), mechanical non-triviality in Case 4, `SIGTERM`+`SIGKILL` recovery, and `5/5` historical archival replay.

### 1.2 Non-Goals
- No UI redesign of Research Studio v2.
- No weakening of `AcquireRunMutationShared` or breakage of `v0.4.0` / `v0.5.0.dev1` / `v0.5.0.dev2` signed runs (`5/5` historical archival replay stays `PASS` with `0` mutations).
- No private advisor material, personal names, host paths, or operational host names in repository files or fixtures.

---

## 2. Detailed Subsystem Contracts

### 2.1 Stronger `Stage 4.5 Simplifier` (`D3b`, `W3-T01`)

#### 2.1.1 Tier-2 Entry & Pass-2 Threshold Law (`internal/proof/simplify.go`)
- Keep `triggerTier2(m paper.SolutionMetrics) bool` unchanged:
  `m.SolutionLOC > 300 || m.CaseSplitCount >= 12 || m.RepetitionGroupCount > 0`.
- Freeze `entryLOC := s.receipt.Tier2LOCBefore` immediately after Tier 1 (`simplify.go:416-418`, NEVER pre-Tier-1 `Tier1LOCBefore` and NEVER mutated between passes).
- Exact integer arithmetic `secondPass`:
  ```go
  func secondPass(promoted bool, entryLOC, before, after int, remaining time.Duration) bool {
      if !promoted || remaining < verifyReserve || after >= before {
          return false
      }
      gain := before - after
      if entryLOC > 500 {
          return gain*50 >= before || gain >= 15
      }
      return after > 300 && gain*10 >= before
  }
  ```
- **Exact Boundary Semantics (tested in `simplify_test.go`):**
  - Pre-Tier-1 `550` → post-Tier-1 `entryLOC = 500`, pass-1 `500 → 485` (`gain = 15`, `3%`): uses legacy `<= 500` law → **`false`**.
  - `entryLOC = 500, before = 500, after = 451` (`9.8%`): **`false`**; `after = 450` (`10.0%`): **`true`**.
  - `entryLOC = 501, before = 501, after = 490` (`gain = 11`, `11*50 = 550 >= 501`): **`true`**; `after = 491` (`gain = 10`, `10*50 = 500 < 501 && 10 < 15`): **`false`**.
  - `entryLOC = 600, before = 600, after = 300` (`remaining == verifyReserve`): **`true`** (no `after > 300` veto when `entryLOC > 500`!).
  - `entryLOC = 600, before = 600, after = 300` (`remaining == verifyReserve - 1*time.Nanosecond`): **`false`**.
  - `entryLOC = 1937, before = 1937, after = 1922` (`gain = 15 >= 15`): **`true`**; `after = 1923` (`gain = 14 < 15 && 14*50 = 700 < 1937`): **`false`**.

#### 2.1.2 Atomic Pass-1 Retention & Promotion Semantics
- Preserve `checkCandidate` improvement metric (`after.SolutionLOC < before.SolutionLOC || (after.SolutionLOC == before.SolutionLOC && after.SolutionDeclCount < before.SolutionDeclCount)`): a declaration-only reduction with unchanged LOC still promotes.
- When `pass == 1` promotes and `pass == 2` runs:
  - Finder returns empty `findings` → `semanticPass` returns `(false, nil)` (no rollback ledger entry; pass 1 retained cleanly).
  - Editor returns empty `findings_applied`, fails `antiGolf`, fails `checkCandidate`, fails Zero-Drift kernel check, or hits `context.DeadlineExceeded` → `recordResult(false, err, "promoted")` preserves `s.receipt.Outcome == "promoted"`, `s.receipt.AntiGolfPass == true`, pass-1 `s.receipt.FindingsApplied`, `s.best.files`, `s.best.audit`, and appends `simplify_rollback` cleanly; `publishGeneration()` commits pass 1 as Generation X+1.
  - Downstream `pipeline.Check(..., ThroughStage: 5)` is verified directly via `internal/pipeline/simplify_w3_test.go` on the committed generation.

#### 2.1.3 Mechanical Private-Only Folding (`internal/proof/simplify.go`, `skills/proof-simplify/SKILL.md`)
- Retain existing `publicSurface(files, target)` reachable-public check through private bridges (`TestSimplifyModulePrivateBridges` intact).
- Add **`protectedPublicDecls(files map[string][]byte) (map[string]publicDeclRecord, error)`** inside `internal/proof/simplify.go`:
  - Uses `paper.SolutionDeclarations(files)` (noting `d.SolutionKey()` equals `d.Name` for non-private declarations) and collects EVERY declaration where `d.Visibility != "private"` across ALL declaration kinds (`theorem`, `lemma`, `def`, `abbrev`, `structure`, `class`, `inductive`, `instance`, `opaque`).
  - Keyed by `(d.File + "\x00" + d.Name)` so file-move and rename are both detected.
  - Stores `publicDeclRecord{Kind: d.Kind, Visibility: d.Visibility, InterfaceFingerprint: ...}` where:
    - For `theorem` and `lemma` (where the body is purely a proof term and the type is fully captured by the explicit header signature): `InterfaceFingerprint = canonicalSig(d.Signature)`.
    - For `def`, `abbrev`, `structure`, `class`, `inductive`, `instance`, and `opaque` (whose public type or structural members can live past `:=` or `where`, including inferred-type definitions such as `def helper := (1 : Nat)` vs `def helper := true` and `structure` fields): **`InterfaceFingerprint = canonicalFullDecl(files[d.File], d.LineStart, d.LineEnd)`** (comment-stripped, whitespace-normalized full declaration span)!
  - In `antiGolf`: require **`maps.Equal(beforeProtected, afterProtected)`**!
    - Deleting, moving, or renaming any non-private declaration → REJECTED.
    - Changing visibility, theorem/lemma signature, inferred `def` body, or `structure`/`class`/`inductive`/`instance` member → REJECTED.
    - Introducing ANY **new** non-private declaration (prohibiting factoring new public helpers) → REJECTED.
    - Adding, inlining, factoring, or removing `private` helpers → ALLOWED!
- Update `skills/proof-simplify/SKILL.md` unconditionally for all Tier-2 proofs (consistent with mechanical `protectedPublicDecls` enforcement):
  - Instruct Finder and Editor to aggressively simplify `private` helpers (inline 1-use trivial `private` helpers, factor repeated algebraic/inequality proof blocks into shared `private lemma`s, upgrade verbose arithmetic chains to `grind`/`nlinarith`/`positivity`), while unconditionally forbidding adding, deleting, renaming, privatizing, or mutating any non-private declaration.

---

### 2.2 Offline `ARO` Numerical Benchmark Harness & `AroBenchOracle` (`W3-T02`)

#### 2.2.1 Frozen Public Mathematical Formulation (`scripts/ar-aro-bench.py`)
- **Problem Class:** Multi-stage discrete-time robust capacity & inventory control (`min` worst-case total cost) over horizon $t \in \{0, \dots, T-1\}$ with deterministic initial state $s_0 = 0$:
  - **Uncertainty Set (Budgeted Polytope):** $\mathcal{U}_\Gamma = \{\zeta \in [-1, 1]^T : \sum_{t=0}^{T-1} |\zeta_t| \le \Gamma\}$.
  - **Exact Finite Extreme-Point Enumeration $V(\mathcal{U}_\Gamma)$:**
    Let $k = \lfloor \Gamma \rfloor$ and $r = \Gamma - k \in [0, 1)$. For $0 < \Gamma \le T$:
    - When $r = 0$ (integer $\Gamma = k$): extreme points are all vectors with exactly $k$ coordinates in $\{-1, +1\}$ and remaining $T-k$ coordinates equal to $0$ (count $\binom{T}{k} 2^k$).
    - When $r > 0$ (fractional $\Gamma = k + r$): extreme points are all vectors with exactly $k$ coordinates in $\{-1, +1\}$, exactly $1$ coordinate in $\{-r, +r\}$, and remaining $T-k-1$ coordinates equal to $0$ (count $\binom{T}{k} \cdot (T-k) \cdot 2^{k+1}$).
    - **Frozen Exact Vertex Counts across `I1..I6` (zero truncation; unit-tested!):**
      - `I1` ($T=2, \Gamma=1.0$): **`4`** vertices
      - `I2` ($T=2, \Gamma=1.5$): **`8`** vertices
      - `I3` ($T=3, \Gamma=1.5$): **`24`** vertices
      - `I4` ($T=3, \Gamma=2.0$): **`12`** vertices
      - `I5` ($T=4, \Gamma=1.5$): **`48`** vertices
      - `I6` ($T=4, \Gamma=2.0$): **`24`** vertices
  - **Decision, Observation Timing & State Dynamics:**
    - First-stage base capacity $x_t \in [0, 10]$ (here-and-now, independent of $\zeta$).
    - At each period $t = 0, \dots, T-1$, disturbance $\zeta_t$ is observed before recourse $y_t \in [0, 8]$ is chosen (current-period causal observation timing: $y_t$ may depend on $(\zeta_0, \dots, \zeta_t)$).
    - Linear state dynamics: $s_{t+1}(\zeta) = s_t(\zeta) + x_t + y_t(\zeta) - (d_t + \alpha_t \zeta_t)$, with $s_0 = 0$.
    - Robust feasibility constraints for all $\zeta \in V(\mathcal{U}_\Gamma)$: $s_{t+1}(\zeta) \ge 0$ for $t = 0 \dots T-1$, terminal reserve $s_T(\zeta) \ge r_T$, and cumulative recourse budget $\sum_{t=0}^{T-1} y_t(\zeta) \le B_{\text{rec}}$.
  - **Objective (Minimize Worst-Case Cost):**
    $$\min \; \max_{\zeta \in V(\mathcal{U}_\Gamma)} \sum_{t=0}^{T-1} \bigl( c^{\text{cap}}_t x_t + c^{\text{rec}}_t y_t(\zeta) + c^{\text{hold}}_t s_{t+1}(\zeta) \bigr).$$
  - Concrete fixed public rational parameters for `I1..I6` are frozen verbatim in `scripts/ar-aro-bench.py` (zero RNG, zero private advisor data), with heterogeneous period costs ($c^{\text{cap}}_t > c^{\text{rec}}_t > 0$, $c^{\text{hold}}_t > 0$) and demand amplitudes $\alpha_t$ yielding strict recourse dominance!
- **Exact 5 Policies Compared on Every Instance `I1..I6`:**
  1. **`static_ro`** — Exact LP (`scipy.optimize.linprog(..., method="highs")`): $y_t(\zeta) \equiv y_{t,0}$ constant across all $\zeta \in V$.
  2. **`adr`** — Exact LP (`HiGHS`): $y_t(\zeta) = y_{t,0} + \sum_{k=0}^{t} W_{t,k} \zeta_k$, where **`W` is lower-triangular including the main diagonal** (`W_{t,k} = 0` for `k > t`, `W_{t,t}` permitted, matching current-period observation timing $(\zeta_0, \dots, \zeta_t)$!).
  3. **`k_adapt`** ($K=2$) — Exact MILP (`scipy.optimize.milp`, HiGHS MIP, `mip_rel_gap=1e-9`): **full-information 2-contingency comparator** selecting $K=2$ complete recourse trajectories $y^{(0)}, y^{(1)} \in [0, 8]^T$ and scenario-dependent binary assignment $z_v \in \{0, 1\}$ per vertex $v \in V$ (tight domain-calibrated big-M; explicitly labeled a full-information 2-contingency comparator, not causal feedback).
  4. **`ccg`** — Exact Column-and-Constraint Generation (`HiGHS` master LP on active scenario subset $V_k \subseteq V$ + exact adversarial vertex separation scanning all $v \in V$ via subproblem LP, terminating only when `UB - LB <= 1e-7`; represents the exact full-information two-stage lower bound!).
  5. **`ou_aro`** — Exact discrete Optimal-Control (`ОУ`) causal feedback policy solved as an exact multi-stage non-anticipative recourse LP over the finite scenario tree induced by $V(\mathcal{U}_\Gamma)$, enforcing exact non-anticipativity constraints $y_t(v) = y_t(v')$ whenever $(v_0, \dots, v_t) = (v'_0, \dots, v'_t)$!
- **Explicit Fail-Closed Validation (ZERO Python `assert` — always `if ...: raise SystemExit(2)` so `-O` NEVER strips checks!):**
  - Every LP/MILP call MUST return `res.success == True`, `res.status == 0` (`OPTIMAL`), `math.isfinite(val)`, and primal feasibility residual `< 1e-7`.
  - Exact mathematical hierarchy verified on EVERY instance `I1..I6`:
    - `ccg <= ou_aro + 1e-6`, `ou_aro <= adr + 1e-6`, `adr <= static_ro + 1e-6`, `k_adapt <= static_ro + 1e-6`, AND strict recourse separation on at least one instance (`static_ro - ou_aro > 0.10` AND `adr - ou_aro > 0.01`).
- **CLI & Purity Contract:**
  - Lazy `numpy`/`scipy` imports inside solver entrypoint so `--self-test` executes 100% pure-stdlib in offline Docker L1!
  - `python3 -B scripts/ar-aro-bench.py --emit-table-metrics <out.json> [--label tab:aro-bench] [--report-json <diag.json>]` and `--self-test`.
  - Canonical `ar.metrics.v1` JSON: `producer: "aro-bench"`, `producer_sha256: <sha256(scripts/ar-aro-bench.py)>`, sorted keys, `f"{val:.4f}"` formatting, `abs_tol: "0.0005"`, `scalars: []` (closed empty scalar set!), **zero wall-clock timings in `table_metrics.json`** (`-B` and `-B -O` byte-identical!), `options={"threads": 1, "presolve": True}`.

#### 2.2.2 Authorized Contour-0 Producer Route (`AroBenchOracle`) & Closed Table Coverage
- **Independent Trust Anchor (`internal/paper/schemas.go`):**
  - Add `AroBenchOracle = "aro_bench_oracle"`, exported `AroBenchScriptSHA256`, and `IsAuthorizedAroBenchSHA256(sha string) bool` verified against `scripts/ar-aro-bench.py` by offline L1 test `TestAroBenchScriptSHA256MatchesRepo`!
  - Keep existing `TableReplayRecord` wire schema UNCHANGED (no `ProducerScript` on `TableReplayRecord`; `ProducerScript` remains only on `TableCheckV2`).
- **Isolated `.venv` Runtime & Dual Replay (`internal/paper/pdflint.go`, `internal/paper/contour0.go`):**
  - Extend `ToolOptions` (`pdflint.go`) with `RepoRoot string` and `VenvSitePackages string`.
  - In `contour0.go`:
    - For `AroBenchOracle`: require `c.Producer == "aro-bench"`, `c.ProducerScript == "scripts/ar-aro-bench.py"`, and if `c.ScriptSHA256 != ""` require `c.ScriptSHA256 == AroBenchScriptSHA256`.
    - Read `scripts/ar-aro-bench.py` from `RepoRoot` via descriptor-pinned `os.OpenRoot` + `O_NOFOLLOW` regular file check, requiring `sumBytes(script) == AroBenchScriptSHA256` BEFORE execution (fail-closed `errUnauthorized` on modified checkout!).
    - Resolve `VenvSitePackages` (default `<RepoRoot>/.venv/lib/python*/site-packages` on host), verify zero symlinks via descriptor pinning (`--ro-bind-fd <fd> /opt/site-packages`), pass fixed env `PATH=/usr/bin:/bin`, `PYTHONPATH=/opt/site-packages`, `PYTHONHASHSEED=0`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `HIGHS_THREADS=1`, `--unshare-net`, `--clearenv`.
    - Execute TWICE (`python3 -B` and `python3 -B -O`), assert `rc == 0`, byte-identical `normal == optimized`, valid `ar.metrics.v1` JSON with `metrics.Producer == "aro-bench"` and `metrics.Digest == AroBenchScriptSHA256` (extending `contour0.go`'s `metrics.Digest` check to cover both `Stage3FalsifyOracle` and `AroBenchOracle`!), and record `TableReplayRecord` with `OptimizedMetricsSHA256 == MetricsSHA256`.
- **Exact Single Admission-Compatible Production Selection Predicate (`internal/pipeline/paper.go`, `paper_orchestrator.go`, `paper_prompts.go`):**
  - Live `novelty.Profile()` (`internal/novelty/auth.go:139-145`) restricts `DomainProfile` to `{"optimization", "bsu-control", "conjectures-graphs", "general-math"}` (with `track4` requiring `"optimization"` and routing optimization registries in `internal/novelty/sweep.go:57-69`). Therefore define ONE shared admission-compatible helper **`isAroBenchProblem(p admission.Problem) bool`** in `internal/pipeline/paper.go`:
    ```go
    var aroProblemToken = regexp.MustCompile(`(?i)(?:^|[^a-z])aro(?:[0-9]+)?(?:$|[^a-z])`)

    func isAroBenchProblem(p admission.Problem) bool {
        return p.DomainProfile == "optimization" &&
            (aroProblemToken.MatchString(p.RunID) || aroProblemToken.MatchString(p.ProblemID))
    }
    ```
    This passes real `admission.LoadProblem` + `Problem.ToCandidateManifest()` (`Track: "track4"`, `DomainProfile: "optimization"`, e.g. `btn-aro2-ellipsoidal-aarc` or `case4-aro-moonshot`), preserves optimization registry routing without mutating `internal/novelty/auth.go`, and strictly excludes non-ARO optimization runs (`btn-std1-conic-aarc`, `wave3a-quasar-gd`, `parabolic-gd`) and non-optimization domains (`bsu-t1-noisy-adr`).
  - **`draftOracle()` (`paper_prompts.go`, signature updated to `(*tablecheck.Metrics, error)` failing closed on oracle failure):** evaluates **`isAroBenchProblem(p.problem)` FIRST** (strictly taking precedence over the builtin `"bsu-t1-noisy-adr"` / `"star-convex"` substring scan so a mixed identifier such as `RunID: "2026-12-star-convex-aro2"` never diverges from `paperTables()` / `authorizeOracle()`!). When true, computes/caches canonical ARO metrics via the descriptor-pinned `AroBenchOracle` replay helper (`paper.RunAroBench`, with package/tool test seam in offline L1) and injects them into the drafter prompt instructing exact verified cells under `\label{tab:aro-bench}`.
  - **`paperTables(tex []byte, prob admission.Problem)` (`paper_orchestrator.go`):** on `case "tab:aro-bench":` when `isAroBenchProblem(prob)` is true, returns `TableCheckV2{Authority: paper.AroBenchOracle, Producer: "aro-bench", Label: "tab:aro-bench", ProducerScript: "scripts/ar-aro-bench.py", ScriptSHA256: paper.AroBenchScriptSHA256}` (if `!isAroBenchProblem(prob)`, NEVER selects `AroBenchOracle`!).
  - **`checkOracles()` & `authorizeOracle()` (`internal/pipeline/paper.go`):**
    - In `checkOracles()`: extend the `OptimizedMetricsSHA256 == m.TableMetricsSHA256` check to apply to BOTH `paper.Stage3FalsifyOracle` AND `paper.AroBenchOracle`!
    - In `authorizeOracle(c, metrics)`: for `paper.AroBenchOracle`, verify `isAroBenchProblem(r.problem)`, `c.Producer == "aro-bench"`, `c.ProducerScript == "scripts/ar-aro-bench.py"`, `shaPattern.MatchString(c.ScriptSHA256)`, `paper.IsAuthorizedAroBenchSHA256(c.ScriptSHA256)`, `metrics.Producer == "aro-bench"`, `metrics.Digest == c.ScriptSHA256` — **100% offline without reading any checkout or executing Python!**
  - **Mandatory End-to-End Admission & Precedence Tests:** `internal/pipeline/paper_orchestrator_test.go` MUST run an end-to-end test beginning with real `admission.LoadProblem` + `Problem.ToCandidateManifest()` (`Track: "track4"`, `DomainProfile: "optimization"`, `ProblemID: "btn-aro2-ellipsoidal-aarc"`), flowing through `draftOracle()` -> `paperTables()` -> Contour 0 `AroBenchOracle` dual replay -> offline `pipeline.Check(..., ThroughStage: 7)`, PLUS a **mixed-identifier collision regression test** (`Track: "track4"`, `DomainProfile: "optimization"`, `RunID: "2026-12-star-convex-aro2"`, `ProblemID: "btn-aro2-ellipsoidal-aarc"`) proving `draftOracle()` selects `AroBenchOracle` over builtin `"star-convex"` consistently with `paperTables()` and `authorizeOracle()`, AND negative tests proving `parabolic-gd`, `DomainProfile: "bsu-control"`, and unauthorized script digests are rejected!
- **Closed ARO Table Coverage (`internal/tablecheck/check.go`):**
  - Register closed schema validation for `producer == "aro-bench"` (`label == "tab:aro-bench"`): exact 8 columns (`Instance`, `T`, `Gamma`, `Static RO`, `ADR`, `K-Adapt`, `C&CG`, `OU-ARO`), exact 6 rows (`I1..I6`), `len(metrics.Scalars) == 0` (closed empty scalar set!), rejecting ANY extra numeric row, extra column, swapped/renamed header, missing policy, duplicate row key, or unaccounted scalar!

---

### 2.3 Sealed-Run `LaTeX -> .docx` Export (`autoresearcher export-docx`, `W3-T03`)

#### 2.3.1 CLI Contract (`internal/cli/export_docx.go`, `internal/cli/cli.go`)
```text
autoresearcher export-docx
  --run-dir <dir>              (required; strictly read-only; v3/v4 sealed PC runs only)
  --out <external.docx>        (required; MUST lie strictly outside --run-dir)
  --reference-docx <path>      (optional; external styling template .docx)
  --clearance-policy <path>    (optional; defaults to $HOME/.local/state/autoresearcher/trust/clearance-policy.json)
  --archive-manifest <path>    (optional; required when clearance TTL has expired on archived v3/v4 runs)
  --pandoc-bin <path>          (optional; default resolved trusted absolute pandoc path)
  --pandoc-sha256 <64-hex>     (optional; narrows ApprovedPandocSHA256s to one pinned member — NEVER bypasses ApprovedPandocSHA256s!)
  --json                       (optional; structured ExportReceipt JSON to stdout)
```
Note: `export-docx` supports **v3/v4 sealed PC runs** (`07_referee/pc_decision.json` + `07_referee/rounds/r<N>/snapshot/`). Pre-v4 legacy runs without `pc_decision.json` are explicitly rejected fail-closed (`ErrVerdictNotExportable`).

#### 2.3.2 Preserved Shared Lock + Dedicated Read-Only Lease & `ExportBundle` (`internal/proof/commit.go`, `internal/pipeline/export_bundle.go`)
- **Preserve Existing `AcquireRunMutationShared` Untouched (`R2-07`):**
  - Do NOT remove `O_CREATE` from `AcquireRunMutationShared` — all existing readers/writers retain full reader-first/writer-second mutual exclusion on writable runs!
  - Add a **dedicated `proof.AcquireRunMutationReadOnly(runRoot string) (*RunMutation, error)`** strictly for sealed read-only export:
    - If `04_proof/.run_mutation.lock` exists: opens `O_RDONLY` and acquires `LOCK_SH` (full mutual exclusion!).
    - If `04_proof/.run_mutation.lock` does NOT exist: verifies `04_proof/proof_provenance.json` already exists (or `04_proof` is read-only) — refusing unlocked reads of unsealed in-progress writable runs! — and proceeds strictly read-only without calling `O_CREATE` (`0` disk mutations!).
- **Immutable `ExportBundle` Handoff (`internal/pipeline/export_bundle.go`):**
  - `LoadVerifiedExportBundle(ctx context.Context, opts CheckOptions) (ExportBundle, error)` executes the full Stage 1..7 verification sequence directly inside `internal/pipeline/export_bundle.go` using `proof.AcquireRunMutationReadOnly` (never editing `internal/pipeline/check.go` and never calling `Check()`, which hardcodes `AcquireRunMutationShared`), and BEFORE returning:
    1. Derives **effective Stage 7 verdict** strictly from the authenticated v3 PC decision history:
       - Direct `pc_decision.json.Outcome ∈ {"READY_FOR_ARXIV", "ARCHIVE_ONLY"}` → effective verdict = `Outcome`.
       - Direct `pc_decision.json.Outcome == "FATAL_REJECT"` ONLY when accompanied by a Stage-7-verified `07_referee/owner_override.json` whose `TargetOutcome ∈ {"READY_FOR_ARXIV", "ARCHIVE_ONLY"}` → effective verdict = `TargetOutcome`.
       - Any other verdict (draft, `REVISE`, un-overridden `FATAL_REJECT`, legacy pre-v4 run, unsealed, or modified run) → fail closed `ErrVerdictNotExportable`.
    2. Extracts verified immutable bytes directly from the **sealed final-round snapshot** (`07_referee/rounds/r<N>/snapshot/paper.tex`, `references.bib`, and every entry in `BuildMetaV2.FigureInputs`), asserting exact SHA-256 equality against the signed final-round `ReviewBindingsV2.PaperTeXSHA256`, `ReferencesBibSHA256`, and `BuildMetaV2` digests (and confirming equality with live `06_paper/paper.tex`), re-screening `paper.tex` with `forbiddenTeX`, and rejecting symlinks/non-regular/escaping paths (`O_NOFOLLOW` via `os.Root`).
    3. Returns immutable `ExportBundle{RunID, EffectiveVerdict, DecisionSHA256, FinalRound, BuildMetaSHA256, PaperTeXSHA256, PaperTeX, ReferencesBib, Figures map[string][]byte}` — the exporter NEVER re-reads `--run-dir` after `LoadVerifiedExportBundle` returns!

#### 2.3.3 Descriptor-Pinned `pandoc` Inside `bwrap --unshare-net` & Unconditional OOXML Validation (`internal/exportdocx/`)
1. **Path, Parent & Executable Identity Pinning:**
   - Reject `--out` if not ending in `.docx`, if inside or equal to `--run-dir`, or if existing `--out` is a symlink/directory. Pin the external output parent directory via `proof.PinDir` BEFORE conversion!
   - Reject `--reference-docx` if inside `--run-dir` or non-regular/symlink; read bytes via `O_NOFOLLOW`.
   - **Pinned `pandoc` Executable (`R2-03`):** Commit the verified installed system Pandoc digest directly as a compile-time source constant in `internal/exportdocx/export.go`:
     ```go
     var ApprovedPandocSHA256s = []string{
         "3dd273647f0265cb439f22976d5366a54b071a3783f6fec50838b47fb53d701b", // Ubuntu Noble pandoc 3.1.3+ds-2 (/usr/bin/pandoc)
     }
     ```
     Open the resolved absolute `pandoc` executable ONCE with `os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW, 0)`. Verify `regular && (uid == 0 || uid == geteuid()) && mode & 0022 == 0`. Compute `sha256` directly from that open FD and **unconditionally** require `slices.Contains(ApprovedPandocSHA256s, fdSHA256)`. If `--pandoc-sha256` is supplied, require BOTH `slices.Contains(ApprovedPandocSHA256s, flagVal)` AND `fdSHA256 == flagVal` — `--pandoc-sha256` may ONLY **narrow** the approved release allowlist, NEVER replace or bypass it! Pass that **EXACT SAME open FD** via `--ro-bind-fd <fd> /opt/bin/pandoc` into `bwrap` for BOTH `--version` capture and `.docx` conversion — eliminating executable swap TOCTOU completely! (Fake execution is strictly confined to package-private `ExportOptions.runPandoc` test seam.)
2. **Pre-Export Full Run-Tree Snapshot:**
   - Walk `--run-dir` with `Lstat` (recording every regular file SHA-256, directory entry, and symlink target — never following symlinks) BEFORE calling `LoadVerifiedExportBundle`.
3. **Offline Isolated `bwrap --unshare-net` Conversion:**
   - Materialize ONLY `ExportBundle` bytes (`paper.tex`, optional `references.bib`, verified `figure_inputs/...`) into private `0700` scratch input dir outside `--run-dir` and separate `0700` scratch output dir.
   - Invoke `/opt/bin/pandoc` inside **`bwrap --unshare-net --unshare-pid --die-with-parent --new-session --tmpfs /`** mounting read-only `/usr`, `/lib`, `/lib64`, `--ro-bind-fd <pandocFD> /opt/bin/pandoc`, read-only `/work/in`, optional `--ro-bind-fd` for `--reference-docx`, and writable `/work/out` ONLY, with fixed env `PATH=/usr/bin:/bin`, `LANG=C.UTF-8`, `LC_ALL=C.UTF-8`, `HOME=/tmp`, `120s` timeout.
4. **Strict Pure-Go OOXML Structural Validator (`internal/exportdocx/validate.go`):**
   Run on `/work/out/staged.docx` **BEFORE** publishing to `--out`:
   - **Bounded Package & Relationships:** Max `64 MiB` total uncompressed XML; valid ZIP containing `[Content_Types].xml`, `_rels/.rels` referencing `word/document.xml`, and well-formed UTF-8 `word/document.xml` with `0` U+FFFD (`\ufffd`) chars.
   - **Unconditional Namespace-Aware Non-Empty OMML Math (`R2-04`):** Require **`>= 1`** XML element with exact namespace URI `http://schemas.openxmlformats.org/officeDocument/2006/math` and local name `oMath` or `oMathPara` containing non-empty math atoms (`<m:t>` / `<m:r>` / operator child) on **EVERY** exported `.docx` (unconditional per brief §4 Wave 3.3!). Retain comment/escape/verbatim-aware source math scan for diagnostic reporting only.
   - **Actual Rendered Bibliography Entries:** Parse `references.bib` entries (ignoring `@comment`, `@string`, `@preamble`); when `>= 1` entries exist, require `>= 1` non-heading rendered bibliography entry paragraph inside `word/document.xml` (a bare `References` heading with zero entries MUST fail!).
   - **Paragraph-Joined Cross-Reference Check:** Concatenate all `<w:t>` runs per `<w:p>` paragraph across `word/document.xml`, `word/footnotes.xml`, `word/endnotes.xml`, `word/header*.xml`, `word/footer*.xml`; fail if any paragraph contains `[?]`, `(??)`, `Reference source not found`, or contextual unresolved ref (`(?i)\b(?:section|sec\.|theorem|thm\.|lemma|lem\.|proposition|prop\.|corollary|cor\.|definition|def\.|table|tab\.|figure|fig\.|equation|eq\.|appendix)\s*\?\?`).
   - **Source-Derived Cyrillic Preservation:** Extract distinct Cyrillic words (`>= 3` Cyrillic letters, NFKC casefolded) from comment-stripped `paper.tex`; if `>= 1` distinct Cyrillic words exist, require **`>= 90%`** of them to appear in extracted `.docx` text!
5. **Pre-Publish Read-Only Assertion, Atomic Publish & Closed `ExportReceipt` (`ar.export_docx.v1`):**
   - Recompute `snapshotRunTree(runDir)` and assert exact equality with pre-export snapshot **BEFORE** moving `staged.docx` to `--out`! Any drift fails closed leaving ZERO new or modified file at `--out`.
   - Atomically publish `staged.docx` into the pinned output parent (temp + `fsync` + `rename`, `0644`), re-verify parent pin, and emit closed **`ExportReceipt`** JSON:
     ```go
     type ExportReceipt struct {
         SchemaVersion          string `json:"schema_version"` // "ar.export_docx.v1"
         RunID                  string `json:"run_id"`
         EffectiveVerdict       string `json:"effective_verdict"` // "READY_FOR_ARXIV" | "ARCHIVE_ONLY"
         DecisionSHA256         string `json:"decision_sha256"`
         FinalRound             int    `json:"final_round"`
         BuildMetaSHA256        string `json:"build_meta_sha256"`
         PaperTeXSHA256         string `json:"paper_tex_sha256"`
         DocxSHA256             string `json:"docx_sha256"`
         OMMLMathCount          int    `json:"omml_math_count"`
         BibEntryCount          int    `json:"bib_entry_count"`
         CyrillicSourceWords    int    `json:"cyrillic_source_words"`
         CyrillicPreservedWords int    `json:"cyrillic_preserved_words"`
         UnresolvedRefs         int    `json:"unresolved_refs"`
         RunDirUnchanged        bool   `json:"run_dir_unchanged"`
         PandocVersion          string `json:"pandoc_version"`
         PandocSHA256           string `json:"pandoc_sha256"`
     }
     ```

---

### 2.4 Thin Research Studio v2 Projection (`W3-T04`, AFTER Wave 2 Lands)

- **Closed Public Projection DTOs (`internal/studio/scanner.go`, `server.go`):**
  - Separate bounded optional capture budget (`<= 4 MiB` total, independent of the core 256 MiB snapshot); missing or malformed optional files emit an advisory `optional_projection_warnings` flag and **NEVER** mark Stage 4/5/6/7 `invalid` or alter historical verdicts!
  - Explicitly allowlisted public DTOs (identical names in §1.1, §2.4, Go, and TypeScript; signatures, tab IDs, raw payloads, and host paths stripped):
    1. **`FalsifyWarningProjection`** (decoded directly from `proof.FalsifyWarning` lines in `04_proof/falsify_warnings.jsonl`, capped at 500 entries, exact producer field names `defect_class` and `normalized_margin`!):
       `{warning_id, branch_id, node_id, node_revision, lean_statement_sha256, defect_class, normalized_margin, detail, mapped_decl}` — `mapped_decl` resolves `(node_id, node_revision)` via `proof_graph.json` (`LeanDeclID`/`Name`) or `""` when unmapped/superseded.
    2. **`CriticReviewProjection`** (from `04_proof/critic_reviews/*.json`, sorted deterministically by `(wave_epoch, branch_id, revision)`):
       `{wave_epoch, branch_id, revision, verdict, critic_family, finding_count, summary}`.
    3. **`OpenProverSummary`** (strictly unwrapping `ProofEnvelope.Provenance.OpenProverModels` from `04_proof/proof_provenance.json`, NEVER parsing CU from `colab_egress.jsonl`!):
       `{models: [{model_id, model_revision_sha, gpu, effective_dtype, calls, verified_leaves, cumulative_cu}], total_colab_cu, colab_calls, colab_verified_leaves}`; `v1` provenance yields omitted/empty summary cleanly.
- **Frontend (`apps/studio/src/{model.ts,Worklog.tsx,Workspace.tsx,Inspector.tsx}`):**
  - `model.ts`: optional typed interfaces matching the exact JSON field names above.
  - `Worklog.tsx`: render advisory `SOFT_WARNING` (`defect_class`, `normalized_margin`) rows and `Pre-Lean Critic` verdict badges.
  - `Workspace.tsx` (actual Inspector panel) & `Inspector.tsx` (Lean source pane): render `OpenProverSummary` card when `models.length > 0` and show revision-matched `falsify_warnings` for the selected node!

---

### 2.5 Frozen 4-Case Live `D-118` A/B Suite & Final `0.5.0` Release Stamp (`W3-T05`)

- **Version Bump:** `VERSION`, `pyproject.toml`, `internal/version/version.txt`, `internal/version/version_test.go` → **`0.5.0`**.
- **Closed Evaluator Schema (`scripts/ar-v050-eval.py`):**
  Exits non-zero on ANY missing, stale, mixed-run, duplicate, or tampered evidence; binds the **fully integrated `HEAD` commit SHA** and outputs `~/.local/state/autoresearcher/v050-acceptance/ACCEPTANCE_MANIFEST.json` verifying ALL 4 frozen cases:
  1. **Case 1 — Falsifier A/B & Semantic Mathlib4:**
     - Exact frozen `w1_falsifier_20.json` SHA-256 (`973f8a9a7b91a2a6b212f20f2c7ebd0256df50c7df7da7dda0a1f52976a874b8`), complete 20-ID inventory (`T1..T6`, `F1..F5`, `D1..D5`, `U1..U4`), paired isolated `v0.4.0 @ fe4f429a8fc025f4545b367d0ce6bb10167dad10` baseline vs `v0.5.0` candidate, separate historical `Clay BSD` `226/230 = 98.3%` reference note, `inconclusive_unsupported <= 25%` (`<= 5/20`), `>= 2` independently verified Lean-kernel `HARD_PRUNE` receipts, `>= 1` `SOFT_WARNING` (`defect_class`) with verified restart non-pruning parity, `0` false `HARD_PRUNE` on `>= 5` true lemmas; plus all 20 frozen queries in `w1_semantic_queries_20.json` (`a07e0b7c64b9d7fb98adebf3e11853a6b9127734c63d546ae4e714ef28213bd2`) meeting locked `W1-R1-16/F-11` (`hybrid Hit@10 >= 0.80`, `dense Hit@10 >= 0.70`, `macro_recall@10` logged).
  2. **Case 2 — Optimization SOTA + Paired `BTN-STD-1` A/B:**
     - **(a)** Frozen `BTN-STD-1` (`Challenge.lean` SHA-256 `aec6b0f908f6dcb31c9748b5655993a2760e9b8c3b4a585ed507d8f5bee75c65`, `v0.4.0` baseline audit `f635a763b08335eec1ea78376456399b1c8d102c9220c1bfd7a4553da4d203cb`) fresh `trust v3` admission: `0 sorry` verified, warm solve wall `<= 1442s` (warm and cold-provision wall times recorded separately).
     - **(b)** Frozen harder Ben-Tal–Nemirovski / ОУ-ARO theorem **`btn_aro2_ellipsoidal_aarc_duality`** (`docs/plans/v050/fixtures/case2b_btn_aro2.lean`, exact SHA-256 `fef359cdeabead03b6e80a886fe1152304dbc9c244434a15773d532bd88e0008`, owned by `W3-T05` if not already committed identically by `W2-T01`):
       - **Complete Parent Theorem Proof Required:** fresh `trust v3` admission AND full **Stage 5 `pipeline-check --through-stage 5` PASS** of the complete frozen parent theorem (`04_proof/proof_provenance.json` `Status == "proved"`, winning `04_proof/audit-receipt.json` `passed == true`, `sorry_count == 0`, `{propext, Classical.choice, Quot.sound}` only, `Challenge.lean` SHA-256 `fef359cd...`; a solved leaf inside a stopped/incomplete parent run MUST FAIL!).
       - Signed controller-verified `Pre-Lean Critic` record bound to committed blueprint, `mathlib-semantic` active, AND **`>= 1` leaf `sorry` solved by pinned `Goedel-Prover-V2-32B` (`851bf85d329b0f819e1a44db30e05d16e07d15c0`)** verified via the **authenticated Wave 2 producer-side binding contract** (owned by Wave 2 `W2-T01` schemas/provenance/ledger verifier + `W2-T03` `LeafProver` + `W2-T04` pipeline integration, and verified by `W3-T05` `scripts/ar-v050-eval.py`):
         1. Signed `ProofEnvelope.Provenance.OpenProverModels[]` (`internal/proof/schemas.go`) persists **`VerifiedLeafBindings []VerifiedLeafBinding`** (covered by Ed25519 `ProofEnvelope.Signature`), each carrying `{call_id, leaf_decl, branch_id, node_id, node_revision, goal_sha256, candidate_sha256, assembled_file, assembled_file_sha256, local_audit_receipt_sha256, model_repo, model_revision_sha, round, egress_event_sha256}` where `local_audit_receipt_sha256 == sha256(04_proof/leaf_audits/<local_audit_receipt_sha256>.json)` (acyclic receipt carrying NO `egress_event_sha256`!).
         2. Signed `RunLedgerEntry` (`internal/proof/schemas.go`) adds `ArtifactSHA256 string` (`json:"artifact_sha256,omitzero"`, covered by `RunLedgerEntry.Signature`), mandatory 64-hex with phase-specific joins: on every `open_prover_attempt` event it equals `EventDigest()` (`sha256(canonical(recordWithEgressEventSHA256KeyOmitted))`, Go `json:"egress_event_sha256,omitzero"` / Python `rec.pop("egress_event_sha256", None)`) of its matching `phase: "complete"` record in `04_proof/colab_egress.jsonl` (`entry.ControllerTabID == rec.SessionName && entry.Epoch == rec.Epoch`), and on every `colab_session_settled` event it equals `EventDigest()` of its matching `phase: "session_settled"` record in `04_proof/colab_egress.jsonl` (`entry.ControllerTabID == rec.SessionName && entry.Epoch == rec.Epoch`)!
         3. `scripts/ar-v050-eval.py` independently verifies the end-to-end join across signed `ProofEnvelope.Provenance.OpenProverModels[].VerifiedLeafBindings`, signed `open_prover_attempt.artifact_sha256`, `04_proof/leaf_audits/<local_audit_receipt_sha256>.json`, `04_proof/colab_egress.jsonl` (`model_revision_sha == 851bf85d329b0f819e1a44db30e05d16e07d15c0`, `candidates_verified >= 1`), `phase: "session_settled"` CU totals, and winning Stage 5 `04_proof/audit-receipt.json` (`8B`-only success, missing `VerifiedLeafBindings`, broken `artifact_sha256` join, or solved leaf inside a stopped parent run MUST ALL FAIL — each covered by a negative fixture in `test_v050_eval.py`!).
  3. **Case 3 — Stage 4.5 A/B on Frozen `Quasar-GD` (`1,937 LOC`):**
     - Pinned `Quasar-GD` baseline (`Challenge.lean` SHA-256 `02cc6ab17a8522bc34113c340c7b976ee67f7fb53eed2368227928cbb39f1a5b`, `v0.4.0` baseline `audit-receipt.json` SHA-256 `aafb8e0ecc62712cccfd82d127cc359d42e3f045ff13a23c5337f7bf038912b1`, `9` files, `1,937 LOC`), consistent `paper.AnalyzeSolutionBytes` LOC measurement, net reduction **`>= 10.0%`** (`<= 1,743 LOC`, >2× `v0.4.0`'s `-4.9%`), Zero-Drift (`comparator + leanchecker` PASS), `0` public declaration renames/additions/deletions/body-drifts (`protectedPublicDecls` equality).
  4. **Case 4 — `ColabCUController` + `4+1` `MOONSHOT` (PC-Clean) + `ARO Bench` + `export-docx`:**
     - Live `colab usage` + boundary tests (`1375.00` vs `1375.01 CU`) + BOTH graceful `SIGTERM` AND abrupt `SIGKILL` recovery evidence (`0` orphan `colab sessions`).
     - Fresh `trust v3` `4+1` `MOONSHOT` run on frozen **`docs/plans/v050/fixtures/case4_aro_moonshot.lean`** (`Challenge.aro_multistage_causal_transfer_hierarchy`, `def ... : Prop`, 0 errors / 0 warnings in pinned Lean 4.35, exact `3770` bytes, **exact SHA-256 `149dc665617d54f39f787f289489288ce22a4b37cf38b01851fa66bd13060b03`**, verified byte-exact by `ar-v050-eval.py` — substituted bytes MUST FAIL!) proving `>= 1` non-trivial `0-sorry` Vault lemma meeting a **mechanical non-triviality predicate** (`LOC >= 8`, `{propext, Classical.choice, Quot.sound}` only, references `Challenge` symbols, fails all 6 baseline tactics `rfl`/`simp`/`linarith`/`nlinarith`/`omega`/`decide`) AND completing a signed Block 3 PC round on **`anthropic` (`claude-opus-5-5-high`) + `deepseek` (`deepseek-v4.1-flash`)** (`0` overlap with `google`/`openai`).
     - Live `scripts/ar-aro-bench.py` passing `AroBenchOracle` Contour-0 dual `-B`/`-B -O` replay & closed `table-check`.
     - Live `autoresearcher export-docx` (real descriptor-pinned `pandoc` + `citeproc` inside `bwrap --unshare-net`) on a Stage-7-approved manuscript containing math, bibliography, and Cyrillic text, emitting valid `ExportReceipt` (`run_dir_unchanged: true`, `omml_math_count >= 1`, `bib_entry_count >= 1`, `unresolved_refs == 0`, Cyrillic coverage `>= 90%`).
  5. **Universal Gates & Exact 5-Run Historical Archival Inventory:**
     - Offline rootless Docker L1 `make verify-ci` EXIT 0, full host `-tags=host_lean -race`, host `.venv` pytest, outgoing commit range hygiene `0` violations, and `5/5` historical archival replay (`0` mutations, pre/post digests verified):
       - `2026-12-btn-std1-conic-aarc` (`through-stage 5`, `Challenge.lean` `aec6b0f908f6dcb31c9748b5655993a2760e9b8c3b4a585ed507d8f5bee75c65`)
       - `2026-12-wave3a-quasar-gd` (`through-stage 6`, `Challenge.lean` `02cc6ab17a8522bc34113c340c7b976ee67f7fb53eed2368227928cbb39f1a5b`)
       - `2026-12-bsu-t1-noisy-adr` (`through-stage 5`, `Challenge.lean` `58de060bf554fdc2057c78b815ee36aff55577cbd1d81beb44794417e7fcb192`)
       - `2026-12-bsu-t2-noisy-regret` (`through-stage 6`, `Challenge.lean` `452b0614e215627ce87361680b1efccc80e98d8dd1083177505ac6cf330f5858`)
       - `2026-12-moonshot-tuza-1981` (`through-stage 3`, `Challenge.lean` `e6e6fbf2a28be3ac8d194e4144f634ddc9cde52ee999e7ef546fd42ba2bef1d4`)

---

## 3. Cross-Wave `AllowedPaths` Independence Matrix

| Ticket | Key Owned Files | Overlap with `W3-T01..T03` | Overlap with Wave 2 (`W2-T01..T04`) |
|---|---|---|---|
| **`W3-T01`** | `internal/proof/simplify.go`, `simplify_test.go`, `skills/proof-simplify/SKILL.md`, `internal/pipeline/simplify_w3_test.go` | **NONE** | **NONE** |
| **`W3-T02`** | `scripts/ar-aro-bench.py`, `engine/tests/test_aro_bench*.py`, `internal/paper/{schemas,contour0,pdflint}*.go`, `internal/pipeline/{paper,paper_orchestrator,paper_prompts,v3_test,paper_orchestrator_test}.go`, `internal/tablecheck/{check,check_test}.go`, `Makefile` (`CI_PYTEST_STDLIB_TESTS` 1-line append) | **NONE** | **NONE** against Wave 2 Rev 1 (if Wave 2 Rev 2 adds Python tests to `Makefile` `CI_PYTEST_STDLIB_TESTS`, serialized 1-line merge; zero Go/Python overlap) |
| **`W3-T03`** | `internal/proof/{commit,commit_test}.go` (ONLY additive `AcquireRunMutationReadOnly` + concurrency/zero-mutation tests), `internal/pipeline/{export_bundle,export_bundle_test}.go`, `internal/exportdocx/*.go`, `internal/cli/{export_docx,export_docx_test,cli}.go` | **NONE** | `internal/proof/commit_test.go` with `W2-T01` (serialized merge; zero production Go overlap) |
| **`W3-T04`** | `internal/studio/{scanner,server}*.go`, `apps/studio/src/{model.ts,Worklog.tsx,Workspace.tsx,Inspector.tsx}` | **NONE** | Runs AFTER Wave 2 merges |
| **`W3-T05`** | `VERSION`, `pyproject.toml`, `internal/version/{version.txt,version_test.go}`, `docs/plans/v050/{SPEC,TICKETS}_AR_V050_W3_*.md`, `docs/plans/v050/fixtures/{case2b_btn_aro2,case4_aro_moonshot}.lean`, `scripts/ar-v050-eval.py`, `engine/tests/test_v050_eval.py`, `Makefile` | Runs LAST after Wave 2 + `W3-T01..T04` merge | Runs LAST |
