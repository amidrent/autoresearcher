# Autoresearcher Engine R&D Backlog

Canonical holding bay for **post-`v0.5.0` engine capabilities, research hypotheses, and workflow upgrades**.

- **Scientific problems and papers** live in [ROADMAP.md](ROADMAP.md).
- **Engine R&D ideas** live here so nothing is lost across fresh coordinator threads (`D-154`), while preventing speculative over-engineering before live runs prove the bottleneck.

## Operating Rules (Idea -> Spike -> Ship or Reject)

1. **No silent shipping:** An item here is a *hypothesis*, not an approved commitment. Nothing moves from `IDEA` to implementation without an explicit owner go-ahead and an SDLC spec (`AGENTS.md`).
2. **Evidence-triggered promotion:** Every idea declares an **Activation Trigger** — a concrete failure mode or bottleneck observed in live `Autoresearcher` runs.
3. **1-Day Proof-of-Value (Kill Criterion):** Before committing a full epic, run a small bounded spike (`SPIKE`) with a pre-declared pass/fail threshold.
4. **Never delete failed ideas:** If a spike fails its kill criterion, set status to `REJECTED`, link the spike evidence, and keep the entry so future threads do not repeat dead ends.
5. **Domain-0 invariant:** No backlog item may weaken `bwrap` isolation, `leanchecker` + `Comparator` soundness, cryptographic receipt chaining, or independent cross-family review.

## Status Index

| ID | Title | Target | Status | Primary Inspiration |
|---|---|---|---|---|
| [B-01](#b-01-end-to-end-pipeline-orchestrator-autoresearcher-run) | End-to-End Pipeline Orchestrator (`autoresearcher run`) | `v0.5.1` | `IDEA` | Full autonomous controller loop |
| [B-02](#b-02-stage-05-conjecture--problem-formulator) | Stage 0.5 Conjecture & Problem Formulator | `v0.5.1` | `IDEA` | AI Scientist / Aletheia intake |
| [B-03](#b-03-first-class-numerical--symbolic-experiment-sidecar) | First-Class Numerical & Symbolic Experiment Sidecar | `v0.5.1` | `IDEA` | Two-sided `[L, U]` certificate papers |
| [B-04](#b-04-alphaevolve-style-construction--counterexample-discovery) | AlphaEvolve-Style Construction & Counterexample Discovery | `v0.6.0` | `IDEA` | DeepMind AlphaEvolve / FunSearch |
| [B-05](#b-05-cross-run-lemma-vault--multi-day-blueprint-graph) | Cross-Run `Lemma Vault` & Multi-Day Blueprint Graph | `v0.6.0` | `IDEA` | Lean Blueprint (FLT/PNT+) + Aristotle |
| [B-06](#b-06-parallel-leaf-search-pool--tree-search-mcts--best-of-n) | Parallel Leaf Search Pool & Tree Search (MCTS / Best-of-N) | `v0.6.0` | `IDEA` | Seed-Prover / AlphaProof search scaling |
| [B-07](#b-07-vault-driven-few-shot-retrieval-lightweight-ttrl-proxy) | Vault-Driven Few-Shot Retrieval (Lightweight TTRL Proxy) | `v0.7.0` | `IDEA` | AlphaProof TTRL without RL cluster |
| [B-08](#b-08-automated-definition-invention--inductive-strengthening) | Automated Definition Invention & Inductive Strengthening | `v0.7.0` | `IDEA` | Frontier formal math research |

---

## Backlog Entries

### B-01: End-to-End Pipeline Orchestrator (`autoresearcher run`)
- **Target:** `v0.5.1` | **Status:** `IDEA`
- **Hypothesis:** Adding a single deterministic Go entrypoint `autoresearcher run --run-dir <dir>` that chains `novelty-check -> falsify-run -> admit -> proof-run -> paper-run -> pipeline-check` removes manual CLI glue and makes a frozen `01_intake/` run hands-free up to explicit stop gates (`HOLD`, `BARRIER_REPORT`, Red Stops) and the Stage 7 PC decision verified by `pipeline-check --through-stage 7`. Owner-only `attested` is never an automated pipeline gate: it is a separate, non-automated human action performed only after the Stage 7 PC decision.
- **Activation Trigger:** Manual stage-by-stage invocation causes operator friction or missed handoffs across >= 2 live runs (Paper 1 + first Program B task).
- **Proof-of-Value / Kill Criterion:** Replay an existing admitted fixture end-to-end with one command, interrupt mid-run with `SIGTERM`, resume via `autoresearcher run --recover`, and pass `pipeline-check --through-stage 7` with zero duplicated charges or ledger drift.
- **Scope / Risks:** `internal/cli`, `internal/pipeline`. Must preserve Stage 3 `admit` as a non-bypassable automated hard gate, and the Stage 7 PC decision plus `pipeline-check --through-stage 7` as the terminal automated check. The orchestrator never writes or advances `attested`: that owner-only state remains a separate, non-automated human action (`AGENTS.md`, `CHARTER.md`, `docs/PIPELINE_V030.md`).

### B-02: Stage 0.5 Conjecture & Problem Formulator
- **Target:** `v0.5.1` | **Status:** `IDEA`
- **Hypothesis:** A structured Stage 0.5 step sitting after `research-intake` (`source_extracts.md`) can turn a short owner brief + PDF set into 2–3 concrete candidate packages (`problem.json`, draft `Challenge.lean`, falsifier specification, and numerical benchmark protocol) for a single owner approval before Stage 2.
- **Activation Trigger:** Turning rough advisor notes or PDFs into frozen `01_intake/` takes repeated multi-hour manual chat sessions across Paper 1 and Paper 2.
- **Proof-of-Value / Kill Criterion:** Given 3 historical problem briefs + PDFs (without hints), Stage 0.5 produces compiling, non-vacuous `Challenge.lean` candidates that pass `verify_lean.py` and match human-written mathematical intent on >= 2/3 cases.
- **Scope / Risks:** New `formulate` command or Studio workflow. Risk: vacuous or trivially true Lean statements — mitigate with an isolated, non-authoritative formulation self-test of each candidate statement (a local pre-check outside the official run sequence) plus explicit owner sign-off before the candidate enters the official pipeline sequence `novelty-check -> falsify-run -> admit`.

### B-03: First-Class Numerical & Symbolic Experiment Sidecar
- **Target:** `v0.5.1` | **Status:** `IDEA`
- **Hypothesis:** Applied optimization papers (OGU/ARO benchmarks, LP/AARC/DP comparisons, two-sided `[L, U]` certificates, equation audits of prior papers) need a deterministic, receipt-signed experiment runner alongside `proof-run`, so tables/figures in `06_paper/` carry cryptographic hashes and reproducible replay commands just like Lean theorems.
- **Activation Trigger:** Paper 1 (OGU / Two-Stage ARO Bridge and Transfer Boundaries) requires manual stitching between Python benchmark outputs and `06_paper/` LaTeX/evidence bundles; the Ben-Tal–Nemirovski resource allocation instance is tracked separately as the calibration benchmark.
- **Proof-of-Value / Kill Criterion:** Run a sandboxed Python/HiGHS benchmark that emits a signed `experiment-receipt.json` (code SHA, dataset/param SHA, certified `[L, U]` intervals, CSV/PDF figure hashes) checked automatically by `pipeline-check` and cited verbatim in `paper-run`.
- **Scope / Risks:** `internal/pipeline`, `verification/oracles/`, `06_paper/`. Must keep numerical evidence strictly labeled as deterministic computation, never conflated with Lean kernel proof.

### B-04: AlphaEvolve-Style Construction & Counterexample Discovery
- **Target:** `v0.6.0` | **Status:** `IDEA`
- **Hypothesis:** An evolutionary program-search loop (LLM mutates candidate constructions/policies/lifting features/closure schedules in Python or Rust -> fast exact/LP/Z3 scorer evaluates the objective gap or counterexample margin -> island/archive selection keeps top elites) can *discover* new constants, tighter bounds, OGU closure schedules, lifted ADR features, and hard counterexamples before Lean formalization.
- **Prior Art:** DeepMind AlphaEvolve, FunSearch, OpenEvolve.
- **Activation Trigger:** Live Program B runs (`P5`–`P7`, `O8`) stall because the right policy structure, lifting feature set, or extremal counterexample is unknown a priori (cannot be guessed in 1–3 Strategist turns).
- **Proof-of-Value / Kill Criterion:** On 2 known hard benchmarks (e.g., recovering or improving an OGU closure schedule / `O2` lifted ADR feature family / `D1–D2` counterexample without being told the answer), the evolutionary loop beats random/single-shot LLM synthesis in <= 200 evaluations and hands a winning candidate that passes exact verification.
- **Scope / Risks:** New `discover-evolve` module running strictly inside `--network=none` sandboxed evaluators. Risk: reward hacking against the numerical scorer — mitigate by independent exact/rational verifier + Lean handoff.

### B-05: Cross-Run `Lemma Vault` & Multi-Day Blueprint Graph
- **Target:** `v0.6.0` | **Status:** `IDEA`
- **Hypothesis:** Promoting `Lemma Vault` from per-run storage (`runs/<id>/04_proof/`) to a versioned, kernel-audited domain library (`domains/<program>/vault/`) coupled with a persistent DAG of open/proved subgoals allows multi-day/multi-week campaigns on deep theorems where every completed leaf permanently strengthens future runs.
- **Prior Art:** Lean Blueprint (FLT, PNT+), Harmonic Aristotle campaign libraries.
- **Activation Trigger:** Repeated runs in `ogu_aro` re-prove the same foundational lemmas or hit `max_waves` / `max_wall_minutes` while making steady partial progress across > 15 sublemmas.
- **Proof-of-Value / Kill Criterion:** Import verified lemmas from Run A into Run B automatically via `loogle-local` + audited `Solution.Vault.*` modules and measure >= 30% reduction in waves or wall-clock time to prove a dependent target theorem with zero soundness regressions.
- **Scope / Risks:** `internal/proof`, `internal/v6/verifier`, `verification/lean`. Must prevent circular imports, stale Mathlib pinning drift, and unverified helper leakage.

### B-06: Parallel Leaf Search Pool & Tree Search (MCTS / Best-of-N)
- **Target:** `v0.6.0` | **Status:** `IDEA`
- **Hypothesis:** Replacing single-stream sequential leaf attempts with budgeted parallel fan-out (multiple diverse tactic/blueprint branches across available inference backends — Colab `L4`/`T4`, frontier models, and local tactics — guided by verifier feedback and UCB/MCTS scoring) improves pass rate on deep `BOUNDED_MOONSHOT` leaves without needing an RL cluster.
- **Prior Art:** Seed-Prover multi-branch search, AlphaProof tree search.
- **Activation Trigger:** `proof-run` leaves fail primarily due to greedy commitment to one bad tactic/blueprint branch while alternate valid decompositions remain unexplored within budget.
- **Proof-of-Value / Kill Criterion:** On a fixed 10-leaf hard benchmark suite (stalled under sequential `v0.5.0`), parallel Best-of-N / tree search solves >= +20% more leaves per unit cost while respecting hard CU and token budgets.
- **Scope / Risks:** `internal/proof`, Colab lease/budget manager (`D-118` orphan-zero invariant must hold strictly under concurrency).

### B-07: Vault-Driven Few-Shot Retrieval (Lightweight TTRL Proxy)
- **Target:** `v0.7.0` | **Status:** `IDEA`
- **Hypothesis:** Retrieving top-K structurally similar verified proofs and simplified tactic traces from our own domain `Lemma Vault` (plus `proof-simplify` outputs) into Strategist/Formalizer/Colab Prover prompts captures a meaningful fraction of domain adaptation gains at near-zero cost compared to Test-Time RL.
- **Prior Art:** Retrieval-augmented theorem proving, AlphaProof TTRL (conceptual proxy).
- **Activation Trigger:** Domain `Lemma Vault` (`B-05`) reaches >= 50 kernel-verified domain theorems and Colab leaf provers still repeat avoidable Lean 4.35 / Mathlib API errors.
- **Proof-of-Value / Kill Criterion:** A/B test on 20 held-out domain leaves: vault-retrieved few-shot examples improve Pass@K by >= +10 percentage points over `loogle-local` alone, with zero context bloat regressions.
- **Scope / Risks:** `internal/proof/colab_sanitizer.go` (prompt budget and alpha-renaming discipline must remain fail-closed).

### B-08: Automated Definition Invention & Inductive Strengthening
- **Target:** `v0.7.0` | **Status:** `IDEA`
- **Hypothesis:** Allowing Strategist to propose auxiliary definitions, invariants, or strengthened inductive hypotheses — gated by automated `sublemma-falsify` (Z3/SymPy) before formalizing — unlocks theorems that cannot be proved by direct backward tactic search on the original statement alone.
- **Activation Trigger:** `BARRIER_REPORT.md` diagnostics on >= 3 open problems identify "missing intermediate abstraction / induction hypothesis too weak" as the primary blocker.
- **Proof-of-Value / Kill Criterion:** Solve >= 2 benchmark theorems specifically chosen to require a non-obvious strengthened invariant (unsolvable by direct `v0.5.0` tactics) while keeping `Challenge.lean` 100% immutable.
- **Scope / Risks:** `internal/proof`. Strict guard: auxiliary definitions live exclusively in `Solution/*` and never alter the frozen `Challenge.*` goal signature.

---

## Archive of Rejected Ideas

*(Empty — move any `SPIKE` that fails its kill criterion here with date, commit SHA, and measured failure mode.)*
