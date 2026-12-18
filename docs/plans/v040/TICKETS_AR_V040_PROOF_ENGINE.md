# Autoresearcher v0.4.0 — Atomic Implementation Tickets (`TICKETS_AR_V040_PROOF_ENGINE`, Revision 4)

- **Parent Spec:** `SPEC_AR_V040_PROOF_ENGINE.md` (Revision 4)
- **Repository:** `amidrent/autoresearcher`
- **Controller Compatibility:** Every `AllowedPaths` entry uses exact repository-relative filenames or directory prefixes ending in `/` (ZERO glob patterns). Parallel tickets (`V4-T02`, `V4-T03`, `V4-T04`) are **100% file-disjoint**. Every single ticket `V4-T01..V4-T07` compiles cleanly and passes its full offline L1 gate (`df3-l1-sandbox:local make verify-ci`, plus explicit supplemental offline pytest on `V4-T02` and `V4-T04` — `UA-02`) independently without weakening any existing test. Approved Revision 4 documents (with owner-locked Stage 4.5 reserve `Tier 1 <= 8m / Tier 2 <= 25m`, `V4-R3-01`) are materialized into `docs/plans/v040/` and verified with `make verify-public-hygiene`.

## Acyclic Package & Ticket Dependency DAG

```
V4-T01 (0.4.0.dev0 parity + internal/novelty/v3_auth.go [V4ProofMeta + V4LegacyRunAttestation] +
        auditor.lean --helper-mode [origin + expected-type + Steps 4-5] + internal/proof core:
        closed schemas, identity-pinned FS helpers, run_ledger.jsonl, host-wide <=3 Lean OS process
        authority [Slots 0-1 interactive 2-permit / Slot 2 batch 1-permit], Lemma Vault with
        expected-type auditor & collision-safe namespaces, full-generation two-phase commit
        [.commit_prev/ + .commit_journal.json], 2-stage AST type-pattern loogle-local)
   ├──► V4-T02 (Domain B Tooling: branch-aware APOLLO grind+positivity, Lean-to-solver translator
   │            + sandboxed sublemma_falsifier.py [z3/sympy/finite_grid <=15s + replay], minimal-Lake
   │            lean-lsp-mcp bwrap [--unshare-pid, -M 4096 -j 2, LEAN_LSP_MAX_OPEN_FILES=1,
   │            LEAN_MCP_SCRATCH_SLOTS=0, LEAN_REPL=false] + closed 6-tool non-scratch proxy +
   │            universal Pre-Elaboration Helper Screening Gate (MCP + batch APOLLO/Vault),
   │            CLI handler proof_tools.go + supplemental offline pytest)
   ├──► V4-T03 (Strategist-Authenticated Host Mid-Proof Retriever: internal/novelty/midproof.go
   │            [top-K + formal_conjectures + durable rate_state], internal/proof/retriever.go
   │            [.strategist_token auth + permanent .midproof.lock + pre-dispatch reservation +
   │            decoupled privacy denylist across all 5 sources + consulted/abandoned/used_in_winning_proof],
   │            CLI handler midproof.go)
   └──► V4-T04 (Stage 4.5 Proof Simplifier: skills/proof-simplify/SKILL.md, internal/paper/leanast.go
                AnalyzeSolutionBytes [repetition_group_count], upgraded compressor.py [--lean-root,
                --challenge-decl, --verify-timeout 480, fast single-file trials + 1 combined verify],
                internal/proof/simplify.go [shared .run_mutation.lock, Admitted() + authoritative gate,
                one-shot guard, unconditional <=120-char anti-golf + >=1 applied finding, monotonic
                best_verified, full-generation commit updating run_meta/proof_graph/provenance],
                CLI handler simplify.go + supplemental offline pytest)
           │
           ▼  (after V4-T01 + V4-T02 + V4-T03 + V4-T04)
        V4-T05 (Central CLI wiring cli.go + Makefile CI_PYTEST_STDLIB_TESTS + Domain A ar-proof-runner.py
                + trust-init [5 keys preserved + loogle-local index] + simplify.go runner wiring +
                Studio-compatible hints_boundary.go + RunMeta ,omitzero + shared .run_mutation.lock &
                upfront 3-family pigeonhole ban + C0 winning-citation completeness in Block 3
                [paper_orchestrator, paper, referee, paper_runner, paper_prompts, paper/schemas,
                paper/contour0] + proof-import bootstrap + test/fixture migrations)
           │
           ▼
        V4-T06 (Stage 4a->4b->4.5 proof-run orchestrator + Epoch+Reserve accounting [branch-local
                progress, Tier 1 <=8m / Tier 2 <=25m] + bounded recursive sorry splitter [depth<=3] +
                canonical branch_id-ordered deterministic Vault adjudication + controller Fast-Pass ACK
                + active hint triage with executable-plan structural diff + two-branch --recover over
                hash-chained run_ledger.jsonl + closed v0.4.0 live vs attested-archival pipeline-check)
           │
           ▼
        V4-T07 (docs/PIPELINE_V040.md, AGENTS.md, real host_lean [incl. /proc <=3 Lean OS process test]
                & .venv host pytest, 4-case mandatory D-118 live acceptance [Case 1 BSU Fast-Pass,
                Case 2 Quasar-GD via proof-import + proof-simplify, Case 3 BTN-STD-1 Stage 4b,
                Case 4 Clay BSD $1M clay-bsd-congruent-rank], version-only 0.4.0 stamp & post-install
                binary re-verify + ACCEPTANCE_MANIFEST.json)
```

---

## Ticket `V4-T01` — `0.4.0.dev0` Parity, v4 Ed25519 Domains, `auditor.lean --helper-mode`, `internal/proof` Core, Host-Wide `<= 3` Lean Authority, `Lemma Vault`, Full-Generation Commit & Type-Pattern `loogle-local`

- **Depends on:** none
- **AllowedPaths:**
  - `VERSION`
  - `pyproject.toml`
  - `internal/version/`
  - `internal/novelty/v3_auth.go`
  - `internal/novelty/v3_auth_test.go`
  - `internal/v6/verifier/auditor.lean`
  - `internal/v6/verifier/verifier.go`
  - `internal/v6/verifier/verifier_test.go`
  - `internal/proof/`
- **Scope:**
  1. Bump development version parity to `0.4.0.dev0` across `VERSION`, `pyproject.toml`, and `internal/version/version.txt` (`go generate ./internal/version`).
  2. Add v4 Ed25519 domain helpers in `internal/novelty/v3_auth.go` (using exact existing 5 keys — ZERO new keys!): `V4ProofMeta` (`sweep.ed25519`, `"autoresearcher/v4/proof-meta/v1\x00"`), `V4RunLedger` (`sweep.ed25519`, `"autoresearcher/v4/run-ledger/v1\x00"`), and `V4LegacyRunAttestation` (`owner.ed25519`, `"autoresearcher/v4/legacy-run/v1\x00"` — `RC-03`, `RC-10`, `RG-10`).
  3. Extend `internal/v6/verifier/auditor.lean` with `--helper-mode --decl <DeclName> --expected-type-file <stub.lean>`: preserves Step 2 (exact origin in `Solution.Vault.<slug>` & `thmInfo` kind), Step 3 (alpha-equivalent type & universe parameters against expected obligation stub!), AND Steps 4–5 (local + transitive closure audit), emitting `V6_HELPER_AUDIT_OK|decl=<name>|axioms=<list>`; export `verifier.VerifyHelper(ctx, HelperOptions)` in `verifier.go` (`RG-06`).
  4. Create acyclic `internal/proof/` (MUST NOT import `internal/pipeline` or `internal/cli`):
     - Closed strict-decode (`novelty.Decode`) DTOs (`ProofGraph` with `graph_version`, `checkpoint_event`, prerequisite `deps[]`, required `node_revision` + `lean_statement_sha256` on EVERY node, `live_source_path`, `source_sha256`, Studio `LeanNode` projection — `RG-09`, `UA-01`; `ObstructionEvent`, `SubLemmaCheckSpec`, `SubLemmaScreenRecord`, `BlueprintPlan` with `hint_plan_bindings[]` and mandatory `query_dispositions[]`, `SimplifyState`, `SimplifyFindings`, `SimplifyReceipt`, `CitationsTrace`, `ProofProvenance` binding `ledger_head_seq` + `ledger_head_sha256`, `RunLedgerEntry` hash-chained `seq` + `prev_entry_sha256`, `LegacyRunAttestation` binding `source_authoritative` + `source_prover_family` + `source_contributing_families[]` + `source_solution_sha256`).
     - Identity-pinned filesystem helpers (`os.OpenRoot`, `O_DIRECTORY|O_NOFOLLOW`, `Uid == geteuid()`, `Nlink == 1`, post-open `os.SameFile` — `RG-01`) + append-only `flock` logs (`obstructions.jsonl`, `falsify_log.jsonl`, strictly append-only hash-chained `run_ledger.jsonl`).
     - **One Env-Immutable Host-Wide Lean OS Process Authority (`semaphore.go`):** resolved strictly from `/etc/passwd` via `os/user.LookupId(strconv.Itoa(os.Geteuid())).HomeDir` -> `<passwd_homedir>/.local/state/autoresearcher/lean-budget-<euid>/` (`0700`, `O_NOFOLLOW`, immune to `XDG_RUNTIME_DIR`, `HOME`, `TMPDIR`, and `--trust-dir`, ZERO production env override; unit tests pass `NewBudgetAtDir(t.TempDir())`), 3 process permits (`slot-0`, `slot-1`, `slot-2`): interactive `lean-lsp-mcp` (6-tool non-scratch, serialized 1-in-flight request) acquires **2 permits (`0+1`)**, batch Lean acquires **1 permit (`2` first, then `0..1`)**, released ONLY after `bwrap --unshare-pid` termination+reap (`RC-02`).
     - **Shared `Lemma Vault` (`vault.go`):** `.vault.lock`, calls `verifier.VerifyHelper` (permit `2`), collision-safe module/namespace `<slug>_<sha8>` assigned BEFORE verification (`RG-06`), immutable `.lean` + `receipts/<slug>-<sha8>.json` + atomic `index.json`, `VendorVaultIntoBranch` copying into `Solution/Vault/`.
     - **Full-Generation Crash-Safe Two-Phase Commit & Shared Reader Lock (`commit.go`):** exclusive `flock(LOCK_EX)` for writers and shared `flock(LOCK_SH)` helper for readers on `04_proof/.run_mutation.lock`; snapshots ALL previous generation files into `.commit_prev/` (NEVER copying or truncating append-only `run_ledger.jsonl`!), stages ALL new files into `.commit_staged/` (with `proof_provenance.json` binding `ledger_head_seq` + `ledger_head_sha256`), writes `.commit_journal.json` (`prepared` -> swap -> `committed` -> cleanup), and implements `RecoverCommit(runRoot)` restoring complete coherent Generation X (verifying against the intact append-only `run_ledger.jsonl` even after subsequent signed `simplify_*` records! — `RG-03`).
     - **Two-Stage Offline Type-Pattern `loogle-local` (`local_loogle.go`):** pure-Go SQLite FTS5 prefilter + Lean type-AST structural/metavariable unifier (`(?a → ?b) → List ?a → List ?b`, zero new `go.mod` deps, zero network — `V4-R1-02`).
- **Tests & Completion Criteria:**
  - Unit tests (`internal/novelty/v3_auth_test.go`, `internal/v6/verifier/verifier_test.go`, `internal/proof/*_test.go`): v4 signing/verification (incl. hash-chained `run_ledger.jsonl`), identity-pinned symlink/hardlink/concurrent-replacement rejection (`RG-01`), env-immutable `/etc/passwd` semaphore partitioning across distinct `XDG_RUNTIME_DIR`/`HOME`/`--trust-dir` (never >3 permits; batch never starved — `RC-02`, `F8`), `Lemma Vault` rejection of wrong-type `True` theorem / transitive `ofReduceBool` / namespace collisions (`F10`), full-generation commit crash-recovery after appended signed `simplify_launch` ledger entries + shared `LOCK_SH` reader sync (`RG-03`), `loogle-local` positive + negative directional/repeated-metavariable unification tests (`V4-R1-02`), and multi-checkpoint Studio `LeanIndex.Sources[file]` projection fixture (`UA-01`).
  - `make verify-ci` PASS inside `df3-l1-sandbox:local`.

---

## Ticket `V4-T02` — Domain B Tooling Stack (Branch-Aware `APOLLO`, Lean-Bound `sublemma_falsifier.py`, Minimal-Lake `lean-lsp-mcp` & Closed Positive-Allowlist Proxy)

- **Depends on:** `V4-T01` (runs strictly in parallel with `V4-T03` and `V4-T04`; ZERO edits to `cli.go` or `Makefile`!)
- **AllowedPaths:**
  - `engine/v6/apollo_cascade.py`
  - `engine/v6/lean_to_falsify.py`
  - `engine/v6/sublemma_falsifier.py`
  - `engine/tests/test_apollo_cascade.py`
  - `engine/tests/test_sublemma_falsifier.py`
  - `scripts/ar-lean-lsp-bwrap.py`
  - `internal/proof/lean_to_falsify.go`
  - `internal/proof/falsifier.go`
  - `internal/proof/falsifier_test.go`
  - `internal/proof/lsp_sandbox.go`
  - `internal/proof/lsp_sandbox_test.go`
  - `internal/proof/tool_proxy.go`
  - `internal/proof/tool_proxy_test.go`
  - `internal/cli/proof_tools.go`
  - `internal/cli/proof_tools_test.go`
- **Scope:**
  1. Upgrade `engine/v6/apollo_cascade.py`: `positivity` + Lean 4.35 `grind`, docstring-safe `_insert_probe_preamble`, persisted `import Mathlib.Tactic.Positivity` when `"positivity"` wins, and `repair_branch_file(..., challenge_path, solution_root, timeout=90.0)` compiling `Challenge.olean` + sibling modules in Domain B with explicit `partial_progress` vs `compiled_ok` (`RC-05`).
  2. Implement trusted deterministic Lean-to-solver translator (`internal/proof/lean_to_falsify.go` + `engine/v6/lean_to_falsify.py`) and `engine/v6/sublemma_falsifier.py`: minimal-root `bwrap --unshare-net --unshare-pid` invoking `/usr/bin/python3 -B -s` + RO `.venv` `site-packages` (`PYTHONPATH=/opt/venv-site`), `<= 15s` cap, `RLIMIT_AS=2 GiB`, canonical IR equivalence binding `lean_statement` to solver formula (mismatch -> `inconclusive_translation_mismatch`!), declared-variable check, single negation wrapper on `smt2_conclusion`, non-empty `finite_grid` check, and independent exact witness replay (`RG-05`, `F6`).
  3. Implement `scripts/ar-lean-lsp-bwrap.py`, `internal/proof/lsp_sandbox.go`, and Domain 0 Unix-socket proxy `internal/proof/tool_proxy.go`: minimal Lake staging (`moreServerArgs = ["-M", "4096", "-j", "2"]`, `LEAN_LSP_MAX_OPEN_FILES=1`, `LEAN_MCP_SCRATCH_SLOTS=0`, `LEAN_REPL=false`, `Challenge.olean`, resolved RO `.lake` verified inside trusted prefixes), **closed 6-tool non-scratch, non-probe positive allowlist** (`{lean_goal, lean_term_goal, lean_diagnostic_messages, lean_hover_info, lean_completions, lean_file_outline}` for formalizer/editor; 5-tool RO subset for `simplify-finder`; blocking `lean_multi_attempt`, `lean_declaration_file`, `lean_build`, `lean_run_code`, `lean_profile_proof`, `lean_redundant_hypotheses`, `lean_verify`, remote search BOTH in proxy AND via `LEAN_MCP_DISABLED_TOOLS`!), **serialized single-request dispatch** + `/proc` child-tree `<= 2` Lean process guard (`RC-02`), **universal `assert_static_safe` pre-screening on EVERY MCP call** (`RG-04`), **universal Pre-Elaboration Helper Screening Gate (`ScreenFileHelpersBeforeElaboration`)** checking exact `(helper_id, revision, lean_statement_sha256)` BEFORE BOTH interactive MCP AND batch `APOLLO`/`VerifyHelper` elaboration (`AD-03`), 2-permit (`0+1`) interactive lease released ONLY after `bwrap --unshare-pid` reap, and offline `loogle-local` dispatch.
  4. Implement Go bridge `internal/proof/falsifier.go` and CLI handlers `cmdSublemmaFalsify` & `cmdLoogleLocal` in `internal/cli/proof_tools.go`.
- **Tests & Completion Criteria:**
  - Offline tests: `make verify-ci` **AND** supplemental offline pytest `python3 -B -m pytest --require-complete -rs engine/tests/test_apollo_cascade.py engine/tests/test_sublemma_falsifier.py` inside `df3-l1-sandbox:local` (0 skips, collected count recorded — `UA-02`).
  - Covers: correct-hash deliberately-reversed symbolic conclusion rejected as `inconclusive_translation_mismatch` (`RG-05`), AST/undeclared-var/empty-grid/unreplayable-witness/`>15s` rejections, statement-modified helper edited with ZERO MCP calls intercepted & refuted BEFORE batch APOLLO/VerifyHelper (`AD-03`), closed 6-tool allowlist rejecting `lean_multi_attempt`/`lean_declaration_file`/`lean_profile_proof`/`lean_run_code` BEFORE any Lean invocation + universal static screen rejecting forbidden meta on ordinary diagnostics (`RG-04`), docstring-safe `positivity` persistence (`F6`, `F7`).

---

## Ticket `V4-T03` — Strategist-Authenticated Host `Mid-Proof Retriever` (`internal/novelty/midproof.go`, `internal/proof/retriever.go` & CLI Handler)

- **Depends on:** `V4-T01` (runs strictly in parallel with `V4-T02` and `V4-T04`; ZERO edits to `cli.go` or `Makefile`!)
- **AllowedPaths:**
  - `internal/novelty/midproof.go`
  - `internal/novelty/midproof_test.go`
  - `internal/proof/retriever.go`
  - `internal/proof/retriever_test.go`
  - `internal/cli/midproof.go`
  - `internal/cli/midproof_test.go`
- **Scope:**
  1. Implement `internal/novelty/midproof.go`: single-page top-K (`<= 15`) read-only retrieval across `loogle_mathlib4`, `arxiv_api`, `openalex_works`, `github_code`, and `formal_conjectures` (mapped explicitly to single `github_code` query on `repo:google-deepmind/formal-conjectures`, zero Stage-02 pagination overflow or `bsu-control` bilingual rejection!), extracting bounded `<= 2 KiB` abstracts/snippets, `ContainsSecret` redaction, and cross-process durable pacing in `<trust_dir>/rate_state/` (`V4-R1-10`, `RG-07`).
  2. Implement `internal/proof/retriever.go`: **ephemeral `04_proof/.strategist_token` role authentication** (rejected when missing/mismatched or post-terminal — `AD-01`), permanent `04_proof/.midproof.lock`, immutable `max_queries = min(persisted, flag)` (`1..12`), durable pre-dispatch `"reserved"` entry, **privacy denylist decoupled from `policy.AllowPrivate`** enforced by default across **ALL 5 sources including `loogle_mathlib4`** unless `problem.PublicBenchmark == true` (`AD-01`), sanitized `retrieved_refs/q-NNN.json` (zero `.lean` files), mandatory `ValidateQueryDispositions(deliveredIDs, dispositions)` enforcing every delivered `query_id` is classified `"used_in_plan"` or `"discarded"`, and `FinalizeWinningCitations` classifying `consulted | abandoned | used_in_winning_proof` (`RG-11`).
  3. Implement CLI handler `cmdMidproofLookup` in `internal/cli/midproof.go` requiring fresh live Stage 1–3 positive admission + `--strategist-token-file` + `--credentials-env` (for keyed sources).
- **Tests & Completion Criteria:**
  - Offline mock-HTTP tests: default production policy (`AllowPrivate=true`, `PublicBenchmark=false`) blocks unpublished Challenge identifiers on ALL 5 sources including `loogle_mathlib4`; missing/invalid/post-terminal `.strategist_token` produces 0 HTTP calls (`AD-01`); OpenAlex `>500` & GitHub `>30` top-K succeed; concurrent final-slot race & failed-dispatch charge retention; raised `--max-queries` clamped; `ContainsSecret` redaction; `consulted`/`abandoned`/`used_in_winning_proof` transitions (`F11`).
  - `make verify-ci` PASS inside `df3-l1-sandbox:local`.

---

## Ticket `V4-T04` — Stage 4.5 `Proof Simplifier` (`skills/proof-simplify/SKILL.md`, `AnalyzeSolutionBytes`, Upgraded `compressor.py`, Unconditional Anti-Golf & CLI Handler)

- **Depends on:** `V4-T01` (runs strictly in parallel with `V4-T02` and `V4-T03`; ZERO edits to `cli.go` or `Makefile`!)
- **AllowedPaths:**
  - `skills/proof-simplify/SKILL.md`
  - `internal/paper/leanast.go`
  - `internal/paper/leanast_test.go`
  - `engine/v6/compressor.py`
  - `engine/tests/test_compressor.py`
  - `internal/proof/simplify.go`
  - `internal/proof/simplify_test.go`
  - `internal/cli/simplify.go`
  - `internal/cli/simplify_test.go`
- **Scope:**
  1. Author custom domain skill `skills/proof-simplify/SKILL.md` inside `amidrent/autoresearcher` adapting the 2-step RO-Finder → Editor pattern across the 5 formal-math axes with closed `ar.simplify_findings.v1` contract and strict anti-golf rules.
  2. Add `paper.AnalyzeSolutionBytes(challengeBytes, solutionFiles)` in `internal/paper/leanast.go` measuring Solution-only `solution_loc`, `solution_decl_count`, `case_split_count`, and **`repetition_group_count`** (`>= 3` structurally similar lemmas `>= 8` LOC — `AD-04`, `RC-07`) with safe fallback.
  3. Upgrade `engine/v6/compressor.py`: forward `--lean-root`, `--challenge-decl`, and configurable `--verify-timeout` (default `480s` — `RC-06`, `V4-R2-02`); add real `stage2b_tactic_chain_simplify`, `stage4_prune_dead_private_decls`, and `stage5_prune_unused_imports` using fast single-file `bwrap` `lean` trial checks + **1 combined authoritative `verifier.Verify`** (falling back to per-stage bisect only on failure!).
  4. Implement `internal/proof/simplify.go`: acquires exclusive `flock(LOCK_EX)` on `04_proof/.run_mutation.lock`, enforces `06_paper/` & `07_referee/` absence, enforces Finder/Editor family `∈ run_meta.contributing_families`, enforces strict one-shot guard (`status == "pending" && !attempted`; crash restart recovers only — `RC-08`), sizes post-proof reserve per owner-locked `V4-R3-01` (`Tier 1 <= 8m` [`--verify-timeout 480s`], `Tier 2 <= 25m` across max 2 passes; Tier 1 timeout falls through to Tier 2 on baseline — `V4-R2-02`), appends signed `simplify_launch`/`simplify_rollback` records to `run_ledger.jsonl`, enforces **unconditional anti-golf gate** (zero added/modified lines `> 120` chars, non-increasing `<;>`/semicolons, `len(findings_applied) >= 1` with non-comment semantic diff — `UA-03`), monotonic `best_verified`, and **full-generation two-phase commit** updating `Solution/`, `audit-receipt.json`, `run_meta.json`, `proof_graph.json` (`graph_version++`), `simplify_receipt.json`, and `sweep.ed25519`-signed `proof_provenance.json` (`ledger_head_seq`/`ledger_head_sha256` — `V4-R2-03`, `RG-03`).
  5. Implement standalone CLI handler `cmdProofSimplify` in `internal/cli/simplify.go` enforcing full live positive admission (`Admitted() == true && !HardFail && < 24h`) AND authenticated `proof_provenance.json` (`authoritative == true` — `RG-02`).
- **Tests & Completion Criteria:**
  - Offline tests: `make verify-ci` **AND** supplemental offline pytest `python3 -B -m pytest --require-complete -rs engine/tests/test_compressor.py` inside `df3-l1-sandbox:local` (0 skips, collected count recorded — `UA-02`).
  - Covers: `AnalyzeSolutionBytes` repetition cluster & `Challenge.lean` exclusion, `compressor.py` `--challenge-decl` + `--lean-root` + `--verify-timeout` + fast trial + 1 combined verify, unconditional `>120`-char & comment-only diff anti-golf rejections (`UA-03`), Tier 1 timeout falling through to Tier 2, Tier 2 regression retaining Tier 1 (`tier1_only`), HOLD/REJECT/archival/non-authoritative/`06_paper/` rejections, full-generation crash recovery at every commit step (`F12`, `F13`).

---

## Ticket `V4-T05` — Central CLI & `Makefile`, Domain A `ar-proof-runner.py`, `trust-init`, `hints_boundary.go`, `proof-import`, Block 3 Multi-Family Ban & Shared Lock + Fixture Migration

- **Depends on:** `V4-T01`, `V4-T02`, `V4-T03`, `V4-T04`
- **AllowedPaths:**
  - `Makefile`
  - `internal/cli/cli.go`
  - `internal/cli/cli_test.go`
  - `internal/cli/simplify.go`
  - `internal/cli/trust.go`
  - `internal/cli/trust_test.go`
  - `internal/cli/pipeline.go`
  - `scripts/ar-proof-runner.py`
  - `scripts/ar-pc-runner.py`
  - `engine/tests/test_proof_runner.py`
  - `internal/paper/schemas.go`
  - `internal/paper/schemas_test.go`
  - `internal/paper/contour0.go`
  - `internal/paper/contour0_test.go`
  - `internal/pipeline/hints_boundary.go`
  - `internal/pipeline/hints_boundary_test.go`
  - `internal/pipeline/import.go`
  - `internal/pipeline/import_test.go`
  - `internal/pipeline/proof.go`
  - `internal/pipeline/paper.go`
  - `internal/pipeline/referee.go`
  - `internal/pipeline/paper_orchestrator.go`
  - `internal/pipeline/paper_orchestrator_test.go`
  - `internal/pipeline/paper_runner.go`
  - `internal/pipeline/paper_prompts.go`
  - `internal/pipeline/fixture_test.go`
  - `internal/pipeline/check_test.go`
  - `internal/pipeline/v3_test.go`
  - `internal/pipeline/controller_test.go`
  - `internal/pipeline/final_test.go`
  - `internal/pipeline/herdr_test.go`
  - `internal/pipeline/v4_family_test.go`
- **Scope:**
  1. Register `sublemma-falsify`, `loogle-local`, `midproof-lookup`, `proof-simplify`, and `proof-import` in `internal/cli/cli.go` (`cli_test.go` dispatch tests) and add all 4 new offline pytest suites (`test_apollo_cascade.py`, `test_compressor.py`, `test_sublemma_falsifier.py`, `test_proof_runner.py`) to `CI_PYTEST_STDLIB_TESTS` in `Makefile` (`UA-02`, `UA-05`).
  2. Implement Domain A runner `scripts/ar-proof-runner.py` (identity-pinned `rw_dir`/`tool_socket` verification, controller-assigned `controller_tab_id`, LLM network enabled, keys/credentials/observer/strategist tokens hidden, RO roles have ZERO Solution RW mounts, tabs retired in `finally`), upgrade `internal/cli/trust.go` to install `ar-proof-runner.py`, `ar-lean-lsp-bwrap.py`, shims `proof-{strategist,formalizer,simplify-finder,simplify-editor}-{openai,google}`, and build `<trust_dir>/mathlib-index/` preserving exact 5 `.ed25519` keys, and wire `internal/cli/simplify.go` to the installed shims!
  3. Implement trusted `autoresearcher proof-import --run-dir <dest> --source-run-dir <src> --trust-dir <trust>` (`internal/pipeline/import.go` + `internal/cli/pipeline.go`): authenticates `<src>` via valid `proof_provenance.json` (`authoritative == true`) OR valid `owner.ed25519`-signed `legacy_run_attestation.json` (`source_authoritative == true`), rejects `authoritative: false` (`--worker-cmd`) and forbids shrinking `contributing_families` (`RG-02`), runs fresh `verifier.Verify`, and initializes the **complete §8.3 Stage 4 bootstrap inventory** (including signed `run_ledger.jsonl` seq 1 `import_event`, empty `falsify_log.jsonl`, empty `obstructions.jsonl`, valid empty `lemma_vault/index.json`, `simplify_state/receipt` `pending && !attempted`, `proof_graph.json`, `guard_state.json`, `run_meta.json`, `proof_provenance.json` — `RC-09`, `V4-R2-03`).
  4. Port `Research Studio v2`-compatible `internal/pipeline/hints_boundary.go` (single `hintsMu`, unknown/premature ACK rejection, controller-owned Fast-Pass ACK ingestion — `RG-08`).
  5. Update `RunMeta` (`,omitzero` on 4 new fields; migrate `!=` in `controller_test.go`/`final_test.go` to `reflect.DeepEqual`), update `fixture_test.go` (`proofFixture`) to provision `sweep.ed25519` + signed `proof_provenance.json` + hash-chained `run_ledger.jsonl` (and `owner.ed25519` `legacy_run_attestation.json` for historical archive fixtures!), validate `proof_provenance.json` whenever present + §4.1 family table in `proof.go`, acquire `04_proof/.run_mutation.lock` & enforce upfront 3-family pigeonhole preflight in `paper_orchestrator.go:openPaper/initialize()` BEFORE creating `06_paper/`, ban ALL `contributingFamilies()` across `paper.go`, `referee.go` (`independentV1` distinct-family check + `readReview`), and `paper_runner.go` (`actor`, `assess`, `routeInitial`), bind `CitationsTraceSHA256` (`omitzero`) into `ReviewBindingsV2` + `paper_runner.go` + `ar-pc-runner.py` + `paper_prompts.go` (`bibliographic_mention`-only rule), and verify in BOTH `internal/paper/contour0.go` AND `internal/pipeline/referee.go:checkCitations` that every `used_in_winning_proof` external source exists in `references.bib` AND has `>= 1` actual manuscript `\cite{}` occurrence in `paper.tex` (`RG-11`, `RC-10`).
- **Tests & Completion Criteria:**
  - All existing + new tests pass `make verify-ci` cleanly inside `df3-l1-sandbox:local` (zero weakened assertions!).
  - Covers: Domain A isolation & identity-pinned bind checks (`F5`), 5-key `trust-init` preservation, `proof-import` full bootstrap inventory passing `pipeline-check` + rejecting `authoritative: false` (`--worker-cmd`) + preserving 2-family `contributing_families` through `proof-import -> proof-simplify -> paper-run` preflight (`RC-09`, `RG-02`), all 6 §4.1 rows + upfront 3-family pigeonhole rejection with zero `06_paper/` created + uncited `.bib`-only `used_in_winning_proof` rejection (`F3`, `F4`, `RG-11`), `hints_boundary` concurrency & premature-ACK rejection (`F14`).

---

## Ticket `V4-T06` — Stage 4a → 4b → 4.5 `proof-run` Orchestrator, Recursive `sorry` Splitter, Deterministic Scheduler, `--recover` & Closed v0.4.0 `pipeline-check`

- **Depends on:** `V4-T05`
- **AllowedPaths:**
  - `internal/pipeline/controller.go`
  - `internal/pipeline/guard.go`
  - `internal/pipeline/worker.go`
  - `internal/pipeline/herdr.go`
  - `internal/pipeline/session.go`
  - `internal/pipeline/proof.go`
  - `internal/pipeline/check.go`
  - `internal/pipeline/scheduler.go`
  - `internal/pipeline/scheduler_test.go`
  - `internal/pipeline/proof_v4.go`
  - `internal/pipeline/proof_v4_test.go`
  - `internal/pipeline/v4_compat_test.go`
  - `internal/pipeline/fixture_test.go`
  - `internal/pipeline/check_test.go`
  - `internal/pipeline/v3_test.go`
  - `internal/pipeline/controller_test.go`
  - `internal/pipeline/controller_host_test.go`
  - `internal/pipeline/final_test.go`
  - `internal/pipeline/herdr_test.go`
  - `internal/cli/pipeline.go`
  - `internal/cli/pipeline_test.go`
- **Scope:**
  1. Implement deterministic **Adaptive Branch Scheduler** (`internal/pipeline/scheduler.go`): `<= 2` STANDARD / `<= 3` MOONSHOT caps, branch-local `branch_best_sorry` baseline & non-leading-branch epoch progress (`RC-04`), canonical `branch_id ASC` sequential Vault credit adjudication (`AW-02`), normalized `err_sig` (empty `err_sig` never prunes), total tie-break `(score DESC, sorry ASC, vault DESC, branch_id ASC)`, early pruning + reallocation, and live `04_proof/proof_graph.json` atomically published at **all 7 Q7 checkpoints** with strictly monotonic `graph_version`, `checkpoint_event`, required `node_revision` + `lean_statement_sha256` on EVERY node, `live_source_path`, `source_sha256`, and prerequisite `deps[]` (`RG-09`, `UA-01`).
  2. Implement full **`Stage 4a → 4b → 4.5` Orchestrator** (`internal/pipeline/proof_v4.go` & `controller.go`):
     - Owner-locked **Epoch Accounting + Post-Proof Stage 4.5 Reserve** (§3.1: `Tier 1 <= 8m` [`--verify-timeout 480s`], `Tier 2 <= 25m` across max 2 passes; Stage 4a in isolated `.branches/fast_pass/Solution/`).
     - **Bounded Recursive `sorry` Decomposition (`depth <= 3`, `AD-02`)** + universal Pre-Elaboration Helper Screening Gate BEFORE BOTH MCP AND batch `APOLLO`/`VerifyHelper` (`AD-03`, `RG-05`) + ephemeral `.strategist_token` Strategist-only `midproof-lookup` with mandatory `query_dispositions[]` (`AD-01`, `RG-11`) + branch-aware `APOLLO` + `Lemma Vault` vendoring + controller-owned Fast-Pass ACK recording + active checkpoint hint triage with executable-plan structural-diff validation (rejecting prose-only `pivot_branch`) & terminal hint folding (`RG-08`) + winner freeze & full-generation two-phase commit (`RG-03`) + mandatory Stage 4.5 + 5-section `BARRIER_REPORT.md`!
     - Strictly append-only hash-chained `04_proof/run_ledger.jsonl` + **two-branch fail-closed `proof-run --recover`** (pre-proof -> `interrupted`; post-proof crash during Stage 4.5 / mid-commit -> rolls back cleanly to Generation X, preserves irrevocable `status: "proved"`, passes `pipeline-check --through-stage 5`! — `RG-03`, `RG-10`).
     - Non-authoritative `--worker-cmd` seam (`authoritative: false`, migrating `controller_test.go`, `controller_host_test.go`, `internal/cli/pipeline_test.go` cleanly — `RC-10`, `RG-02`).
  3. Activate unconditional closed v0.4.0 **live vs attested-archival** `pipeline-check` Stage 4–5 validation in `internal/pipeline/{proof.go,check.go}` (`RC-03`, `RG-03`, `RG-09`): acquires shared `flock(LOCK_SH)` on `.run_mutation.lock`; live mode requires valid `proof_provenance.json` (`authoritative == true`) binding ALL terminal logs/receipts/vault/barrier + verifying hash-chained `run_ledger.jsonl` through `(ledger_head_seq, ledger_head_sha256)` + verifying exact `(node_id, node_revision, lean_statement_sha256)` resolution (rejecting stale-revision obstructions!); archival mode requires `owner.ed25519`-signed `ar.legacy_run_attestation.v1` when `proof_provenance.json` is absent!
  4. Update `proof-run` CLI flags in `internal/cli/pipeline.go`: `--fast-pass-minutes`, `--strategist-family`, `--max-midproof-queries`, `--credentials-env`, `--recover` (ZERO `--skip-simplify`!).
- **Tests & Completion Criteria:**
  - `scheduler_test.go` & `proof_v4_test.go`: `STANDARD` & `MOONSHOT` epoch ledgers (incl. non-leading branch progress & empty initial moonshot — `RC-04`), `>= 2`-level recursive `sorry` splitting (`AD-02`), statement-edited helper skipping MCP intercepted before batch APOLLO/VerifyHelper (`AD-03`), reversed-arrival duplicate Vault adjudication (`AW-02`), Fast-Pass immediate win transitioning hints `pending -> delivered -> acknowledged` + prose-only `strategy_summary` `pivot_branch` rejection (`RG-08`), simultaneous branch wins + edit-during-verify rejection + crash at `prepared` AFTER signed `simplify_launch` ledger entries recovering to Generation X passing `pipeline-check --through-stage 5` (`RG-03`), 3 recovery scenarios (pre-proof -> `interrupted`; post-kernel-PASS pre-commit; post-baseline-commit Tier 2 crash -> preserves `proved` & passes Stage 5 — `RG-10`), stale-revision obstruction rejection across validly signed logs (`RG-09`), and mandatory `query_dispositions[]` omission rejection (`RG-11`).
  - `v4_compat_test.go`: attested historical `v0.2.0`/`v0.3.0` archive PASSES; stripped 2-family v0.4.0 run sharing the same `Challenge.lean` FAILS CLOSED in BOTH live AND archival modes (`RC-03`, `F15`).
  - `make verify-ci` PASS inside `df3-l1-sandbox:local`.

---

## Ticket `V4-T07` — Host Sandbox Tests, `docs/PIPELINE_V040.md`, 4-Case Mandatory `D-118` Live Acceptance Suite & Final `0.4.0` Stamp

- **Depends on:** `V4-T06`
- **AllowedPaths:**
  - `VERSION`
  - `pyproject.toml`
  - `internal/version/`
  - `docs/PIPELINE_V040.md`
  - `docs/plans/v040/`
  - `AGENTS.md`
  - `internal/proof/host_lean_test.go`
  - `internal/pipeline/v4_host_test.go`
  - `engine/tests/test_v4_host_tools.py`
- **Scope:**
  1. Write `docs/PIPELINE_V040.md` documenting the Stage 4a → 4b → 4.5 Proof Engine, two-domain sandbox topology, Epoch+Reserve accounting, `loogle-local`, `midproof-lookup`, `sublemma-falsify`, `proof-import`, `proof-simplify` (`skills/proof-simplify/SKILL.md`), `proof_provenance.json`, `legacy_run_attestation.json`, `proof_graph.json`, `hints.jsonl`, and `--recover`; update `AGENTS.md`.
  2. Add real host tests in `internal/proof/host_lean_test.go` (`F7`), `internal/pipeline/v4_host_test.go` (`//go:build host_lean`), and `engine/tests/test_v4_host_tools.py` verifying real `bwrap` execution of: `.venv` `z3`/`sympy` falsifier + Lean translator + replay + `15s` kill; `lean-lsp-mcp` on minimal Lake staging (`Challenge.olean`, `moreServerArgs = ["-M","4096","-j","2"]`, `LEAN_LSP_MAX_OPEN_FILES=1`, `LEAN_MCP_SCRATCH_SLOTS=0`, `LEAN_REPL=false`, closed 6-tool non-scratch allowlist rejecting `lean_multi_attempt`/`lean_declaration_file`/`lean_run_code`, universal static screen, 0 network); **host-wide `<= 3` Lean OS process cap verified via real `/proc` PID/process-tree inspection during multi-file MCP switching concurrent with batch `verifier.Verify` AND across two independent processes with DIFFERENT `XDG_RUNTIME_DIR`/`HOME`/`--trust-dir`** (`RC-02`); branch-aware `APOLLO` (`grind` + `positivity` + partial progress); `auditor.lean --helper-mode` expected-type & axiom audit + vendoring; full-generation `.commit_prev/` crash recovery coherent with append-only `run_ledger.jsonl` + Zero-Drift rollback preserving `proved`; and attested archival `pipeline-check --through-stage 7` on historical `BSU T-1`.
  3. Install upgraded runners & `loogle-local` index via `trust-init` (exact 5 `.ed25519` keys preserved) and execute all **4 mandatory live `D-118` acceptance cases** (§10.3 manifest) on the frozen `0.4.0.dev0` binary:
     - **Case 1:** Clean `BSU T-1`/`T-2` Stage 4a Fast Pass `<= 300 s` (empty initial `Solution/`, zero Stage 4b dispatch).
     - **Case 2:** Clean `/tmp` scratch `wave3a-quasar-gd` (`9` modules, `1,937 LOC`) via fresh live admission + `owner.ed25519`-attested source + `proof-import --source-run-dir` (full §8.3 bootstrap inventory) + `proof-simplify` (`--verify-timeout 480`) with `len(findings_applied) >= 1` semantic diff, strict Tier 2 reduction, unconditional `<= 120`-char anti-golf PASS, `comparator_pass && leanchecker_pass`, `pipeline-check --through-stage 5 PASS`.
     - **Case 3:** Fresh live Ben-Tal–Nemirovski `BTN-STD-1` (full Stage 01–03 admission, `--fast-pass-minutes 1`) exercising live Stage 4b `hints.jsonl` (`queued -> delivered -> acknowledged` + verified executable-plan structural diff, NOT prose-only `strategy_summary`), **`>= 3` DISTINCT `graph_version` checkpoint states** of `proof_graph.json` (`v1 < v2 < v3`, distinct SHA-256s, real node transitions) resolving bytes & spans cleanly through Studio's `LeanIndex.Sources[file]` projection (`UA-01`), live Strategist-authenticated `midproof-lookup` (`citations_trace.json` + `query_dispositions[]`), and verified `0-sorry` proof.
     - **Case 4:** Fresh live $1,000,000 Clay Millennium **`clay-bsd-congruent-rank`** (frozen weak-BSD / Tunnell-converse statement on $E_n : y^2 = x^3 - n^2 x$ with source SHA-256/pages, full live Stage 01–03 admission, `<= 90 min`, `<= 3` waves) exercising **`>= 1` real executed Lean-bound check with `solver_backend ∈ {"z3", "sympy"}`** (`sandbox_enforced: true`, NOT solely `finite_grid` or `unsupported_abstract` — `UA-03`) in `falsify_log.jsonl`, real prune & budget reallocation, observed `/proc` `max_concurrent_lean_procs <= 3`, `>= 1` verified partial lemma in `04_proof/lemma_vault/`, and complete 5-section `BARRIER_REPORT.md` (or novel verified progress).
  4. ONLY AFTER all 4 cases pass: apply strictly version-only stamp (`0.4.0` in `VERSION`, `pyproject.toml`, `internal/version/version.txt`, verified by `git diff <dev0_sha>..<final_sha>`), rebuild static `bin/autoresearcher`, re-run `df3-l1-sandbox:local make verify-ci`, `go test -tags=host_lean -race ./...`, `.venv/bin/python -B -m pytest --require-complete -rs engine/tests/test_v4_host_tools.py`, `make verify-public-hygiene` (`0` violations), and live post-install binary smoke checks (§10.4), persisting `ACCEPTANCE_MANIFEST.json`.
- **Tests & Completion Criteria:**
  - Complete `ACCEPTANCE_MANIFEST.json` binding version-only diff, final `bin/autoresearcher` & installed runner SHA-256s, collected test counts (0 skips), and all 4 live case receipts.
  - Explicit owner `ACCEPTED` sign-off requested via `AskUserQuestion` before any push/tag/release.
