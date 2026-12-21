# Atomic Tickets: Autoresearcher `v0.5.0` Wave 3 (`W3-T01` – `W3-T05`)

- **Spec Reference:** `SPEC_AR_V050_W3_SIMPLIFY_ARO_DOCX_STUDIO.md` (Revision 5)
- **Repository:** `autoresearcher`
- **Base SHA (`W3-T01..W3-T03`):** `a31f1247f6162e68843d737608882d35294d1ce7` (`0.5.0.dev1`)
- **Rule (`D-103`):** Each ticket runs in its own isolated git worktree, strictly respects `AllowedPaths`, passes offline Docker L1 `make verify-ci` (`df3-l1-sandbox:local`, run sequentially), and passes dual blind cross-family Stage 5 `5A+5B` review.

---

## Ticket `W3-T01` — Stronger `Stage 4.5 Simplifier` (`D3b`, `> 500 LOC` Pass-2 & Mechanical Private-Only Folding)

- **Priority:** P0 (Independent — zero overlap with `W3-T02`, `W3-T03`, and Wave 2)
- **Depends On:** Base `a31f124`
- **Parallelizable With:** `W3-T02`, `W3-T03`, Wave 2
- **Worker Model:** `opencode-go/deepseek-v4.1-flash`
- **AllowedPaths:**
  - `internal/proof/simplify.go`
  - `internal/proof/simplify_test.go`
  - `internal/pipeline/simplify_w3_test.go` (new — downstream Stage 4/5 replay verification)
  - `skills/proof-simplify/SKILL.md`
- **Requirements:**
  1. Preserve `triggerTier2(m paper.SolutionMetrics)` (`SolutionLOC > 300 || CaseSplitCount >= 12 || RepetitionGroupCount > 0`).
  2. Freeze `entryLOC := s.receipt.Tier2LOCBefore` (post-Tier-1 measurement) and update `secondPass(promoted bool, entryLOC, before, after int, remaining time.Duration) bool`:
     - Require `promoted && remaining >= verifyReserve && after < before`.
     - For `entryLOC > 500`: return `(before-after)*50 >= before || (before-after) >= 15` (no `after > 300` veto!).
     - For `entryLOC <= 500`: return `after > 300 && (before-after)*10 >= before`.
  3. Preserve existing declaration-count-only promotion metric (`after.SolutionLOC == before.SolutionLOC && after.SolutionDeclCount < before.SolutionDeclCount`) and atomic pass-1 retention on pass-2 failure (Zero-Drift, anti-golf, timeout/budget, empty findings, or no gain), without inventing new ledger events.
  4. Mechanically enforce private-only folding in `antiGolf` via `protectedPublicDecls(files)` alongside existing `publicSurface`: key every non-private declaration by `(d.File + "\x00" + d.Name)`, fingerprint `theorem`/`lemma` by canonical `d.Signature`, fingerprint `def`/`abbrev`/`structure`/`class`/`inductive`/`instance`/`opaque` by comment-stripped whitespace-normalized full declaration span (`d.LineStart..d.LineEnd`), and require `maps.Equal(beforeProtected, afterProtected)` (forbidding deletion, rename, move, visibility change, signature/body/field mutation, AND newly introduced public helpers!).
  5. Update `skills/proof-simplify/SKILL.md` unconditionally with private-only structural folding guidance (`private` 1-use inlining, factoring repeated blocks into `private lemma`s, `grind`/`nlinarith`/`positivity` upgrades) while preserving all public anti-golf protections.
- **Verification & Acceptance Tests:**
  - `simplify_test.go`: full-argument `secondPass` boundary table (`entryLOC=500` vs pre-Tier-1 `550`, `501 -> 490/491`, `600 -> 300` at `verifyReserve` and `verifyReserve-1ns`, `1937 -> 1922/1923`); pass-1 promoted + pass-2 kernel rejection / anti-golf rejection / deadline exceeded / empty findings / declaration-only pass-2 gain; negative anti-golf tests for inferred-type `def` body mutation (`def helper := (1 : Nat)` → `true`), `structure` field mutation, public `def` deletion, public helper extraction, signature mutation, `protected` visibility mutation; positive private folding + existing `TestSimplifyModulePrivateBridges`.
  - `internal/pipeline/simplify_w3_test.go`: real `pipeline.Check(..., ThroughStage: 5)` against a generation with pass-1 promoted + pass-2 `simplify_rollback` ledger entry committed cleanly.
  - Offline Docker L1 `make verify-ci` EXIT 0.

---

## Ticket `W3-T02` — Offline `ARO` Numerical Benchmark (`ar-aro-bench.py`), `AroBenchOracle` & Closed Table Coverage

- **Priority:** P0 (Independent of `W3-T01` and `W3-T03`; zero Go/Python overlap with Wave 2)
- **Depends On:** Base `a31f124`
- **Parallelizable With:** `W3-T01`, `W3-T03`, Wave 2
- **Worker Model:** `openai/gpt-6.3-astra`
- **AllowedPaths:**
  - `scripts/ar-aro-bench.py` (new)
  - `engine/tests/test_aro_bench_unit.py` (new — pure-stdlib for Docker L1)
  - `engine/tests/test_aro_bench_host.py` (new — host `.venv` HiGHS LP/MILP tests)
  - `internal/paper/schemas.go`
  - `internal/paper/contour0.go`
  - `internal/paper/contour0_test.go`
  - `internal/paper/pdflint.go`
  - `internal/paper/pdflint_test.go`
  - `internal/pipeline/paper.go`
  - `internal/pipeline/paper_orchestrator.go`
  - `internal/pipeline/paper_prompts.go`
  - `internal/pipeline/v3_test.go`
  - `internal/pipeline/paper_orchestrator_test.go`
  - `internal/tablecheck/check.go`
  - `internal/tablecheck/check_test.go`
  - `Makefile` (ONLY add `engine/tests/test_aro_bench_unit.py` to `CI_PYTEST_STDLIB_TESTS`)
- **Requirements:**
  1. Implement `scripts/ar-aro-bench.py` solving the frozen 6-instance (`I1..I6`, exact vertex counts `4, 8, 24, 12, 48, 24`, zero truncation!) multi-stage robust capacity/inventory **minimization** problem across all 5 exact policies (`static_ro`, `adr` with lower-triangular $W$ including diagonal, full-information `k_adapt` $K=2$ MILP, `ccg` exact separation, `ou_aro` causal non-anticipative LP) using `HiGHS` (`threads=1`), explicit non-`assert` fail-closed exit-2 checks (`OPTIMAL`, finite, residual `< 1e-7`, exact dominance hierarchy, strict recourse gain), lazy `scipy`/`numpy` imports with pure-stdlib `--self-test`, and deterministic canonical `ar.metrics.v1` JSON (`producer: "aro-bench"`, `scalars: []`, zero timings in `table_metrics.json`, `-B` == `-B -O` byte-identical).
  2. Pin `AroBenchOracle = "aro_bench_oracle"` and immutable `AroBenchScriptSHA256` + `IsAuthorizedAroBenchSHA256` in `internal/paper/schemas.go` (preserving exact `TableReplayRecord` wire schema without adding `ProducerScript` to `TableReplayRecord`!). Add L1 test `TestAroBenchScriptSHA256MatchesRepo`.
  3. Extend `ToolOptions` (`pdflint.go`) with `RepoRoot` and `VenvSitePackages` (descriptor-pinned non-symlink `--ro-bind-fd` read-only mount, `PYTHONPATH=/opt/site-packages`, `PYTHONHASHSEED=0`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `HIGHS_THREADS=1`, `--unshare-net`, `--clearenv`). Execute dual `-B` and `-B -O` replay in `contour0.go` ONLY after verifying `sumBytes(script) == AroBenchScriptSHA256` and verifying `metrics.Digest == AroBenchScriptSHA256`.
  4. Wire `AroBenchOracle` using the single admission-compatible helper **`isAroBenchProblem(p)`** (`p.DomainProfile == "optimization"` AND token regex `(?i)(?:^|[^a-z])aro(?:[0-9]+)?(?:$|[^a-z])` matching `p.RunID` or `p.ProblemID`, compatible with live `novelty.Profile("track4", "optimization")`!) identically across `draftOracle()` (`paper_prompts.go`, returning `(*tablecheck.Metrics, error)` failing closed on error, checking **`isAroBenchProblem(p.problem)` FIRST before builtin `"bsu-t1-noisy-adr"` / `"star-convex"` substring matching**!), `paperTables(tex, p.problem)` (`paper_orchestrator.go`), `checkOracles()` (`paper.go`, extending optimized-digest check to `AroBenchOracle`), and `authorizeOracle()` (`paper.go`, using `shaPattern` and `IsAuthorizedAroBenchSHA256` offline without checkout or Python!).
  5. Enforce closed `aro-bench` table coverage in `internal/tablecheck/check.go` (`tab:aro-bench`, exact 8 headers, exact 6 rows `I1..I6`, `len(scalars) == 0`, rejecting any extra numeric row/column/swapped header/duplicate key/unaccounted scalar).
- **Verification & Acceptance Tests:**
  - `contour0_test.go`, `pdflint_test.go`, `v3_test.go`, `paper_orchestrator_test.go`, `check_test.go`: end-to-end production test starting from real `admission.LoadProblem` + `Problem.ToCandidateManifest()` (`Track: "track4"`, `DomainProfile: "optimization"`, `ProblemID: "btn-aro2-ellipsoidal-aarc"`) → `draftOracle()` → `paperTables()` → Contour 0 `AroBenchOracle` replay → offline `pipeline.Check(..., ThroughStage: 7)` from a directory without source checkout; **mixed-identifier collision regression test (`RunID: "2026-12-star-convex-aro2"`, `ProblemID: "btn-aro2-ellipsoidal-aarc"`) proving `draftOracle()` selects `AroBenchOracle` over builtin `"star-convex"` consistently with `paperTables()`/`authorizeOracle()`**; negative tests rejecting non-ARO optimization runs (`parabolic-gd`, `btn-std1-conic-aarc`), wrong `DomainProfile`, coordinated wrong-script-SHA, `-B`/`-B -O` mismatch, symlinked `VenvSitePackages`, missing dependency, extra row/column/swapped header/fabricated scalar, and verifying historical receipt compatibility.
  - `test_aro_bench_unit.py` (in `Makefile` `CI_PYTEST_STDLIB_TESTS`, asserting exact vertex counts `4, 8, 24, 12, 48, 24` and ADR diagonal timing) + `test_aro_bench_host.py` (live HiGHS LP/MILP + `-B` == `-B -O` + non-optimal/infeasible/non-finite negative checks).
  - Offline Docker L1 `make verify-ci` EXIT 0.

---

## Ticket `W3-T03` — Sealed-Run `LaTeX -> .docx` Export (`autoresearcher export-docx`)

- **Priority:** P0 (Independent of `W3-T01` and `W3-T02`; `AcquireRunMutationShared` left 100% untouched!)
- **Depends On:** Base `a31f124`
- **Parallelizable With:** `W3-T01`, `W3-T02`, Wave 2
- **Worker Model:** `openai/gpt-6.3-astra`
- **AllowedPaths:**
  - `internal/proof/commit.go` (ONLY add `AcquireRunMutationReadOnly` — NEVER weaken `AcquireRunMutationShared`!)
  - `internal/proof/commit_test.go` (reader-first missing-lock concurrency regression for `AcquireRunMutationShared` + zero-mutation test for `AcquireRunMutationReadOnly`)
  - `internal/pipeline/export_bundle.go` (new — immutable Stage-7-verified `ExportBundle` handoff)
  - `internal/pipeline/export_bundle_test.go` (new — real Stage 7 v3, `AW-01` owner-override, legacy-rejection, tampered-snapshot tests)
  - `internal/exportdocx/export.go` (new)
  - `internal/exportdocx/validate.go` (new)
  - `internal/exportdocx/export_test.go` (new)
  - `internal/cli/export_docx.go` (new)
  - `internal/cli/export_docx_test.go` (new)
  - `internal/cli/cli.go` (ONLY register `"export-docx"` subcommand & UsageText line)
- **Requirements:**
  1. Add `proof.AcquireRunMutationReadOnly` in `internal/proof/commit.go` (leaving `AcquireRunMutationShared` untouched!): acquires `LOCK_SH` if `.run_mutation.lock` exists; if absent, allows read-only access ONLY when the run is already sealed (`proof_provenance.json` present or non-writable `04_proof`) without `O_CREATE`.
  2. Implement `internal/pipeline/export_bundle.go` (`LoadVerifiedExportBundle`): runs the full Stage 1..7 verification sequence directly inside `export_bundle.go` under `proof.AcquireRunMutationReadOnly` (never editing `check.go` and never calling `Check()`), enforces strict effective allowlist `{READY_FOR_ARXIV, ARCHIVE_ONLY}` (direct `pc_decision.json` or authenticated `AW-01` terminal `owner_override.json`; rejects draft, `REVISE`, un-overridden `FATAL_REJECT`, and pre-v4 legacy runs), reads verified bytes strictly from sealed final-round snapshot (`07_referee/rounds/r<N>/snapshot/` + verified `BuildMetaV2.FigureInputs` with `O_NOFOLLOW` + `forbiddenTeX` re-screen), returning immutable `ExportBundle`.
  3. Implement `internal/exportdocx/export.go`: external pinned output parent (`proof.PinDir`), reject `--out` inside `--run-dir` or symlink/non-`.docx`, reject unsafe `--reference-docx`, commit compile-time `ApprovedPandocSHA256s` containing verified system `/usr/bin/pandoc` digest (`3dd273647f0265cb439f22976d5366a54b071a3783f6fec50838b47fb53d701b`, Ubuntu Noble `pandoc 3.1.3+ds-2`), open `pandoc` ONCE via `O_NOFOLLOW` FD and **unconditionally** require `fdSHA256 ∈ ApprovedPandocSHA256s` (optional `--pandoc-sha256` may ONLY narrow `ApprovedPandocSHA256s`, NEVER bypass it!), bind that exact FD via `--ro-bind-fd` into offline `bwrap --unshare-net` for BOTH `--version` and `.docx` conversion (`PATH=/usr/bin:/bin`, `120s` timeout, package-private test runner seam), run `ValidateDocx` + re-check `snapshotRunTree` equality **BEFORE** atomic publish to `--out`, emit closed `ExportReceipt` (`ar.export_docx.v1`).
  4. Implement `internal/exportdocx/validate.go` (pure Go): bounded ZIP (`<= 64 MiB`), `[Content_Types].xml` + `_rels/.rels` + `word/document.xml`, **unconditional** `>= 1` non-empty native OMML element (`oMath`/`oMathPara` in exact namespace `http://schemas.openxmlformats.org/officeDocument/2006/math`), actual non-heading rendered bibliography entries when `references.bib` has `>= 1` entries, paragraph-joined cross-reference checks across body/footnotes/headers/footers, `>= 90%` source-Cyrillic word coverage + `0` U+FFFD chars.
  5. Wire `autoresearcher export-docx` CLI in `internal/cli/export_docx.go` & `cli.go` (defaulting `--clearance-policy` to external trust root policy when omitted; supporting `--archive-manifest`, `--reference-docx`, `--pandoc-bin`, `--pandoc-sha256` narrowing flag, `--json`).
- **Verification & Acceptance Tests:**
  - `export_bundle_test.go` + `export_test.go` + `export_docx_test.go` + `commit_test.go`: reader-first `AcquireRunMutationShared` concurrency test, lockless sealed `AcquireRunMutationReadOnly` zero-mutation test, real Stage 7 v3 approved, `AW-01` terminal owner-override approved, pre-v4 legacy rejected, un-overridden `FATAL_REJECT`/draft/tampered TeX rejected, `--out` inside/symlinked into `--run-dir` rejected, executable-replacement pandoc SHA mismatch rejected, **matching unapproved executable + `--pandoc-sha256` pair rejected**, pre-publish drift leaves zero output, all validator positive/negative cases (zero-OMML rejected unconditionally, wrong math namespace, empty `<m:oMath>`, heading-only bib, split `??` across `<w:t>` runs, dropped Cyrillic, zip bomb).
  - Offline Docker L1 `make verify-ci` EXIT 0. (Host Stage 6 runs real pinned `/usr/bin/pandoc` `3dd27364...` inside `bwrap --unshare-net`.)

---

## Ticket `W3-T04` — Thin Research Studio v2 Projection (`FalsifyWarningProjection`, `CriticReviewProjection`, `OpenProverSummary`)

- **Priority:** P1 (Integrates cleanly AFTER Wave 2 `0.5.0.dev2` lands on local `main`)
- **Depends On:** Wave 2 (`0.5.0.dev2`)
- **Parallelizable With:** `W3-T01`, `W3-T02`, `W3-T03` (once Wave 2 lands)
- **Worker Model:** `openai/gpt-6.3-astra`
- **AllowedPaths:**
  - `internal/studio/scanner.go`
  - `internal/studio/scanner_test.go`
  - `internal/studio/server.go`
  - `internal/studio/server_test.go`
  - `apps/studio/src/model.ts`
  - `apps/studio/src/Worklog.tsx`
  - `apps/studio/src/Workspace.tsx`
  - `apps/studio/src/Inspector.tsx`
- **Requirements:**
  1. Project optional v0.5.0 artifacts via explicit allowlisted public DTOs (`FalsifyWarningProjection` with exact producer fields `defect_class` & `normalized_margin`, `CriticReviewProjection`, `OpenProverSummary`) with a separate bounded `<= 4 MiB` capture budget (never invalidating core stages on missing/malformed optional files; stripping signatures, tab IDs, raw payloads, and host paths).
  2. Map `falsify_warnings.jsonl` `StatementRef` via `proof_graph.json` (`mapped_decl` + superseded/unmapped handling) and unwrap `ProofEnvelope.Provenance.OpenProverModels` for `total_colab_cu`, `colab_calls`, `colab_verified_leaves` (handling `v1` provenance cleanly).
  3. Render thinly in `Worklog.tsx`, `Workspace.tsx` (actual Inspector panel), and `Inspector.tsx` without UI redesign.
- **Verification & Acceptance Tests:**
  - Go scanner & server tests: legacy `v0.4.0` absent files, real `proof.FalsifyWarning` fixture asserting non-empty `defect_class` and exact `normalized_margin`, `v0.5.0` critic reviews + open prover attribution across restarts/multiple repair rounds, malformed optional file does NOT mark Stage 4 invalid, unmapped/stale warning revision, raw signature/path scrubbing across detail/history/advisor endpoints.
  - `npm run build` / `tsc --noEmit` in `apps/studio/` PASS; offline Docker L1 `make verify-ci` EXIT 0.

---

## Ticket `W3-T05` — Final `0.5.0` Stamp & Frozen 4-Case Live `D-118` A/B Acceptance Harness

- **Priority:** P0 (Final Wave 3 convergence & release acceptance)
- **Depends On:** Wave 2 + `W3-T01`, `W3-T02`, `W3-T03`, `W3-T04`
- **Parallelizable With:** None
- **Worker Model:** `openai/gpt-6.3-astra`
- **AllowedPaths:**
  - `VERSION`
  - `pyproject.toml`
  - `internal/version/version.txt`
  - `internal/version/version_test.go`
  - `docs/plans/v050/SPEC_AR_V050_W3_SIMPLIFY_ARO_DOCX_STUDIO.md` (new)
  - `docs/plans/v050/TICKETS_AR_V050_W3_SIMPLIFY_ARO_DOCX_STUDIO.md` (new)
  - `docs/plans/v050/fixtures/case2b_btn_aro2.lean` (new or verify exact byte-identity if already committed by `W2-T01` — exact SHA-256 `fef359cdeabead03b6e80a886fe1152304dbc9c244434a15773d532bd88e0008`)
  - `docs/plans/v050/fixtures/case4_aro_moonshot.lean` (new — frozen SHA-pinned open ARO transfer subproblem `Challenge.aro_multistage_causal_transfer_hierarchy`, exact SHA-256 `149dc665617d54f39f787f289489288ce22a4b37cf38b01851fa66bd13060b03`)
  - `scripts/ar-v050-eval.py` (new)
  - `engine/tests/test_v050_eval.py` (new)
  - `Makefile` (add `engine/tests/test_v050_eval.py` to `CI_PYTEST_STDLIB_TESTS`)
- **Requirements:**
  1. Stamp **`0.5.0`** across `VERSION`, `pyproject.toml`, `internal/version/version.txt`, `internal/version/version_test.go`; materialize hygiene-clean Wave 3 spec & tickets into `docs/plans/v050/` (verified `0` violations under `verify_public_hygiene.py`).
  2. Guarantee committed `docs/plans/v050/fixtures/case2b_btn_aro2.lean` (`fef359cdeabead03b6e80a886fe1152304dbc9c244434a15773d532bd88e0008`) and `docs/plans/v050/fixtures/case4_aro_moonshot.lean` (`149dc665617d54f39f787f289489288ce22a4b37cf38b01851fa66bd13060b03`), and implement `scripts/ar-v050-eval.py` with closed evidence schema, integrated `HEAD` SHA binding, full Case 2(b) Stage 5 parent-theorem completion + authenticated `VerifiedLeafBindings` / `open_prover_attempt.artifact_sha256` / `colab_egress.jsonl` join (produced by Wave 2 `W2-T01`/`W2-T03`/`W2-T04`), and independent pass recomputation across all 4 frozen A/B cases + all 5 exact archival runs (`0` mutations).
- **Verification & Acceptance Tests:**
  - `test_v050_eval.py` (collected in `Makefile` `CI_PYTEST_STDLIB_TESTS`): positive + negative fixtures rejecting 8B-only evidence in Case 2(b) (including mixed 32B-attempt + 8B-solve run), **missing authenticated `VerifiedLeafBindings` / broken `artifact_sha256` join**, **resolved `32B` leaf inside a stopped/incomplete parent run (`Status != "proved"`)**, **substituted `case4_aro_moonshot.lean` bytes**, trivial Case 4 Vault lemma, stale/mixed-run/missing/altered evidence, non-zero exit on any failed case.
  - Offline Docker L1 `make verify-ci` EXIT 0, full host `-tags=host_lean -race`, host `.venv` pytest, live `scripts/ar-v050-eval.py` `passed: true`, outgoing range hygiene `0` violations.
