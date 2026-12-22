# Seven-stage research pipeline · v0.4.0 proof engine

This manual replaces Stages 4–5 and tightens the handoff to Block 3. Keep the [Stage 1–3 procedure](PIPELINE_V020.md#commands-and-stop-conditions) and the [Stage 6–7 paper and review procedure](PIPELINE_V030.md). A passing kernel check is not novelty clearance, owner attestation or permission to publish.

## Provision once, admit each run

Run from the checkout on Linux with working `bwrap`, `/proc`, the pinned Lean toolchain, prebuilt Mathlib, and a `.venv` containing `z3`, `sympy` and `lean-lsp-mcp`. Live turns also require `hc-space`, `hc` and authenticated providers. Set `R` to `runs/<id>` and `T` to an absolute private directory outside the run and checkout. Use owned directories, not symlinks. Never put credentials in the run.

```sh
L="$PWD/verification/lean"
P="$T/clearance-policy.json"
C="$T/credentials.env"
autoresearcher trust-init --dir "$T" --lean-root "$L"
# Provision C separately (0600). Health is not admission.
autoresearcher novelty-doctor --clearance-policy "$P" --credentials-env "$C" --domain all --json
autoresearcher loogle-local --trust-dir "$T" --lean-root "$L" \
  --query '(?a → ?b) → List ?a → List ?b' --limit 10
```

On upgrade rerun **without `--force`**. Preserve the policy and exactly five keys in `$T/keys/`: `owner.ed25519`, `sweep.ed25519`, `redteam-openai.ed25519`, `redteam-google.ed25519`, `redteam-anthropic.ed25519`. Use `0700` for private directories and `0600` for keys and policy. Stop on inconsistent material; `--force` rotates all five and replaces the policy. `trust-init` refreshes the review and proof runners, including `ar-proof-runner.py`, `ar-lean-lsp-bwrap.py` and the `proof-<role>-<family>` shims under `$T/runners/`.

`loogle-local` is offline. `$T/mathlib-index/` holds a SQLite index keyed by `lake-manifest.json` SHA-256. FTS5 narrows candidates; structural type matching checks arrow direction and repeated metavariables. The example matches `List.map`. If `trust-init` ran without `--lean-root` and Mathlib was absent, indexing was deferred. Once the pinned dependencies are ready, run `autoresearcher loogle-local --trust-dir "$T" --lean-root "$L" --build` instead of a query. Do not update dependencies during a run.

### Stage 0 · Bind literature to a problem

Start with an existing `01_intake/problem.json` (`ar.run.problem.v1`), before Stage 3. Pick **one** of these inputs for a fresh run. Linux `bwrap`, `pdfinfo` and `pdftotext` are required. No PDF is copied into the run.

```sh
# Offline by default. For a known public work, bind an exact ID to its local copy.
autoresearcher research-intake --run-dir "$R" --local-pdf "$PDF" --local-id "$CANONICAL_ID"
# Or scan a private folder, using this checkout's CLI (optional --binary PATH).
python3 -B scripts/ar-research-intake.py --problem "$R/01_intake/problem.json" --local-pdfs "$PDF_DIR" --offline
# Or opt into public registry queries and allowlisted open-access PDF downloads.
autoresearcher research-intake --run-dir "$R" --live --credentials-env "$C" --json
```

- `--local-pdf` is repeatable. `--local-pdfs` adds the directory's `.pdf` files in lexical order, non-recursively. If supplied, repeat `--local-id` once per local PDF in that order (`doi:`, `arxiv:` or `mathnet:`). Never infer a public ID from a filename. Unidentified PDFs are research context, **not** C1 mathematical citations. Missing or unsafe metadata is omitted, not guessed.
- `--live` uses the first four public search terms (or a public benchmark identifier), never the private statement or PDF text. It can be combined with local inputs. Registry and PDF requests time out after 15 and 30 seconds respectively, with a two-minute remote budget. Optional registry keys come only from the external `0600` file. Failures are reported on stderr. `02_novelty/novelty-clearance.json`, if present, or `--novelty-clearance FILE` supplies **hints only** after target and evidence digest checks. Stage 2 signatures and admission remain mandatory.
- For network-free replay, `--fixtures-dir DIR` replaces HTTP entirely. Supply `arxiv.xml`, `openalex.json`, `semantic_scholar.json`, `optimization_online.json` (raw API responses) and `<lowercase SHA-256 of the requested HTTPS URL>.pdf` per download. Missing fixtures never trigger live requests.
- At most 20 local PDFs are scanned, up to 200 physical pages each. `--max-pdfs` (default 5) and `--max-pages-per-pdf` (default 6) bound the selection. The extractor ranks definitions, lemmas, techniques, barriers and baseline bounds, folding whitespace only. These are quotations, **not proofs**. No usable passage means failure, never an empty summary.
- Freeze `01_intake/source_manifest.json` together with the `DATA_ONLY` `source_extracts.md` (≤24,000 UTF-8 bytes). Identical replays are safe; changed inputs require a fresh run. `--json` prints the manifest, including quotations: keep private runs and their output off Git. The scorecard pins the summary. The proof runner checks both files and mounts only the summary as read-only literature for the Strategist and Formalizer. Refresh installed runners via `trust-init` **without** `--force` before using this format.

`--topic` selects the separate draft scaffolder; it cannot enrich a frozen problem. Historical manual extracts remain readable without a sidecar.

Freeze `01_intake/{problem.json,Challenge.lean,source_extracts.md}` and the Stage 0 manifest when used. Run `novelty-check`, `falsify-run` and `admit`. Require the matching positive scorecard, no hard failure and unexpired live clearance (policy TTL at most 24 hours). `HOLD`, an archive replay or a Stage 3 prefix check alone cannot authorize compute. Start with clean Stages 4–5 and no `06_paper/` or `07_referee/`.

## Launch and read the result

```sh
autoresearcher proof-run --run-dir "$R" --clearance-policy "$P" --lean-root "$L" \
  --fast-pass-minutes 8 --max-midproof-queries 12 --credentials-env "$C" \
  --poll-interval 15s --json
# On proved only:
autoresearcher pipeline-check --run-dir "$R" --clearance-policy "$P" --through-stage 5 --json
```

`--telemetry-db FILE` is optional and must point outside the run. Telemetry is not proof evidence. `--worker-cmd` is a non-authoritative test seam, never a production runner. It cannot pass the live proof gate or authorize import or simplification.

| Result | Action |
|---|---|
| `0`, `proved` | Inspect the signed generation and check through Stage 5. |
| `3`, `budget_exhausted` or `barrier_documented` | Stop. Check through Stage 4 only. Retain `04_proof/BARRIER_REPORT.md`: budget and stopping condition, strategies attempted, obstructions, verified partial results, remaining goal and next steps. |
| `2` | Input, infrastructure or integrity failure. Diagnose before further work. For a crashed controller use recovery below, not a fresh launch over existing evidence. |

### Epoch accounting and routing

The frozen `budget_cap` applies to proof search. One wave is **one orchestration epoch**, reserved in the ledger before launch. A poll, a parallel branch, hint triage, lookup refinement or a recursive split is not another wave.

| Mode | Proof wall / waves / consecutive stalls | First step | Active portfolio branches |
|---|---|---|---|
| `STANDARD` | ≤240 min / ≤8 / ≤2 | 4a | ≤2 |
| `BOUNDED_MOONSHOT` | ≤90 min / ≤3 / exactly 1; `require_barrier_artifact_on_stop=true` | 4b immediately | ≤3 |

**4a · Fast Pass.** Wave 1 gives one Formalizer `04_proof/.branches/fast_pass/Solution/`. `--fast-pass-minutes` defaults to 8, clamped to 1–8 and the proof wall. On timeout stop model work; screen and harvest eligible helpers within the remaining wall. A miss does not charge a stall when at least two waves are allowed. Escalate only with budget left. At the wave cap a frozen clean attempt can still receive a final kernel check within the wall, not another model turn.

**4b · Blueprint Portfolio.** The read-only Strategist returns `ar.blueprint_plan.v1` with a prerequisite DAG, revisioned Lean statements and `falsify_spec` for each node. The controller allocates `b01`…`b99`, screens the plan, vendors verified helpers and gives each active Formalizer its own `04_proof/.branches/<id>/Solution/`. At the checkpoint, adjudicate in ascending `branch_id` order, regardless of finish order. This determines duplicate Vault credit and the first eligible winner.

- Screen planned, recursive, unplanned and edited helpers **before** interactive elaboration and again at the batch boundary. Reuse only an exact statement identity. A replayed critical refutation prunes the branch; an inconclusive screen never proves or refutes a claim.
- APOLLO precompiles `Challenge.olean` and local dependencies in private staging. Its cheap-first cascade includes `positivity` and `grind`. Keep the positivity import when it wins. `partial_progress` preserves a real reduction with holes left; even `compiled_ok` is not a kernel receipt.
- **Lemma Vault:** propose a self-contained `Solution/Vault/<slug>.lean` declaring `Solution.Vault.<slug>.fact`. The portfolio obligation comes from the plan; Fast Pass uses a separate `-- vault-obligation: <proposition>` line. `auditor.lean --helper-mode` checks theorem origin, kind, expected type and universes, then local and transitive axioms; `leanchecker` must pass. Distinct collisions get a digest suffix before verification. Copy verified modules into each consuming branch, never link them.
- For a remaining `sorry`, capture the goal, hypotheses and diagnostics. One `split_sorry` cycle per eligible branch per epoch may add 2–4 acyclic children. Root depth is 0, initial nodes 1, **depth ≤3**. Screen children before resuming. A refuted critical child permits at most one revised split on that parent before pruning.
- Score `4 × drop in sorry + 6 × new Vault credit + 2 × changed nonempty error signature − 3 × stalled checks`. Rank by score descending, current `sorry` ascending, total credit descending, ID ascending. Two stalled checks or a repeated nonempty error without gain can prune a branch. Favor the leader on reallocation. An epoch stalls only if **no** branch improves its own best and **no** new verified lemma enters the Vault. The first valid nonempty scan counts; regaining an old best does not.

After worker exit, freeze the exact clean bytes and reject changes during verification. `verifier.Verify` must pass the comparator and `leanchecker` in isolation with zero `sorry`, the complete source inventory and only standard axioms. Commit the verified baseline **before** polish. `status=proved`, `wall_minutes` and `waves_used` are then fixed.

## Isolation and tool authority

| Boundary | Authority |
|---|---|
| Domain 0 · trusted Go controller | Admission, locks, signing, ledger, graph, scheduler, hints, checked snapshots, tool proxy, offline index and host-side retrieval. Workers never choose a runtime, verifier or signing key. |
| Domain A · authenticated model turns | `scripts/ar-proof-runner.py` starts a networked provider session through Herdr. Supply read-only evidence and disposable `/out`, not the live run, host home, signing keys, registry credentials, observer token or Strategist token. `strategist` and `simplify-finder` get no writable Solution. `formalizer` and `simplify-editor` get only their allocated writable Solution. Pin `rw_dir` and `tool_socket` identities before bind and recheck on harvest; reject aliases, replaced paths and hard-linked source files. The Strategist has no tool socket. |
| Domain B · formal execution | Minimal `bwrap --unshare-net --unshare-pid --die-with-parent`, scrubbed environment, read-only pinned inputs and private working space. Lean, MCP, APOLLO, solver checks, compressor trials, auditor and `leanchecker` run without network or provider credentials. |

`/run/ar-tools.sock` exposes controller-approved requests, not raw MCP. The Formalizer and Editor may use `lean_goal`, `lean_term_goal`, `lean_diagnostic_messages`, `lean_hover_info`, `lean_file_outline`, `lean_completions`; the Finder cannot request completions. No scratch, build, probe, arbitrary-code or remote tools. Every allowed Lean call screens the real Solution inventory before elaboration. `loogle-local` is a separate local query, not a seventh MCP tool.

The minimal Lake projection in `04_proof/.lsp_proj/` uses a precompiled `Challenge.olean`, `moreServerArgs = ["-M", "4096", "-j", "2"]`, `LEAN_LSP_MAX_OPEN_FILES=1`, `LEAN_MCP_SCRATCH_SLOTS=0`, `LEAN_REPL=false`. Serialize requests; reap the namespace on file or snapshot switch. The per-UID process budget uses the passwd home, not `HOME`, `XDG_RUNTIME_DIR`, `TMPDIR` or `--trust-dir`. Interactive MCP holds slots 0+1 for one watchdog and at most one file worker. Each batch job takes one slot, preferring 2. **At most three Lean processes** across cooperating controllers. Never delete lock files to free capacity.

### Offline sub-lemma check

`sublemma-falsify` reads one `ar.sublemma_check.v1` object (≤1 MiB; `--input -` means stdin) and writes JSON only. The digest covers the exact UTF-8 statement without a newline. This example has the counterexample `x = 1/2`:

```sh
autoresearcher sublemma-falsify --branch-id b01 --timeout 15s --input - <<'JSON'
{"schema_version":"ar.sublemma_check.v1","node_id":"half","node_revision":1,
 "lean_statement":"∀ (x : ℝ), x = 1 / 2 → x ≥ 1",
 "lean_statement_sha256":"5dbda0a864605a222b2be05204760e6c479604a1bd4ae55cd1e2e50e313ca2be",
 "kind":"auto","variables":[],"assumptions":[],"conclusion":"","smt2_conclusion":""}
JSON
```

The Go and Python translators bind the Lean statement to typed IR. `auto` and `smt2_structured` use Z3; `sympy` and `finite_grid` are other backends. The sandbox uses read-only `.venv` packages, ≤15 s and 2 GiB address space. Check the **verdict**, not just exit `0`. Require `sandbox_enforced`, `falsified` and `witness_replayed` before pruning. Replay checks all assumptions and the failed conclusion with exact fractions or bounds. Unsupported fragments, translation mismatch, empty feasible grids and timeouts are inconclusive. Only the controller writes run logs.

### Public references during proof

Only an active Strategist can request `midproof_queries[]`. Domain 0 mints and locks `04_proof/.strategist_token` (`0600`) for that turn, removes it on exit and executes the lookup itself. The equivalent **host-only** interface is shown for diagnostics; do not issue extra calls alongside the controller or copy the token into a worker.

```sh
autoresearcher midproof-lookup --run-dir "$R" --clearance-policy "$P" \
  --strategist-token-file "$R/04_proof/.strategist_token" --credentials-env "$C" \
  --source arxiv_api --query 'convex optimization' --branch-id b01 --top-k 5 --max-queries 12 --json
```

`loogle_mathlib4` and `arxiv_api` are external; `openalex_works`, `github_code` and `formal_conjectures` require keys. The last uses one GitHub code query restricted to the formal-conjectures repository. All five apply the public vocabulary and private-name checks independently of `AllowPrivate`. Public benchmarks may additionally use their public identifiers, not arbitrary intake text. For private searches use `loogle-local`.

Fetch one page (`--top-k` 1–15). The permanent `.midproof.lock` serializes reservations; the run quota (1–12) can only tighten. `reserved` precedes dispatch, so failed or interrupted calls still cost a slot. Keep `$T/rate_state/` for provider pacing. Redacted hits go to `04_proof/retrieved_refs/q-NNN.json`, never imported Lean code. At most one lookup refinement per epoch. Every turn must supply `query_dispositions[]`, exactly once per delivered ID: `used_in_plan` with a real hit's citation key or canonical ID, or `discarded` with a nonempty reason. Missing IDs fail closed.

## Import and Stage 4.5 · Proof Simplifier

For **reuse instead of proof search**, set `S` to an authenticated source run and `R` to a fresh admitted destination with the identical Challenge. Do not copy its audit, clearance or agent history.

```sh
autoresearcher proof-import --run-dir "$R" --source-run-dir "$S" --trust-dir "$T" --lean-root "$L"
autoresearcher proof-simplify --run-dir "$R" --clearance-policy "$P" --trust-dir "$T" \
  --lean-root "$L" --verify-timeout 480s --json
autoresearcher pipeline-check --run-dir "$R" --clearance-policy "$P" --through-stage 5 --json
```

`proof-import` reads `$T/clearance-policy.json` and emits JSON without `--json`. Require authoritative signed provenance or the historical owner attestation below (`--legacy-attestation FILE` may supply it externally). The destination prover must already be a contributor. Reverify frozen bytes against destination admission. Publish `imported_verified` with all inherited contributors, zero waves, graph and guard, fresh audit, empty screens, obstructions and Vault index, any bound citation trace, signed import event, pending simplification state and receipt, and signed provenance.

After a verified `proof-run`, polish is automatic; **there is no `--skip-simplify`**. Standalone `proof-simplify` requires fresh live admission, authoritative proved provenance and no paper or referee directory. It reserves `attempted=true` under lock before compute. Only `pending` and not attempted may start. A pending attempt recovers without repeating compute; a completed attempt is not rerunnable.

- **Tier 1 ≤8 min:** deterministic `engine/v6/compressor.py` exploration and file trials ≤2 min, then ≤6 min for combined verification and a prefix bisect only on kernel rejection. `--verify-timeout` accepts seconds or a duration up to `480s`; it cannot extend either reserve.
- **Tier 2 ≤25 min total, at most two passes:** triggered by Solution LOC >300, ≥12 case splits or ≥1 repetition group. On Tier 1 failure start from the baseline if triggered. Follow [the simplification skill](../skills/proof-simplify/SKILL.md): read-only Finder → Editor on an isolated copy. `--finder-family` and `--editor-family` default to the prover and must already contribute. A second pass requires promotion, ≥10% LOC reduction, >300 LOC remaining and ≥6 min left.
- **Zero drift:** keep monotonic `best_verified`. Require fresh kernel verification and strictly fewer Solution lines, or fewer declarations with no LOC increase. Require real applied changes, not formatting or comments. Preserve the target and its reachable public theorems. Every added or modified line is **≤120 characters**; counts of `<;>`, semicolons and single-line tactic chains must not increase. Inspect `findings_applied`, before/after metrics, audit hashes, checks and `elapsed_ms` in `simplify_receipt.json`. Outcomes include `tier1_only`, `promoted` (semantic gain), `no_gain`, `rolled_back` and `skipped_budget`. This reserve costs **zero proof waves**. A timeout, rejection or rollback cannot undo `proved`.

## Evidence, live steering and recovery

Paths below are relative to `04_proof/` unless noted. Treat signed bytes as immutable; a dashboard snapshot is not authority.

| Artifact | Check |
|---|---|
| `run_meta.json`, `guard_state.json` | Prover, Strategist, `contributing_families`, `stage_4_mode` (`fast_pass`, `blueprint_portfolio`, `imported_verified`), status, proof budget and `simplify_outcome`. Check waves, stalls and best `sorry` against the ledger and terminal graph. |
| `run_ledger.jsonl` | Append-only, sweep-signed `ar.run_ledger.v1` records with `seq` starting at 1 and `prev_entry_sha256`. Record enrollment, epoch reservations and controller-assigned `controller_tab_id` before launch, then retirement, polish and recovery events. Import begins with `ar.import_event.v1`. |
| `proof_provenance.json` | `sweep.ed25519` signs the `ar.proof_provenance.v1` payload in `{provenance, signature}`. Bind run, engine, Challenge, families, mode, status, authority, metadata, guard, graph, screens, obstructions, Vault index, applicable citation, barrier, simplify and audit hashes, and `ledger_head_seq` / `ledger_head_sha256`. Verify the entire chain; only valid signed `simplify_*` / `recovery_*` suffixes without new contributors may follow that head. |
| `falsify_log.jsonl`, `obstructions.jsonl`, `lemma_vault/index.json` | `ar.sublemma_screen.v1`, `ar.obstruction.v1`, `ar.lemma_vault.v1`. Resolve each obstruction to the exact `(node_id, node_revision, lean_statement_sha256)` and each Vault entry to source and helper receipt. Stale revisions fail. |
| `citations_trace.json`, `simplify_state.json`, `simplify_receipt.json` | `ar.citations_trace.v1` when retrieval occurs; `ar.simplify_state.v1` and `ar.simplify_receipt.v1` for verified generations. |
| `Solution/`, `05_verify/audit-receipt.json` (run-relative audit) | Reconcile all delivered Lean files, SHA-256, LOC, target and goal, standard axioms, sandbox, comparator and `leanchecker` with the `ar-v6.audit.v1` receipt. |

**Graph.** Watch atomic replacements of `proof_graph.json` (`ar.proof_graph.v1`). Read `graph_version` (starts at 1, strictly increases), `checkpoint_event`, `phase` and `max_concurrent_lean_procs` (observed controller-tree peak, not a permit count). The seven Q7 checkpoint classes are:

1. Intake / initial graph (`intake`; `proof_import` on import).
2. Fast Pass start and end (`fast_pass_start`, `fast_pass_end`).
3. Strategist plan updates and pivots (`strategist:<mode>`).
4. Falsifier obstructions (`obstruction:<reason>`).
5. APOLLO and Vault checks (`apollo:<id>`, `vault_verify:<id>`).
6. Branch status, pruning, reallocation and proof publication (`pruned:<id>:<reason>`, `reallocate:<id>`, `proof_verified`).
7. Stage 4.5 publication (`simplify_commit`).

`deps[]` points **to prerequisites**. Every node has `node_revision` ≥1 and `lean_statement_sha256`, even before materialization. For Studio, read run-relative `live_source_path`, verify `source_sha256` and 1-based inclusive `start`…`end`, then project the bytes into `LeanIndex.Sources[file]`. The logical key stays `Solution/...` while the bytes may live under `.branches/<id>/Solution/` or `lemma_vault/`; final verified paths are `04_proof/Solution/...`. Unmaterialized nodes have empty paths and source hash, zero spans. Reject ambiguous keys or stale bytes; reload a newer snapshot rather than mixing versions.

**Hints.** Studio appends to run-root `hints.jsonl` (`0600`): `queued → delivered → acknowledged`, keyed by `hint_id`, with `wave` and `ts_utc`. The controller folds events into `hints_inbox.json` at boundaries and consumes `hints_ack.jsonl`. On successful Fast Pass retirement only the injected IDs in `.fastpass_delivered_hints.json` earn `fast_pass_controller` ACKs. In the portfolio, triage new deliveries and bind each ACK in `blueprint_plan.json` via `hint_plan_bindings[]`. `spawn_branch` adds a branch; `augment_constraints` adds a node or premise; `pivot_branch` changes the active set or executable nodes, statements, tactics, parent links or ordered dependencies. Changing only `strategy_summary` fails with `pivot_no_structural_change`. Fold hints again before terminal return.

**Publication.** Writers take `.run_mutation.lock` exclusively. `pipeline-check` and `paper-run` readers take shared locks; a missing lock in an immutable archive is allowed. Snapshot previous generation metadata in `.commit_prev/`, stage the complete verified replacement in `.commit_staged/`, and sync both manifests. Write `.commit_journal.json` as `prepared`, park the previous `Solution/`, then swap in the new tree, audit, metadata, guard, graph, simplify state and receipt, and provenance. Validate, mark `committed` and clean up. Never snapshot or truncate the ledger.

```sh
autoresearcher proof-run --run-dir "$R" --clearance-policy "$P" --recover --json
```

Recovery requires fresh admission, the existing lock and authenticated ledger, and no manuscript handoff. It retires only recorded pending tabs, preserves contributors and reserved epochs, undoes `prepared` swaps and cleans up `committed` ones. It is **not resume**. Inspect the returned status even on exit `0`:

- **No committed verified baseline:** even a kernel pass before the first commit is insufficient. Seal `interrupted`, append `recovery_interrupted` and check only through Stage 4. Stage 5 is blocked.
- **Committed verified baseline:** restore the complete previous generation on a torn polish swap, retain the signed `simplify_rollback` suffix and append `recovery_preserved_proved`. Keep `proved`; check through Stage 5. Never delete the journal, reset `attempted` or relaunch the proof to repair evidence.

## Live versus historical handoff

`pipeline-check --through-stage N` checks 1–N (default 7; `PASS` = `0`, `FAIL` = `2`). Live Stage 4 requires valid `authoritative=true` provenance and matching evidence. Only a live Stage 5 pass permits `paper-run`. Before creating `06_paper/`, Block 3 requires **two distinct trusted reviewer families outside all proof contributors**. Router and PC exclude all contributors; C1 and C2 must also differ.

Provers are `openai` or `google`. Omit `--strategist-family` or match the prover. The sole cross-family route is `BOUNDED_MOONSHOT` with `openai` prover and `--strategist-family google`. With three trusted families this can pass Stage 5 but leaves only one independent family, so Block 3 refuses it. Import cannot shrink the contributor set.

Used references on the winner and branches contributing vendored lemmas become `used_in_winning_proof`. C0 and Stage 7 require each external DOI, arXiv ID or URL in `06_paper/references.bib` **and** an actual `\cite{key}` occurrence in `06_paper/paper.tex`. The sealed review binds the trace digest. Use `bibliographic_mention` only unless the claim is frozen with source PDF hash and physical page in `01_intake/source_extracts.md`.

```sh
# After the live PC decision:
autoresearcher pipeline-check --run-dir "$R" --clearance-policy "$P" --through-stage 7 --json
# Historical inspection only; A is an owner-signed v3 archive manifest.
autoresearcher pipeline-check --run-dir "$R" --clearance-policy "$P" \
  --archive-manifest "$A" --through-stage 7 --json
```

The manifest pins `(challenge_sha256, target_decl)` for historical replay, not compute. Present v4 provenance must still verify. Without it, a genuine v0.2.x or v0.3.x proof additionally needs `04_proof/legacy_run_attestation.json` or `--legacy-attestation FILE` (archive mode only for `pipeline-check`). `owner.ed25519` signs the `ar.legacy_run_attestation.v1` payload in `{attestation, signature}`: run ID, Challenge, audit, metadata and guard hashes, `source_solution_sha256` (hash of the canonical path → SHA-256 map), source prover and contributors, `source_authoritative=true` and legacy version. A shared Challenge cannot authorize a stripped v4 run. No archive or owner exception grants permission to publish.

## Operator verification

Run `make verify-ci` in the offline, read-only L1 sandbox. On the provisioned host, run the real-tool gates separately from L1. `AR_V6_TEST_LEAN_ROOT` may point to a trusted checkout's `verification/lean` with matching pins and installed dependencies.

```sh
AR_V6_TEST_LEAN_ROOT="$L" go test -tags=host_lean -race -timeout=45m -count=1 ./internal/proof/... ./internal/pipeline/...
AR_V6_TEST_LEAN_ROOT="$L" .venv/bin/python -B -m pytest --require-complete -rs engine/tests/test_v4_host_tools.py
make verify-public-hygiene
```

Require zero skips and zero hygiene findings. Host tests use temporary signing authorities. They do not substitute for the [four live acceptance cases](plans/v040/SPEC_AR_V040_PROOF_ENGINE.md) on the frozen development binary or authorize a release stamp.
