# Technical Specification — Autoresearcher `v0.4.1` (Hygiene, `ar_tools`, `D-146` Decoupling & Additive `trust v3`)

- **Revision:** 3 (Stage 3 Round 3 Final Sign-Off Candidate; closes all Round 2 findings `R2-01`..`R2-09` from `GPT-6.3 Astra` and `DeepSeek v4.1 Flash`; sanitized to be 100% public-hygiene-clean when materialized verbatim under `docs/plans/v041/`)
- **Status:** Stage 3 Round 3 Final Sign-Off
- **Governing Brief:** `~/.local/state/autoresearcher/V050_SOTA_PROOF_ENGINE_BRIEF.md` (`v1.3 — FROZEN`, `D-147`, §3)
- **Base Commit:** `fe4f429a8fc025f4545b367d0ce6bb10167dad10` (local `main` = `v0.4.0` + Studio v2 merge; `origin/main` = `036e6529c822aebf6ae77255aeee3ce272baddee`)
- **Version Lifecycle:**
  1. `V41-T01` introduces `0.4.1.dev0` across `VERSION`, `pyproject.toml`, and `internal/version/{version.txt,version_test.go}`, and materializes these already hygiene-clean documents verbatim to `docs/plans/v041/{SPEC,TICKETS}_AR_V041_HYGIENE_TRUST_V3.md`.
  2. Stage 5 dual blind review and Stage 6 Phase A `D-118` live exit gate execute on the frozen `0.4.1.dev0` candidate SHA and binary.
  3. Only AFTER all Phase A `D-118` live checks pass, `V41-T05` Phase B applies the strictly version-only `0.4.1` stamp across `VERSION`, `pyproject.toml`, and `internal/version/{version.txt,version_test.go}` (committed with the owner's GitHub noreply email identity), fast-forwards local `main`, rebuilds the static `bin/autoresearcher` (`0.4.1`), re-runs ALL verification suites on the exact final `main` SHA (offline Docker L1 `make verify-ci`, host `make verify-public-hygiene` `-B`/`-B -O`, `--check-range` outgoing audits, host `pytest` suite, and archival replay), and executes `git push origin main` (authorized by `D-116` + `D-147` Q3; NO public GitHub tag/release!).

---

## 1. Goals, Non-Goals & Resolved Stage 3 Decisions

### 1.1 Goals
1. **Public Hygiene Forward-Fix & Mechanical Gate (`D1`):** Eliminate all 9 real Studio v2 violations in `HEAD` (without rewriting `036e652` or `fe4f429`), exempt ONLY the exact Retina/Tauri icon filename span (`icons/[A-Za-z0-9._-]+@[23]x\.png$`) from `personal_email` without weakening any other rule, wire real `verify_public_hygiene.py` index scanning into `Makefile` `verify-ci`, add an off-Git SHA-256 hashed private-token denylist (`AR_PRIVATE_HYGIENE_HASHES`), and add `--check-range <base>..<head>` (with optional `--legacy-header-until <cutoff>`) for baseline-relative outgoing push auditing.
2. **`ar_tools` Adapter Deduplication & Pi TUI Polish:** Deduplicate `content[0].text` vs `structuredContent` strictly inside the Pi extension adapter embedded in `scripts/ar-proof-runner.py:220-238` (leaving the Go MCP server `internal/proof/tool_proxy.go` `structuredContent` contract untouched for `internal/pipeline/worker.go:808`), add a zero-dependency Unicode/control-safe compact `renderResult`, and mount minimal read-only `settings.json` (`{"theme":"dark"}`) in `ar-proof-runner.py`.
3. **`D-146` Decoupling from Global Herdr Templates:** Eliminate ALL runtime reads/writes of `~/.config/herdr-core/templates/*.md` (including `trust.go:277` writing `pi-neon-ro.md`) by pinning runner argv specs inside the repository while strictly preserving `hc-space --raw -- <bwrap> <pinned argv>`, `exec_pinned()` in `scripts/ar-proof-runner.py`, pinned interactive **Codex CLI** (`-s read-only -a never --no-daemon`, NO headless `codex exec`) for Block 1 L3 `openai`, `--no-skills` for blind math judges, and legacy `Scorecard.WorkerTemplate` compatibility.
4. **Additive `trust v3` Schema, 4 Cloud Families & Role-Scoped Allowlists (`D4`):** Upgrade `novelty.Policy` to `v3` supporting 4 enrolled cloud families (`openai`, `google`, `anthropic`, `deepseek` = 6 keys operationally), preserving self-verifying historical `v2` `PriorPolicies` for full-pipeline archival replay (Stages 1–7) without weakening live authorization, implementing atomic & crash-resumable `trust-init --upgrade-additive` (preserving all 5 existing keys byte-for-byte), replacing parked `devin-opus-ro` (`D-141`) with `agy / claude-opus-5-5-high`, enrolling `deepseek` (`opencode-go/deepseek-v4.1-flash`) with mandatory `--session-dir /run/ar-transcript` + single-provider `auth.json` + served-model transcript verification across Block 1 L3 and Block 3 PC, binding `routeInitial()` to deterministic `actor(routerRole)`, and adding `AuxModelFamilyMap` + `Policy.AllowsAuxModel()` so `gemini-helium` is strictly banned from scientific/prover/PC/red-team roles.

### 1.2 Non-Goals
- No `git push --force`, history rewrite of `036e652` or `fe4f429`, or public GitHub tags/releases.
- No changes to the Go MCP server's `structuredContent` output (`internal/proof/tool_proxy.go`).
- No migration of Block 1 L3 `openai` from pinned Codex CLI to Pi (deferred to Darkfactory Wave 2 platform runner per owner decision & `D-146`).
- No `v0.5.0` Wave 1–3 features (extended falsifier IR, `Plausible`/numerical falsifier, semantic Mathlib4 index, Colab `LeafProver`, `Stage 4.5` tuning, `ARO` bench, `export-docx`).
- No mutations to sibling worktrees (`~/worktrees/ar-phase-b-pilot`, `~/worktrees/ar-studio-v2`).
- No live open-problem scientific runs or `neon-worker` / `agy gemini-4-neon` workers (`D-144`).

### 1.3 Owner-Approved Stage 3 R1 Policy Decisions
1. **Git Metadata & Private Denylist (`R1-01`/`R1-02`/`P0-2`):** Keep `fe4f429` untouched (no history rewrite / no force-push). Switch `.git/config` `user.email` forward-only to the owner's GitHub noreply address (`<owner-handle>` + `@users.noreply.github.com`) for all new `v0.4.1+` commits (`fe4f429..HEAD`). `--check-range <base>..<head>` rejects all non-noreply commit headers by default; optional `--legacy-header-until <cutoff>` exempts ONLY the `personal_email` rule on `%ae`/`%ce` matching `<base>`'s exact published header email for commits in `<base>..<cutoff>` (never for commit messages/names, never for `[private_denylist]` or other content rules on email headers, and never for commits strictly after `<cutoff>`). Off-Git `private-hygiene-hashes.txt` holds strictly private/unpublished identifiers (the off-Git private-materials directory slug plus unpublished draft/chapter slugs & local private markers), NEVER already-published scientific surnames present in `origin/main` (`internal/novelty/doctor.go`, `corpus/`, `thesis/`, `papers/`).
2. **Block 1 L3 `openai` Transport (`P1-1`):** Keep pinned interactive Codex CLI (`codex -m gpt-6.3-astra -c model_reasoning_effort=high -s read-only -a never --no-daemon`) and `.codex/auth.json` isolation inside `scripts/ar-redteam-runner.py` (no template read, no headless `codex exec`, preserving all Codex security assertions).
3. **Router Binding, 6-Key Operational `v3` & `AuxModelFamilyMap` (`R1-07`/`R1-10`/`P0-3`/`P1-9`):** Bind `routeInitial()` (`internal/pipeline/paper_runner.go:296`) to deterministic `actor(routerRole)` (fail-closed when `< 2` disjoint non-contributing families exist); require exactly 4 enrolled families (6 keys) for operational `v3` trust roots while keeping `v2` (3 families / 5 keys) in the verifier and archival replay; expose `Policy.AllowsAuxModel(model)` with positive and negative tests for `gemini-helium`.

---

## 2. Workstream 1 — Public Hygiene Forward-Fix & Mechanical Gate (`V41-T01`)

### 2.1 Forward-Fix of All 9 Real Violations in `HEAD` & Clean Materialized Docs (`R2-01`)
All 9 inherited Studio v2 hits in `fe4f429` are fixed cleanly while preserving all runtime test assertions:
1. `apps/studio/src-tauri/src/config.rs:242`: construct the synthetic basic-auth rejection test URL via `concat!("https://", "user", ":", "pass", "@host")` (eliminates literal `basic_auth_url` match while testing the exact runtime string).
2. `docs/STUDIO_V2_BRIEF_AND_REFS.md:3,4,20`: remove internal orchestration thread IDs (`internal_bb_id`), replacing with neutral prose (`the coordinator session` / `the Autoresearcher Team Lead session`).
3. `docs/specs/RESEARCH_STUDIO_V2_SPEC.md:35`: remove internal orchestration thread ID (`internal_bb_id`), replacing with neutral prose.
4. `internal/studio/rbac_test.go:99`: construct synthetic userinfo URLs via `"https://studio.test" + "@evil.test"` and `"https://evil.test" + "@studio.test"` (eliminates literal `personal_email` match while testing the exact runtime vectors).
5. `internal/studio/scanner_test.go:196,197,206`: construct synthetic host-path rejection test strings via `"/ho" + "me/private/..."` and `"/ho" + "me/other/host"` (eliminates literal `host_unix_path` match while preserving exact test coverage).
6. **Public-Safe Materialization (`R2-01`):** `docs/plans/v041/SPEC_AR_V041_HYGIENE_TRUST_V3.md` and `docs/plans/v041/TICKETS_AR_V041_HYGIENE_TRUST_V3.md` MUST contain zero literal host paths, zero contiguous email addresses, zero synthetic `secret_token` literals, and zero operational private-denylist tokens so that both files scan with `0` violations under the unweakened scanner with operational `AR_PRIVATE_HYGIENE_HASHES`. Documentation is NEVER exempted from scanning.

### 2.2 Narrow Retina/Tauri Icon Span Exemption (Zero False Negatives — Closes `R1-04`, `P2-2`)
In `verification/gates/verify_public_hygiene.py`:
- Define exact Retina icon token matcher:
  - Path suffix: `RETINA_ICON_PATH_RE = re.compile(r"(?:^|/)icons/[A-Za-z0-9._-]+@[23]x\.png$")`
  - Line-span matcher for a `personal_email` match `m` on `line`: a `personal_email` match `m` is exempt **IF AND ONLY IF** the prefix `line[:m.end()]` ends with a match of `r"(?:^|[\s\"'(=,/])icons/[A-Za-z0-9._-]+@[23]x\.png$"` (so `icons/` immediately precedes the matched icon filename and the filename ends in `@2x.png` or `@3x.png`).
- **Rule Independence (mandatory):**
  - Run `COMBINED_NO_EMAIL_RE` (`host_unix_path`, `host_windows_path`, `file_uri_host`, `secret_token`, `private_key`, `basic_auth_url`, `internal_bb_id`, `local_board_ref`) **INDEPENDENTLY** of `personal_email` on every line and pathname! A `secret_token` or `host_unix_path` embedded inside or overlapping an icon-like string (e.g., `icons/` + `<gh-pat-prefix><20-alnum>` + `@2x.png`) MUST ALWAYS be reported!
  - On pathnames, check `personal_email` against the pathname with ONLY the trailing matched `icons/[A-Za-z0-9._-]+@[23]x\.png$` segment stripped — NEVER skip the full pathname! Thus a parent directory containing an email address followed by `/icons/128x128` + `@2x.png` STILL triggers `[personal_email]`.
  - On content lines, do NOT mark `personal_email` as seen when an exempt Retina icon match is skipped — thus an exempt Retina icon token followed on the same line by a real email address STILL triggers `[personal_email]`!
  - Negative controls (all dynamically assembled at runtime without literal forbidden tokens in test source per `P1-6`):
    - PASS: `apps/studio/src-tauri/icons/128x128` + `@2x.png` (path), `"icons/128x128` + `@2x.png"` (content).
    - FAIL: bare `<name>` + `@2x.png` without `icons/`, `icons/<email-address>` not ending in `@[23]x.png`, `<email-address>/icons/128x128` + `@2x.png` (email in parent dir), `"icons/128x128` + `@2x.png" <email-address>` (same-line real email), `icons/<secret-token>` + `@2x.png` (`[secret_token]` inside icon filename).

### 2.3 Off-Git Hashed-Token Denylist (`AR_PRIVATE_HYGIENE_HASHES` — Closes `R1-01`, `R1-03`, `P2-3`, `P2-6`)
- **CLI & Env:** `--private-denylist <path>` (overrides `AR_PRIVATE_HYGIENE_HASHES`). If neither is explicitly set, check default path `~/.local/state/autoresearcher/private-hygiene-hashes.txt`.
- **Fail-Closed File Validation (`P2-3`, `R1-03`):**
  - When explicit `--private-denylist` or `AR_PRIVATE_HYGIENE_HASHES` is set: missing path, symlink (including dangling symlink), directory, non-regular file, unreadable file, malformed line (anything other than blank lines, `#` comments, or lowercase 64-hex SHA-256), OR **zero valid hashes (empty / comment-only file)** MUST fail closed with non-zero exit (`2`)!
  - When falling back to the default path `~/.local/state/autoresearcher/private-hygiene-hashes.txt`: inspect with `os.lstat()`. If `FileNotFoundError`, treat as empty set (clean CI / fresh clone without private materials). If `lstat()` succeeds (including dangling symlink!), validate strictly: MUST be a regular non-symlink file owned by `os.geteuid()`, mode `0600` (`stat.S_IMODE(st.st_mode) == 0o600`, `st.st_nlink == 1`), readable, and contain at least one valid 64-hex SHA-256 line (no malformed lines) — otherwise FAIL CLOSED (exit `2`)!
- **Tokenization & Hashing:**
  - Normalize each scanned text buffer (UTF-8 + UTF-16 variants) and each tracked pathname by Unicode NFKC + `.casefold()`.
  - Extract tokens matching `r"[0-9A-Za-z\u00C0-\u024F\u0400-\u04FF_-]{3,}"` (covering Latin, accented, Cyrillic, hyphen/underscore directory and draft slugs) plus split sub-tokens on `-`/`_` of length `>= 3`.
  - Compute `sha256(token.encode("utf-8")).hexdigest()`. Any match against the loaded hash set emits `[private_denylist]` with line number and ONLY the 12-char hash prefix — NEVER the raw matched token!
- **Denylist-Aware Pathname Redaction (`R1-03`):** `_safe_display_path(rel, denylist_hashes)` checks BOTH `CONTENT_RULES` AND `denylist_hashes` against `rel`; if any token in `rel` matches `denylist_hashes`, return `"<redacted-path>"` for ALL diagnostics (including other rules on the same file)!
- **Boundary Contract (`R1-01`):** Operational `~/.local/state/autoresearcher/private-hygiene-hashes.txt` is populated strictly with SHA-256 hashes of **private / unpublished identifiers** (the off-Git private-materials directory slug plus unpublished draft/chapter slugs & local private markers) that have `0` hits in published `origin/main` (`036e652`), NEVER already-published author surnames cited in `internal/novelty/doctor.go`, `corpus/`, `thesis/`, or `papers/`.

### 2.4 Baseline-Relative Outgoing Commit Audit (`--check-range` — Closes `R1-02`, `P0-2`, `R1-15`, `P2-6`, `R2-06`)
- **CLI:** `python3 -B verification/gates/verify_public_hygiene.py --check-range <base>..<head> [--legacy-header-until <cutoff>] [--private-denylist <path>]`.
- **Validation:** Reject shallow repo, invalid `<base>..<head>` syntax, unknown refs, or non-ancestor `<base>` (when `<base> != <head>`). If `<base>` resolves to the same commit as `<head>`, audit 0 range commits AND STILL run the step-4 tip-tree scan on `<head>` (explicitly clarifying identical-endpoint semantics per DeepSeek R2 P2!). If `--legacy-header-until <cutoff>` is supplied, verify `<base>` is an ancestor of `<cutoff>` and `<cutoff>` is an ancestor of `<head>` (else exit `2`).
- **Continuous Inheritance Algorithm (`R1-15`, `P2-6`, `R2-06`):**
  1. Compute standard-rule fingerprints at `<base>` and in each audited tree. Never use the whole blob ID as the inheritance key.
     - **Regular file content:** `(rel, mode, rule_name, sha256(exact_line_bytes), occurrence_idx)`. Hash the original bytes between aligned LF delimiters in the scanned encoding, without decoding and re-encoding, trimming or normalizing them. Count identical violating lines from 1 within each file and rule, once per line. Line numbers are diagnostic only.
     - **Pathname, forbidden path or symlink:** `(rel, mode, rule_name, kind, sha256(target_or_path_bytes))`. Bind path rules to the exact Git pathname and symlink target rules to the entire target, not just one line of it.
  2. Traverse **all** commits in `git rev-list --topo-order --reverse --parents <base>..<head>`, including branches that diverged before `<base>`.
  3. For each commit `c`:
     - **Continuous inheritance:** `desc_parents` contains only direct parents equal to `<base>` or descended from `<base>` by Git ancestry. A standard fingerprint is inherited iff `desc_parents` is nonempty and **every** such parent carries it continuously from the baseline. A branch outside that lineage receives no exemptions itself; its absence of a file does not count as a fix at a later merge.
       - At `fe4f429`, only the second parent `036e652` belongs to the baseline lineage. Unrelated edits to `internal/studio/scanner_test.go` move the published violating lines without changing their bytes, so those lines remain inherited until fixed.
       - A changed or additional violating line, even another copy of an identical line, fails immediately. Removing an occurrence and restoring it later fails, including a merge that restores an occurrence fixed by one post-base parent.
       - A newly introduced sensitive filename, changed violating symlink target or mode change on a violating entry fails.
     - **`[private_denylist]` (`P2-6`):** NEVER inherited from `<base>`! Any `[private_denylist]` match in any blob, pathname, commit name, commit email header, or commit message of any commit `c` in `<base>..<head>` is ALWAYS REJECTED.
     - **Commit metadata (`%an`, `%ae`, `%cn`, `%ce`, `%s`, `%b`) (`R1-02`, `P0-2`, `R2-06`):**
       - Commit names (`%an`, `%cn`) and commit messages (`%s`, `%b`): NEVER exempt! Every `CONTENT_RULES` and `private_denylist` violation fails closed.
       - Commit email headers (`%ae`, `%ce`) — **Rule-Independent Header Audit (`R2-06`)**:
         1. Run `COMBINED_NO_EMAIL_RE` AND `[private_denylist]` **UNCONDITIONALLY** on `%ae` and `%ce` (NEVER exempt — e.g., a noreply address whose local-part embeds an unpublished denylisted slug or secret token ALWAYS FAILS!).
         2. For the `personal_email` rule ONLY on `%ae`/`%ce`: allow addresses ending in `@users.noreply.github.com`; otherwise REJECT — EXCEPT when `--legacy-header-until <cutoff>` is specified AND `c` is an ancestor of (or equal to) `<cutoff>` AND the header email matches the exact set of `%ae`/`%ce` emails already published on `<base>` (`git show -s --format=%ae%n%ce <base>`). Every commit strictly after `<cutoff>` (`<cutoff>..<head>`) MUST pass `personal_email` solely via `@users.noreply.github.com`!
  4. **Release Tip Check:** After auditing every commit in `<base>..<head>`, scan the exact `<head>` tree with **ZERO** baseline exemptions (including `[private_denylist]`!). If `<head>` has any violation, exit non-zero!

### 2.5 `Makefile` `verify-ci` & Sandbox Git Wiring (Closes `R1-03`, `P1-5`, `P1-6`)
- Inside `verification/gates/verify_public_hygiene.py`, every `git` subprocess invocation passes `-c safe.directory=<resolved_repo_root>` so it works identically on host, Cloud Build, and root/rootless Docker `df3-l1-sandbox:local` under `GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null`.
- In `Makefile`:
  - Add `engine/tests/test_public_hygiene.py` to `CI_PYTEST_STDLIB_TESTS` so offline Docker L1 `make verify-ci` executes it unconditionally!
  - `verify-ci` runs BOTH `verify_public_hygiene.py --self-test` AND the real `verify_public_hygiene.py` index scan (under `python3 -B`), explicitly forwarding `AR_PRIVATE_HYGIENE_HASHES` ONLY to the hygiene scanner invocation inside `$(OFFLINE_ENV)` (never to Lean or unrelated Go/Pytest steps).
  - `verify-public-hygiene` runs BOTH `python3 -B` and `python3 -B -O` for real index scan + `--self-test`, also forwarding `AR_PRIVATE_HYGIENE_HASHES`.
- In `engine/tests/test_public_hygiene.py`:
  - Every synthetic forbidden token is assembled dynamically at runtime via string concatenation so `test_public_hygiene.py` itself scans 100% clean under the real index scan (`P1-6`)!
  - Covers Retina adversarial controls, hashed denylist (`0600`/symlink/empty/malformed/filename redaction), `--check-range` (inheritance, reintroduction, `--legacy-header-until`, noreply-header with embedded denylist slug `R2-06`, merges, identical endpoints tip check, `[private_denylist]` non-inheritance), and end-to-end `make verify-public-hygiene` subprocess failures on missing/malformed/comment-only/matching `AR_PRIVATE_HYGIENE_HASHES` (`R1-03`).

---

## 3. Workstream 2 — `ar_tools` Adapter Dedupe & Pi TUI Polish (`V41-T02`)

### 3.1 Exact Deduplication & Rendering Contract (`scripts/ar-proof-runner.py:220-238` — Closes `P1-2`, `R1-14`, `P2-1`)
- **Go MCP Server Unchanged:** `internal/proof/tool_proxy.go` MUST NOT be edited (`internal/pipeline/worker.go:805-819` consumes `structuredContent` directly).
- **Deterministic `formatReply(reply)` Algorithm (`P1-2`):**
  1. Define `isStructuredObject(v) = v !== null && typeof v === "object" && !Array.isArray(v)` (strictly excludes `null`, `undefined`, primitives, and arrays!).
  2. Define deterministic `canonicalJson(v)` (recursive key-sorted `JSON.stringify`, handling arrays/primitives cleanly) and `isDuplicateJsonText(text, sc)` returning `true` iff `typeof text === "string"` and `try { canonicalJson(JSON.parse(text)) === canonicalJson(sc) } catch { return false }`.
  3. Normalize `rawContent = Array.isArray(reply?.content) ? reply.content : []`.
  4. **Case A (`isStructuredObject(reply?.structuredContent) && reply?.isError !== true`):**
     - `canon = JSON.stringify(reply.structuredContent)`.
     - Filter `rawContent`: drop every `{type: "text", text}` block where `isDuplicateJsonText(block.text, reply.structuredContent)` is `true`; keep every non-duplicate text block (e.g., additional diagnostics) and every non-text block verbatim!
     - Return `{ content: [{ type: "text", text: canon }, ...extras], details: { structured: reply.structuredContent, isError: false } }`.
     - **NO `details.fullText`** (avoids duplicating canonical text in session storage per `R1-14`).
  5. **Case B (`reply?.isError === true` OR `!isStructuredObject(reply?.structuredContent)`):**
     - Preserve `rawContent` verbatim (text + non-text blocks intact). If `rawContent.length === 0`, emit `[{ type: "text", text: reply?.structuredContent !== undefined && reply?.structuredContent !== null ? JSON.stringify(reply.structuredContent) : JSON.stringify(reply ?? {}) }]`.
     - Return `{ content: preservedContent, details: { structured: isStructuredObject(reply?.structuredContent) ? reply.structuredContent : null, isError: Boolean(reply?.isError) } }`.
- **Zero-Dependency Unicode/Width-Safe `renderResult(result, options, theme, context)` (`R1-14`, `P2-1`):**
  - Conforms to installed Pi `Component` API (`{ render(width): string[], invalidate(): void }`), with zero external package imports inside `/run/ar-tools.mjs`.
  - Strips ANSI CSI/OSC escape sequences and ASCII control bytes (`\x00-\x08`, `\x0b-\x1f`, `\x7f`) before rendering so untrusted tool text cannot corrupt TUI frames.
  - Implements a small pure-JS `charWidth(cp)` / `truncateToWidth(str, maxWidth)` helper (combining marks = 0, East Asian Wide / Fullwidth / emoji ranges = 2, ASCII/Latin/Cyrillic/math symbols = 1) guaranteeing EVERY returned line satisfies `visibleWidth(line) <= Math.max(1, width)` even at narrow widths (`width = 12`) and with Lean Unicode (`∀∃→ℝℕ≤≥`), Cyrillic, and wide glyphs!
  - Collapsed view (`!options?.expanded`): compact 1-line summary strictly within `width`.
  - Expanded view (`options?.expanded === true`): clean wrapped/truncated lines up to bounded preview (`<= 40` lines, each `<= width`), safe on empty/null `details`.

### 3.2 Minimal Read-Only Dark `settings.json` Mount
- In `scripts/ar-proof-runner.py`: write `{"theme":"dark"}` (`0600`) inside the ephemeral private temp dir and mount `--ro-bind <tmp>/settings.json <home>/.pi/agent/settings.json` inside `sandbox()`.
- Keeps host `~/.pi/agent/settings.json` 100% invisible and unmounted inside `bwrap`; never enables extensions, skills, or MCP.

### 3.3 Offline Docker L1 vs Host `node` Testing (Zero `pytest.skip()` — Closes `R1-05`, `R2-03`)
- `Makefile:88` runs `pytest --require-complete`, which FAILS on any `pytest.skip()` (`conftest.py:14-33`), and `df3-l1-sandbox:local` has NO `node` binary (while host has `/usr/bin/node v22.23.5`).
- Therefore:
  - `engine/tests/test_proof_runner.py` (executed inside offline Docker L1 AND host) contains ONLY unconditional pure-Python assertions (`TOOL_ADAPTER` structure, RO dark `settings.json` mount, `bwrap` argv, zero `pytest.skip()`!).
  - `engine/tests/test_v4_host_tools.py` (host suite — NOT in `CI_PYTEST_STDLIB_TESTS`) runs unconditionally with `/usr/bin/node` (fails closed if `node` is absent!), verifying golden `formatReply` cases (duplicate JSON dropped, `structuredContent: null` preserves text, `isError: true` preserves error text, mixed duplicate + extra diagnostic + non-text block preserves only non-duplicate extra + non-text) AND `renderResult` cases (collapsed/expanded, `width=12`, Lean Unicode, Cyrillic, wide CJK/emoji, ANSI/control stripping).

---

## 4. Workstream 3 — Policy `v3`, Self-Verifying `PriorPolicies` Across Archival Replay, `AuxModelFamilyMap` & 4-Family Router (`V41-T03`)

### 4.1 `novelty.Policy` `v3` Schema, Self-Verifying `PriorPolicies` & Archival Consistency (Closes `R1-08`, `R1-10`, `P1-9`, `R2-04`, `R2-07`)
In `internal/novelty/auth.go`, `keycheck.go`, `v3_auth.go`:
- **Canonical Family Sets:**
  - `v2`: exact 3 families `{"google", "openai", "anthropic"}` (`len(RedTeamPubs) == 3`).
  - `v3`: exact 4 operational families `{"google", "openai", "anthropic", "deepseek"}` (`len(RedTeamPubs) == 4`), aligning Go validation, `trust-init`, and Python 6-key inventory checks with zero contradiction (`R1-10`).
- **New `PriorPolicy` Struct & `Policy` Fields (using `omitempty` so `nil` AND non-nil length-zero slices/maps serialize identically to omitted keys on `v2`!):**
  ```go
  type PriorPolicy struct {
      SchemaVersion          int               `json:"schema_version"` // MUST be 2
      ArchiveManifestSHA256  string            `json:"archive_manifest_sha256,omitempty"`
      Families               []string          `json:"families"` // exact sorted 3 v2 families: ["anthropic","google","openai"]
      ModelFamilyMap         map[string]string `json:"model_family_map"`
      RequireAlphaXiv        bool              `json:"require_alphaxiv"`
      RequireSemanticScholar bool              `json:"require_semantic_scholar,omitzero"`
      RequireOpenAlexKey     bool              `json:"require_openalex_key,omitzero"`
      RequireCrossref        bool              `json:"require_crossref,omitzero"`
      AllowedRedTeamFamilies []string          `json:"allowed_redteam_families,omitzero"`
      AlphaXivToolNames      []string          `json:"alphaxiv_tool_names"`
      AllowPrivate           bool              `json:"allow_private_statement_to_redteam"`
      MaxTTLHours            int               `json:"max_ttl_hours"`
      Skew                   int               `json:"max_clock_skew_sec"`
  }
  ```
  On `Policy`:
  ```go
  PriorPolicies     []PriorPolicy     `json:"prior_policies,omitempty"`
  AuxModelFamilyMap map[string]string `json:"aux_model_family_map,omitempty"`
  ```
- **Cryptographic Self-Verification & End-to-End Archival Replay (`R1-08`, `R2-07`):**
  - For each `pp` in `p.PriorPolicies` (allowed ONLY when `p.SchemaVersion == 3`, max 8 entries, no duplicate reconstructed digests):
    - Reconstruct `v2Pol := pp.reconstructV2(p)` using `p.OwnerPub`, `p.SweepPub`, and `p.RedTeamPubs[f]` for `f` in `pp.Families`.
    - Require `v2Pol.validate() == nil` (proves `pp.SchemaVersion == 2`, exact 3 `v2` families `{"anthropic","google","openai"}`, valid `ModelFamilyMap`, valid `AllowedRedTeamFamilies`, valid TTL/Skew/ArchiveManifestSHA256).
  - Export `(p Policy) ResolveArchivalPolicy(b ClearanceBundle) (Policy, error)`:
    - If `b.Sweep.PolicySHA256 == p.Digest() && b.Vote.PolicySHA256 == p.Digest()`, returns `p, nil`.
    - Else if `p.SchemaVersion == 3`, finds the unique `v2Pol` in `p.PriorPolicies` with `v2Pol.Digest() == b.Sweep.PolicySHA256 && v2Pol.Digest() == b.Vote.PolicySHA256`, and returns `v2Pol, nil`.
    - Else returns error (`clearance digest mismatch`).
  - **Live vs Archival Boundary:**
    - `VerifyClearance` (live compute authorization): matches ONLY `p.Digest()` using current `p`! `PriorPolicies` NEVER authorize new compute!
    - `VerifyClearanceArchival` (read-only archival replay): resolves `eff, err := p.ResolveArchivalPolicy(b)` and delegates directly to `verifyClearance(b, eff, prover, clock)`!
    - **Full-Pipeline Archival Policy Propagation (`R2-07`):** In `internal/pipeline/check.go` (ONLY when `archive != ""`, AFTER authenticating the owner-signed `ArchiveManifest v3` against `r.policy.OwnerPub`), read `02_novelty/novelty-clearance.json`, resolve `effPolicy, err := r.policy.ResolveArchivalPolicy(b)`, and pass `effPolicy` consistently through archival Stage 1 intake (`admission.ValidateIntakeWithPolicy`), Stage 3 (`admission.EvaluateArchivalWithPolicy`), Stage 6 (`r.paper()`), and Stage 7 (`r.referee()`)! Live mode (`archive == ""`) ALWAYS uses strictly the active `r.policy`!
    - Test coverage:
      1. Valid non-default `v2` run (including a historical model alias present in `v2` `ModelFamilyMap` but absent from operational `v3` `ModelFamilyMap`, AND a historical `"anthropic"` L3 vote removed from `v3` `AllowedRedTeamFamilies`) PASSES full archival replay Stages 1–7 under upgraded `v3`, while live mode REJECTS the retired alias/digest!
      2. Forged/backdated `"deepseek"` vote carrying a `v2` digest FAILS because `"deepseek"` is absent from `v2Pol.RedTeamPubs`/`ModelFamilyMap`.
      3. Byte-identical `v2` canonical JSON and `Digest()` for both `nil` and non-nil empty `PriorPolicies` / `AuxModelFamilyMap`.
- **Role-Scoped `AuxModelFamilyMap` & `AllowsAuxModel()` (`P1-9`):**
  - Export `(p Policy) AllowsAuxModel(model string) (string, bool)` returning `(family, true)` iff `p.SchemaVersion == 3` and `model` is in `p.AuxModelFamilyMap` (`"gemini-helium" -> "google"`, `"google-ai-ultra/gemini-helium" -> "google"`).
  - Validation: every value in `AuxModelFamilyMap` must exist in `p.RedTeamPubs`; disjoint from `ModelFamilyMap`; any model containing `gemini-helium` (case-insensitive) in `ModelFamilyMap` FAILS `p.validate()` closed!
  - Unit tests prove `AllowsAuxModel("google-ai-ultra/gemini-helium")` returns `("google", true)` while `ModelToFamily`, `VerifyClearance`, `router`/`paper`/`referee`, and `ValidateIntake` reject `gemini-helium`.
- **Exact Signing Domain Separation (`internal/novelty/v3_auth.go`, `keycheck.go`, `internal/paper/router.go` — Closes `R2-04`):**
  - `internal/novelty/keycheck.go`: accept exact 3 `v2` families (`SchemaVersion == 2`) or exact 4 `v3` families (`SchemaVersion == 3`, adding `"deepseek"`); require all `len(RedTeamPubs)+2` Ed25519 keys pairwise distinct.
  - `internal/novelty/v3_auth.go:78-103`: restrict `"deepseek"` family-key enrollment STRICTLY to `case V3ModeDecision, V3PCReview:` (`redteam-<family>.ed25519` ONLY when `domain == V3PCReview || *head.Downgrade == 0`). Strictly preserve `sweep` authority for downgraded mode decisions (`*head.Downgrade == 1`), `V3PCDecision`, `V3Contour0Receipt`, `V3RoundCheckpoint`, `V3RoundReceipt`, `V4ProofMeta`, and `V4RunLedger`, and preserve `owner` authority for `V3OwnerPaperOverride` and `V4LegacyRunAttestation`! Preserve existing rebuttal-delta binding untouched (`internal/novelty/v3_auth_test.go` verifies authority separation!).
  - `internal/paper/router.go:76`: accept `"deepseek"` alongside `"google"`, `"openai"`, `"anthropic"` in `ValidateModeDecision`.

### 4.2 Deterministic 4-Family `actor(c)` & `routeInitial()` Binding (`internal/pipeline/paper_runner.go` — Closes `R1-07`, `P0-3`, `P1-7`)
- `paperShim` (`paper_runner.go:53`): allow `"deepseek"` alongside `"google"`, `"openai"`, `"anthropic"`.
- Add helper `(p *paperFactory) primaryPCFamily() string`:
  1. Count non-contributing enrolled families in `p.policy.RedTeamPubs`: if `< 2`, return `""` (strict fail-closed, preserving `paper_orchestrator.go:195-202` and `v4_family_test.go:154-158`).
  2. If `p.problem.ReviewerFamily` is non-empty, not in `excluded`, and `p.policy.RedTeamPubs[p.problem.ReviewerFamily] != nil`, return `p.problem.ReviewerFamily`.
  3. Otherwise iterate canonical deterministic order `["deepseek", "google", "openai", "anthropic"]`:
     - First pass: return first eligible family `f` (`!slices.Contains(excluded, f) && p.policy.RedTeamPubs[f] != nil`) with `f != p.problem.RefereeFamily` (keeping `RefereeFamily` reserved for Contour 2 `a_star` when eligible).
     - Second pass: return first eligible family `f` (still guaranteed `>= 1` other disjoint eligible family remains for Contour 2 because step 1 verified `available >= 2`).
- Update `actor(c int)`: `routerRole`, `drafterRole`, `1` (`formalist`), `3` (`editor`) use `p.primaryPCFamily()`; `2` (`a_star`) retains its C1-known guard and selects from `[]string{p.problem.RefereeFamily, "anthropic", "deepseek", "google", "openai"}` disjoint from `excluded` and C1.
- Update `routeInitial()` (`paper_runner.go:296`): compute `_, wantFamily := p.actor(routerRole)` and require `wantFamily != "" && d.Family == wantFamily` (replacing hardcoded `d.Family != p.problem.ReviewerFamily`).
- **Fixture & Test Isolation (`P1-7`, `R1-12`):**
  - DO NOT mutate shared `internal/novelty/testdata/testkeys/keys.go` or `internal/admission/testdata/runfixture/fixture.go` (they remain 3-family `v2` fixtures).
  - Add a clean local `v3` 4-family 6-key helper inside `internal/pipeline/fixture_test.go` testing:
    1. Positive end-to-end 2-family `google+openai` `BOUNDED_MOONSHOT` (`ReviewerFamily="google"`, `RefereeFamily="anthropic"`) traversing real `PaperRun` dispatch → `routeInitial` (`deepseek`) → C0/C1 (`deepseek`) / C2 (`anthropic`) / C3 (`deepseek`) → Stage 7 `pipeline-check` PASS!
    2. Negative substituted-family test: `routeInitial()` rejects a validly signed `"anthropic"` `ModeDecision` when `wantFamily == "deepseek"`.
    3. Existing `v2` 3-family `< 2` free families fail-closed tests preserved (`v4_family_test.go`).
    4. `Scorecard.WorkerTemplate` byte-identical legacy replay & mutation-rejection tests (`internal/admission/evaluate_test.go`) and no-global-templates Herdr tests (`internal/pipeline/herdr_test.go`).

---

## 5. Workstream 4 — Atomic/Resumable `trust-init` `v3` & Template-Free Runners (`V41-T04`, Unified Atomic Ticket)

### 5.1 Atomic & Crash-Resumable `trust-init --upgrade-additive` (`internal/cli/trust.go` — Closes `R1-09`, `P2-4`, `P2-5`, `R2-05`)
- **Flags:**
  - Add `--upgrade-additive` (mutually exclusive with `--force`).
  - Add repeatable `--import-prior-policy <path>` (allowed ONLY with `--upgrade-additive`; each file must be an external `0600` regular non-symlink `v2` policy whose `OwnerPub`, `SweepPub`, and 3 `RedTeamPubs` match the active trust root's 5 keys byte-for-byte; embeds its `PriorPolicy` snapshot into `v3.PriorPolicies`).
  - Keep `--templates-dir` strictly as an ignored deprecated no-op flag (NEVER created, opened, or written to; zero writes to `~/.config/herdr-core/templates/pi-neon-ro.md`).
- **Durability Helper (`R1-09`, `R2-05`):**
  - `installFile(dir *os.Root, name string, data []byte, mode os.FileMode)` writes `.init-<rand>` (`0600`), calls `f.Chmod(mode)`, `f.Sync()` (syncing final contents and mode before publication!), `f.Close()`, `dir.Rename(tmp, name)`, and syncs the parent directory via an opened directory FD (`dfd, err := dir.Open("."); dfd.Sync(); dfd.Close()`).
- **Pre-Rename Crash Cleanup (`R1-09`, `R2-05`):**
  - Under `flock(LOCK_EX|LOCK_NB)` in `--upgrade-additive` and idempotent `trust-init`, sweep ONLY leftover `.init-*` regular non-symlink owner-owned `Nlink == 1` staging files:
    - In `d/` and `keys/`: allow cleanup ONLY of mode `0600` `.init-*` files.
    - In `runners/`: allow cleanup of mode `0600` OR `0700` `.init-*` files (covering hard crashes between `f.Chmod(0700)` and `dir.Rename()` on executable shims per `R2-05`!).
  - NEVER touch non-`.init-*` files or symlinks (any unexpected extra file still fails closed!).
- **Exact State Machine (`--upgrade-additive`):**
  1. **State 1 (Clean `v2` root — 5 keys + `v2` policy):** Verify all 5 existing keys via `trustedPublicKey` (exact 89-byte strict base64 + `bytes.Equal(key, ed25519.NewKeyFromSeed(key[:32]))`) match `v2` policy; generate independent `redteam-deepseek.ed25519` (`ed25519KeyID`), `installFile` + dir `fsync`; construct `v3` policy embedding active `v2` `PriorPolicy` (+ any validated `--import-prior-policy` snapshots) and preserving `ArchiveManifestSHA256`/`AlphaXivToolNames`, `installFile` + dir `fsync`; install runners.
  2. **State 2 (Resumable partial upgrade — 6 keys + `v2` policy):** Verify the 5 `v2` keys match `v2` policy byte-for-byte; validate existing `redteam-deepseek.ed25519` via `trustedPublicKey` (including `NewKeyFromSeed` per `P2-4`) and pairwise independence (`ed25519KeyID`); REUSE it untouched; write `v3` policy + dir `fsync`; install runners.
  3. **State 3 (Already `v3` root — 6 keys + `v3` policy, idempotent re-run or resume after policy rename before runner install — `P2-5`):** Verify `policy.SchemaVersion == 3`, `policy.validate() == nil`, all 6 keys match `policy.OwnerPub`/`SweepPub`/`RedTeamPubs`, and `policy` matches `trustPolicyV3(pubs)` modulo preserved `PriorPolicies`/`ArchiveManifestSHA256`/`AlphaXivToolNames`. Reinstall runners and exit `0`.
  4. **State 4 (Corrupt/missing/extra/symlinked state):** Fail closed (exit `2`), NEVER mutate existing keys, NEVER suggest `--force` on recoverable State 2!
- **Fresh `trust-init` (no existing policy, or `--force`):** Provisions `v3` policy directly with all 4 families (6 keys), `AllowedRedTeamFamilies: ["google", "openai", "deepseek"]`, `AuxModelFamilyMap: {"gemini-helium": "google", "google-ai-ultra/gemini-helium": "google"}`, and template-free shims (`redteam-{google,openai,anthropic,deepseek}`, 20 `pc-*` shims, 8 `proof-*` shims).

### 5.2 Template-Free Runners, `bwrap` Parity & Transcript Verification (`scripts/ar-{redteam,pc,proof}-runner.py` — Closes `P1-1`, `P1-3`, `R1-11`, `R1-12`)
1. **`scripts/ar-redteam-runner.py` (Block 1 L3):**
   - Delete `template_command()`, remove `--template` and `--templates-dir`, zero reads of `~/.config/herdr-core/templates/*.md`.
   - Pinned in-repo `ROUTES`:
     - `"google"` → `model="gemini-4-neon"`, Pi interactive argv (`--provider google-ai-ultra --model gemini-4-neon --thinking high --tools read,grep,find,ls --no-mcp --no-extensions --session-dir /run/ar-transcript --no-context-files --no-skills --no-approve`), single-provider `auth.json` (`{"google-ai-ultra": ...}`), `--unshare-user --disable-userns`, ephemeral `--bind <transcript> /run/ar-transcript`.
     - `"deepseek"` → `model="deepseek-v4.1-flash"`, Pi interactive argv (`--provider opencode-go --model deepseek-v4.1-flash --thinking high --tools read,grep,find,ls --no-mcp --no-extensions --session-dir /run/ar-transcript --no-context-files --no-skills --no-approve`, NO `--no-session`), single-provider `auth.json` (`{"opencode-go": ...}`), `--unshare-user --disable-userns`, ephemeral `--bind <transcript> /run/ar-transcript`.
     - `"openai"` → `model="gpt-6.3-astra"`, pinned interactive **Codex CLI** (`codex -m gpt-6.3-astra -c model_reasoning_effort=high -s read-only -a never --no-daemon`, NO `codex exec`), isolated writable `.codex/auth.json` copy, preserving all Codex security assertions (`P1-1`).
     - `"anthropic"` → `model="claude-opus-5-5-high"`, pinned **`agy`** (`agy --no-server --dangerously-skip-permissions --model claude-opus-5-5-high`), isolated `antigravity-oauth-token` copy, isolated `settings.json` (`useG1Credits: false`, `altScreenMode: "never"`, `toolPermission: "always-proceed"`, `trustedWorkspaces: [work]`) + `onboarding.json`, `--unshare-user --disable-userns`, ephemeral `--bind <transcript> <home>/.gemini/antigravity-cli/brain`.
   - **Transcript, Served-Model & Refreshed-Auth Verification (`R1-11`, `P1-3`):**
     - Collect sensitive credential strings from BOTH original AND post-run refreshed disposable auth copy before echo screening.
     - `"anthropic"`: require non-empty `transcript_full.jsonl` via `O_NOFOLLOW`, verify `>= 1` `PLANNER_RESPONSE` and EVERY `PLANNER_RESPONSE` has `source == "MODEL"` and `model == args.model`, reject echo, extract framed answer (NO PTY fallback!).
     - `"deepseek"`: require exact 1 `.jsonl` session file in `<transcript>` (NO PTY fallback!), verify `>= 1` `role == "assistant"` record and EVERY `role == "assistant"` record has `provider == "opencode-go"` and `model == args.model`, reject echo, extract framed answer.
     - `"google"`: whenever `.jsonl` exists in `<transcript>`, verify EVERY `role == "assistant"` record has `provider == "google-ai-ultra"` and `model == args.model` and reject echo.
     - Validate exact 6 `v3` keys in `keys/`.
2. **`scripts/ar-pc-runner.py` & `scripts/ar-proof-runner.py`:**
   - Enroll `"deepseek": "deepseek-v4.1-flash"` in `ar-pc-runner.py`, update `KEYS` to exact 6 `v3` keys in both scripts, explicitly preserve `exec_pinned()` intermediary in `ar-proof-runner.py` (`R1-12`).
   - Remove `["--no-session"]` fallback in `ar-pc-runner.py:163` (mandatory `transcript` + `--session-dir /run/ar-transcript`).
   - Enforce single-provider `auth.json` isolation for `"deepseek"`, no PTY fallback for `"deepseek"`/`"anthropic"`, Pi transcript `provider`/`model` verification on all assistant turns, and original + refreshed auth echo screening.
   - Extend `internal/paper/live_host_test.go` (`TestF8LiveDrafterAndPC`) to cover `"deepseek"` (`opencode-go` canary in `auth.json` across all 5 PC roles) under live host `bwrap`.
3. **`AGENTS.md` Operational Contract Sync (`R1-16`, `P2-7`):**
   - Update `AGENTS.md:21-23` inside `V41-T04` (NOT in the version-only stamp) to document template-free in-repo runners, pinned Codex CLI for L3 `openai`, `agy / claude-opus-5-5-high`, and 4-family policy.

---

## 6. Verification & Release Exit Gate (`D-118`, `V41-T05` — Closes `R1-13`, `R2-02`, `R2-08`, `R2-09`)

### 6.1 Offline Docker L1 Gate on Linked Worktrees (Empirically Verified — Closes `R2-02`)
A linked `git worktree` stores a `.git` pointer file referencing `<main-repo>/.git/worktrees/<name>`. Mount the worktree read-write and the main repository's `.git` directory read-only at their original absolute paths so Git can resolve this pointer. The `df3-l1-sandbox:local` image needs the host Go 1.27 toolchain and module cache mounted read-only, with the toolchain on `PATH`:
```bash
WT="<abs-worktree-path>"
REPO_GIT="<abs-main-repo>/.git"
GOMOD="<host-gomodcache>"
docker run --rm --network=none --read-only \
  --tmpfs /tmp:rw,exec,nosuid,size=4g \
  -v "$WT:$WT:rw" \
  -v "$REPO_GIT:$REPO_GIT:ro" \
  -v "$HOME/.local/go:/usr/local/go:ro" \
  -v "$GOMOD:/gomodcache:ro" \
  -e PATH=/usr/local/go/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin \
  -e GOMODCACHE=/gomodcache \
  -e HOME=/tmp \
  -w "$WT" df3-l1-sandbox:local make verify-ci
```
- Because `V41-T01` lands FIRST and all downstream tickets branch from `V41-T01`, EVERY committed ticket worktree passes `make verify-ci` (real Git index scan + `--self-test` + `go test -race ./...` + `CI_PYTEST_STDLIB_TESTS` with `--require-complete` + M0 unittests) with `0` violations!

### 6.2 Stage 5 Dual Blind Code Review (`0.4.1.dev0`)
- Executed on the exact clean committed `0.4.1.dev0` SHA after `V41-T04` across two independent non-author families (`5A` spec-compliance + `5B` security/quality; ZERO `neon-worker` / `agy gemini-4-neon` per `D-144`). Zero open P0/P1 findings and `APPROVE` required before Stage 6.

### 6.3 Stage 6 Live `D-118` Exit Gate (Two-Phase Clean Ordering — Closes `R1-13`, `R2-08`, `R2-09`)
All acceptance receipts and immutable snapshots are persisted under `~/.local/state/autoresearcher/v041-acceptance/` (never `/tmp`, which was cleared on the prior host reboot).

#### Phase A — Frozen `0.4.1.dev0` Live Gate
1. Build static `0.4.1.dev0` binary (`bin/autoresearcher`) from the Stage-5-approved candidate SHA.
2. **Pre-Upgrade Immutable `v2` Historical Evidence (`Quasar-GD` + `BTN-STD-1` + Phase B Runs — Closes `R2-08`):**
   - Note on prior `/tmp`: `/tmp/ar-v040-live-acceptance` from the earlier `v0.4.0` session was cleared on host reboot (`uptime < 5h`), while the live trust root `~/.local/state/autoresearcher/trust` is STILL untouched `v2` (5 original keys from Dec 17) and the persisted `v2`-signed runs remain in `~/worktrees/ar-phase-b-pilot/runs/`.
   - Record SHA-256 of all 5 existing keys in `~/.local/state/autoresearcher/trust/keys/`.
   - Copy read-only persisted `v2` runs (`2026-12-wave3a-quasar-gd` = **`Quasar-GD`**, plus `2026-12-bsu-t1-noisy-adr`, `2026-12-bsu-t2-noisy-regret`, `2026-12-moonshot-tuza-1981`) into `~/.local/state/autoresearcher/v041-acceptance/runs/` and record per-run immutable SHA-256 file manifests.
   - **Pre-Upgrade Real `v2`-Signed `BTN-STD-1` Run (`R2-08`):** BEFORE upgrading the still-live `v2` trust root, provision and freeze a real `v2`-signed **`BTN-STD-1`** run (`~/.local/state/autoresearcher/v041-acceptance/runs/2026-12-btn-std1-conic-aarc`, `v0.4.0` format with `01_intake/Challenge.lean`, real `v2` `clearance-policy.json` signed clearance, `03_falsify/admission_scorecard.json` with `worker_template: "pi-astra-persist"`, Lean-verified `04_proof/Solution/` + `05_verify/audit-receipt.json` + `04_proof/proof_provenance.json`) and record its immutable SHA-256 file manifest.
   - Sign owner `ArchiveManifest v3` envelopes (+ `--legacy-attestation` for pre-v0.4.0 Phase B runs) into `~/.local/state/autoresearcher/v041-acceptance/archives/` and verify **pre-upgrade** `pipeline-check --archive-manifest ... --through-stage <5|7> --json` PASSES on BOTH `Quasar-GD` and `BTN-STD-1` (plus `bsu-t1`, `bsu-t2`, `moonshot-tuza-1981`) against their `v2` policies!
3. **Live Additive `trust v3` Upgrade:**
   - Record snapshot of `~/.config/herdr-core/templates/` before run.
   - Execute:
     ```bash
     bin/autoresearcher trust-init \
       --dir ~/.local/state/autoresearcher/trust \
       --upgrade-additive \
       --import-prior-policy ~/.local/state/autoresearcher/trust/clearance-policy-18.json \
       --lean-root ~/projects/autoresearcher/verification/lean
     ```
   - Verify: all 5 original `.ed25519` keys have **IDENTICAL SHA-256**; `redteam-deepseek.ed25519` created `0600` (89 bytes); `clearance-policy.json` has `schema_version: 3`, `prior_policies` (2 self-verifying `v2` snapshots: `clearance-policy.json` + `clearance-policy-18.json`), `allowed_redteam_families: ["google","openai","deepseek"]`, `aux_model_family_map` with `gemini-helium`; ZERO files created/modified under `~/.config/herdr-core/templates/`.
   - Re-run `bin/autoresearcher trust-init --dir ~/.local/state/autoresearcher/trust` (idempotence: exit `0`, all 6 keys unchanged).
4. **Post-Upgrade Historical `v2` Replay under Live `v3` Policy:**
   - Run `bin/autoresearcher pipeline-check --run-dir <run> --clearance-policy ~/.local/state/autoresearcher/trust/clearance-policy.json --archive-manifest <manifest> [--legacy-attestation <att>] --through-stage <5|7> --json` on **`Quasar-GD`**, **`BTN-STD-1`**, `bsu-t1`, `bsu-t2`, and `moonshot-tuza-1981` → 5/5 `PASS` with unchanged per-run file hashes!
5. **Live Runner Smokes (Signed + Transcript-Verified):**
   - **Signed DeepSeek PC Smoke:** Execute installed `~/.local/state/autoresearcher/trust/runners/pc-router-deepseek` against a minimal read-only evidence fixture (proving live `opencode-go/deepseek-v4.1-flash` inside `bwrap`, non-empty `/run/ar-transcript/*.jsonl` verified with `provider=="opencode-go"` & `model=="deepseek-v4.1-flash"`, and Go `novelty.VerifyV3` validating the emitted `ModeDecisionEnvelope` Ed25519 signature against live `v3` policy).
   - **Live DeepSeek L3 Smoke:** Execute installed `~/.local/state/autoresearcher/trust/runners/redteam-deepseek` on a minimal synthetic claim JSON and verify exit `0`, valid JSON vote with `served_model == "deepseek-v4.1-flash"`, and non-empty verified Pi session transcript (confirming `--session-dir` persisted session ID for Pi's `withSessionHeader` `x-opencode-session`).
   - **Live Proof Runner / `ar_tools` Smoke:** Execute host `node v22` golden tests (`engine/tests/test_v4_host_tools.py`) + verify installed `ar-proof-runner.py` RO dark `settings.json` & `exec_pinned()`.
6. **Host Test Suites:** Run `go test -tags=host_lean -race -p 1 ./...` and host `pytest engine/tests/test_public_hygiene.py engine/tests/test_proof_runner.py engine/tests/test_redteam_runner.py engine/tests/test_pc_runner.py engine/tests/test_v4_host_tools.py`.
7. **Off-Git Private Denylist Provisioning:** Populate `~/.local/state/autoresearcher/private-hygiene-hashes.txt` (`0600`) with SHA-256 hashes of strictly private/unpublished identifiers (the off-Git private-materials directory slug + unpublished draft slugs; NEVER echoed to logs/chat/Git!).

#### Phase B — Version-Only `0.4.1` Stamp, Exact-Final-SHA Re-Verify & `git push origin main` (`R2-09`)
1. Apply strictly version-only commit (`0.4.1.dev0` → `0.4.1`) across `VERSION`, `pyproject.toml`, `internal/version/{version.txt,version_test.go}` using the owner's GitHub noreply email identity.
2. Fast-forward local `main`, rebuild static `~/projects/autoresearcher/bin/autoresearcher` (`0.4.1`), re-run idempotent `bin/autoresearcher trust-init --dir ~/.local/state/autoresearcher/trust` (exit `0`, 6 keys untouched).
3. On the **EXACT final `main` SHA**:
   - Run offline Docker L1 `make verify-ci` (mounting host `GOMODCACHE` `:ro` AND `~/.local/state/autoresearcher/private-hygiene-hashes.txt:/private-hashes.txt:ro -e AR_PRIVATE_HYGIENE_HASHES=/private-hashes.txt`).
   - Run host `AR_PRIVATE_HYGIENE_HASHES=~/.local/state/autoresearcher/private-hygiene-hashes.txt make verify-public-hygiene` (verifies BOTH `python3 -B` and `python3 -B -O`).
   - Run outgoing range audits:
     - `python3 -B verification/gates/verify_public_hygiene.py --check-range 036e652..HEAD --legacy-header-until fe4f429 --private-denylist ~/.local/state/autoresearcher/private-hygiene-hashes.txt` → `0` violations!
     - `python3 -B verification/gates/verify_public_hygiene.py --check-range fe4f429..HEAD --private-denylist ~/.local/state/autoresearcher/private-hygiene-hashes.txt` → `0` violations (zero header exemptions on ALL new `v0.4.1` commits!).
   - Re-run host `pytest engine/tests/test_public_hygiene.py engine/tests/test_proof_runner.py engine/tests/test_redteam_runner.py engine/tests/test_pc_runner.py engine/tests/test_v4_host_tools.py` on the exact final `main` SHA (`R2-09`)!
   - Re-verify archival replay on **`Quasar-GD`**, **`BTN-STD-1`**, `bsu-t1`, `bsu-t2`, and `moonshot-tuza-1981` with the exact final `0.4.1` binary (5/5 `PASS`, unchanged hashes) and write `~/.local/state/autoresearcher/v041-acceptance/ACCEPTANCE_MANIFEST.json` recording the final SHA, binary SHA-256, key SHA-256s, and every gate receipt.
   - Remove temporary `ar-v041` worktree(s).
4. **Stop/Rollback Conditions:** Abort push immediately if ANY check above is non-zero, if any of the 5 pre-existing trust keys changed SHA-256, if `git status --porcelain` is non-empty, or if `origin/main` diverged from `036e652` (never `--force`!).
5. **Push:** `git push origin main` (authorized by `D-116` + `D-147` Q3; NO public tag/release!), and verify `git rev-parse main == git rev-parse origin/main`.
