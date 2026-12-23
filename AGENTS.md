# Autoresearcher operating contract

[CHARTER.md](CHARTER.md) governs scientific acceptance. For dispatch and review, follow `docs/TEAM_LEAD_ROLE_CONTRACT.md` in the Darkfactory checkout. Its controller rules supersede historical queue instructions, including those in the charter.

## Engineering workflow (D-133)

Follow `~/.agents/RULES.md` and `dfc` / interactive Herdr (`hc-space "Autoresearcher"`) workflows. Git preserves scientific evidence. Never revive retired dispatchers (D-123), edit `book.db` directly, or launch headless workers (`codex exec` / `devin --print` / `pi -p`).

1. **Research.** Inspect the checkout and existing owner decisions before asking about unresolved product choices.
2. **Specify.** Write the spec, plan and atomic single-repository tickets (D-21, D-103). Define `allowed_paths`, failure cases, tests and completion criteria.
3. **Review the spec.** Run `dfc spec-review` with an independent non-author family and the full session log. Route owner decisions through `dfc decide`. Require `pass`, `OpenFindings == 0` and a pinned `ManifestSHA256` before implementation.
4. **Implement.** Submit the validated `plan.json` via `dfc enqueue`. Use one isolated worktree per ticket. Enforce the scope fence, offline L1, `code-quality` checks and hygiene (no secrets, PII or retired models).
5. **Review the code.** Run parallel blind 5A (`spec_critic`) and 5B (`critic`) reviews on the exact clean candidate SHA, independent of the worker family. Record immutable `book.Proof` receipts. If critics must share a family, use fresh independent contexts and record `SharedCriticFamily = true`.
6. **Verify live (D-118).** Serialize authorized fast-forward-only promotions. Match the running binary or service SHA-256 to the release and run real health, smoke and client checks. Report pending hosts and label undeployed changes `[CODE ONLY — NOT ENABLED LIVE]`. Deliver the evidence for explicit owner `ACCEPTED` sign-off. Fixtures alone do not establish live operation.

Only the controller's verified non-`hardened` fast track may shorten this flow: at most one file and 20 changed lines, no binary, rename or mode-only changes. An owner `urgent_fast_track` decision lifts only the line cap. Scope, L1, hygiene and blind 5B still apply.

## Routing and authority

- **Narrow D-88 / D-137:** Exclude OpenAI/Codex ONLY from live offensive red-team, prompt-injection fuzzing, or CVE-exploit harnesses. Ordinary defensive code, `bwrap` Lean sandboxes, isolated builds, and code review ARE fully allowed on OpenAI / `GPT-6.3 Astra`.
- Launch workers and reviewers via `dfc` or interactive Herdr. The installed in-repo runners pin template-free `hc-space "Autoresearcher" --bg --raw … -- <bwrap> <argv>` routes. Do not change proxy, routing or cloud settings.
- Use Astra for primary proof work and Neon for cross-family proofs. L3 reviewers must be independent of the prover: `openai` uses pinned interactive Codex CLI (`gpt-6.3-astra`, read-only, no daemon); `google` uses native agy (`gemini-4-neon-high`) for socketless L3/PC/Strategist/Critic; `deepseek` uses Pi (`opencode-go/deepseek-v4.1-flash`).
- Trust v3 enrolls four families. Reserve `anthropic` (`agy / claude-opus-5-5-high`) for final SIAM refereeing, spec-drift audits and deadlocks. `AllowedRedTeamFamilies: ["google", "openai", "deepseek"]` excludes Opus from routine L3 sweeps. Migrate v2 with `trust-init --upgrade-additive`, never `--force`.
- Follow `D-23` / `D-116`: verified green code (L1 + cross-family L2 `APPROVE` + 0-PII/0-secret hygiene) commits locally and promotes cleanly via `cloud-hub`; explicit owner confirmation is required for Hard Red Stops (force-push/history rewrite, destructive deletes, spend-cap overrun, publishing external papers/corpora, or external messages).

## Scientific evidence

Run heavy host Lean commands through `scripts/ar-lean-guard --require-cgroup -- …`, one `leanchecker` module at a time. See [Lean resource guard](docs/LEAN_RESOURCE_GUARD.md).

Follow the seven stages under `runs/<id>/` (`01_intake` through `07_referee`). Provision external trust and the pinned Mathlib index with `trust-init` (upgrade without `--force`). Check registry health with `novelty-doctor`. Run `novelty-check` on the frozen intake, then `falsify-run` and `admit`.

- **Stages 4–5 (v0.4.0):** Follow [docs/PIPELINE_V040.md](docs/PIPELINE_V040.md). Require fresh positive live admission. `proof-run` starts with Fast Pass for `STANDARD` or Blueprint Portfolio for `BOUNDED_MOONSHOT`; Stage 4.5 simplification follows verified proof automatically. Use offline `loogle-local` and `sublemma-falsify`; only the controller may perform `midproof-lookup` for an active Strategist. For authenticated reuse, run `proof-import` then one-shot `proof-simplify`. After interruption use `proof-run --recover`, never reset the budget or edit signed evidence.
- **Stages 6–7:** Follow [docs/PIPELINE_V030.md](docs/PIPELINE_V030.md) after live Stage 5 passes. `paper-run` requires two distinct trusted reviewer families outside **all** proof contributors. Only the owner may use `paper-override-sign` for eligible non-soundness exceptions. Use `pipeline-check` at every handoff, ending with `--through-stage 7` after the PC decision. Archive replay grants no compute authority.

Use the [roadmap](docs/ROADMAP.md), [engine R&D backlog](docs/ENGINE_BACKLOG.md), [domain pack](domains/ogu_aro/), [profiles](pipeline/profiles.json) and [skills](.agents/skills/). Write code, research, guides and factory artifacts in English; always pair every finished canonical English paper with a concise Russian companion explainer (`EXPLAINER_RU.md`, see `.agents/skills/territory-dossier/SKILL.md`), and follow the domain EN–RU glossary (e.g., [OGU/ARO glossary](domains/ogu_aro/GLOSSARY_EN_RU.md)) in both `EXPLAINER_RU.md` and any optional Russian draft or translation.

Replay the executable Graveyard, an exact nonempty grid and T1–T7 before proof, under both `-B` and `-B -O`. Keep refuted parents and their witnesses; refine in a new child. Never weaken frozen Lean models or goals. Cite physical pages and SHA-256 for external claims, deterministic checkers or kernel-checked declarations for internal results. Neither a model nor the author can attest a result. Only the owner sets `attested`.
