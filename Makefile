.PHONY: verify verify-all verify-ci verify-ci-cover verify-legacy verify-engine verify-corpus verify-m0 verify-transfer verify-counterexamples verify-falsifiers verify-lean verify-lean-compile verify-claim verify-atlas verify-literature verify-discovery verify-remote verify-run02 verify-guides verify-learn verify-public-hygiene

PYTHON ?= python3

# Keep provider credentials, user tool flags and pytest selectors out of the offline run.
OFFLINE_PASSTHROUGH = GOTMPDIR GOROOT GOMODCACHE GOCACHE GOPATH TMPDIR LEAN_NUM_THREADS OPENBLAS_NUM_THREADS MKL_NUM_THREADS OMP_NUM_THREADS
OFFLINE_ENV = env -i HOME="$$HOME" PATH="$$PATH" LANG=C.UTF-8 LC_ALL=C.UTF-8 \
	GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_ALLOW_PROTOCOL=file GIT_TERMINAL_PROMPT=0 \
	GOPROXY=off GOTOOLCHAIN=local GOSUMDB=off GOTELEMETRY=off GOENV=off GOWORK=off \
	PYTHONDONTWRITEBYTECODE=1 \
	ELAN_HOME="$${ELAN_HOME:-$$HOME/.elan}" ELAN_TOOLCHAIN="$$(cat verification/lean/lean-toolchain)" \
	LAKE_NO_CACHE=true NEXT_TELEMETRY_DISABLED=1 PYTEST_DISABLE_PLUGIN_AUTOLOAD=1 \
	$(foreach key,$(OFFLINE_PASSTHROUGH),$(if $($(key)),$(key)="$$$(key)"))
# Forward even an explicitly empty setting (invalid), but keep the unset default optional.
HYGIENE_ENV = $(OFFLINE_ENV) $(if $(filter undefined,$(origin AR_PRIVATE_HYGIENE_HASHES)),,AR_PRIVATE_HYGIENE_HASHES="$$AR_PRIVATE_HYGIENE_HASHES")
OFFLINE_GO_ENV = $(OFFLINE_ENV) XDG_CONFIG_HOME="$$config"
OFFLINE_TEST_ENV = $(OFFLINE_ENV) ARO_LH_REPO="$$ARO_LH_REPO" ARO_STYLE_LINTER="$$ARO_STYLE_LINTER"
OFFLINE_PYTHON = $(if $(findstring /,$(PYTHON)),$(abspath $(PYTHON)),$(PYTHON))

# Inside rootless sandboxes (/tmp mounted noexec, GOTMPDIR mounted exec), keep Go's build
# cache and test TMPDIR on GOTMPDIR so `go run` cache hits and `t.TempDir()` helpers execute cleanly.
# When redirecting from /tmp/gocache, preserve any pre-warmed stdlib cache (from df3 or /tools/gocache).
RESOLVE_GO_EXEC_ENV = gocache="$${GOCACHE:-$$HOME/.cache/go-build}"; tmpdir="$${TMPDIR:-/tmp}"; if [ -n "$${GOTMPDIR:-}" ]; then tmpdir="$$GOTMPDIR"; case "$$gocache" in ""|/tmp|/tmp/*) prev_gocache="$$gocache"; gocache="$$GOTMPDIR/gocache"; if [ ! -d "$$gocache" ]; then if [ -n "$$prev_gocache" ] && [ -d "$$prev_gocache" ] && [ -n "$$(ls -A "$$prev_gocache" 2>/dev/null)" ]; then cp -r "$$prev_gocache" "$$gocache"; elif [ -d /tools/gocache ]; then cp -r /tools/gocache "$$gocache"; else mkdir -p "$$gocache"; fi; fi ;; esac; mkdir -p "$$gocache"; fi

CI_PYTEST_STDLIB_TESTS = \
	tests/test_ar_lean_guard.py \
	engine/tests/test_anti_toy_gate.py \
	engine/tests/test_apollo_cascade.py \
	engine/tests/test_aro_bench_unit.py \
	engine/tests/test_certificates.py \
	engine/tests/test_colab_worker.py \
	engine/tests/test_compressor.py \
	engine/tests/test_hypothesis_tree.py \
	engine/tests/test_memory_graveyard.py \
	engine/tests/test_memory_proof_library.py \
	engine/tests/test_memory_semantic_index.py \
	engine/tests/test_pc_runner.py \
	engine/tests/test_proof_runner.py \
	engine/tests/test_public_hygiene.py \
	engine/tests/test_redteam_runner.py \
	engine/tests/test_semantic_mathlib_unit.py \
	engine/tests/test_sublemma_falsifier.py \
	engine/tests/test_falsify_num_unit.py \
	engine/tests/test_v4_memory.py \
	engine/tests/test_w2_eval.py \
	engine/tests/test_v050_eval.py \
	learn/tests/test_build_pack.py \
	learn/tests/test_push_and_pull_unit.py::TestPushAndPullUnit::test_multipart_payload_contains_files_and_paths_in_order \
	learn/tests/test_push_and_pull_unit.py::TestPushAndPullUnit::test_dry_run_makes_zero_http_calls_and_writes_no_state \
	learn/tests/test_push_and_pull_unit.py::TestPushAndPullUnit::test_push_idempotent_repeat_skips_unchanged_and_force_reuploads \
	learn/tests/test_push_and_pull_unit.py::TestPushAndPullUnit::test_push_fails_closed_on_sources_503_with_zero_posts \
	learn/tests/test_push_and_pull_unit.py::TestPushAndPullUnit::test_push_and_study_against_mock_http_server \
	learn/tests/test_push_and_pull_unit.py::TestPushAndPullUnit::test_push_raises_on_models_not_configured_or_partial_failure \
	learn/tests/test_push_and_pull_unit.py::TestPushAndPullUnit::test_practice_raises_when_graph_has_no_topic_propositions \
	learn/tests/test_push_and_pull_unit.py::TestPushAndPullUnit::test_fetch_topic_propositions_caps_at_64_picks \
	learn/tests/test_push_and_pull_unit.py::TestPushAndPullUnit::test_resp_read_timeout_error_handled_cleanly_in_api_and_cli \
	learn/tests/test_push_and_pull_unit.py::TestPushAndPullUnit::test_pull_subprocess_timeout_handled_cleanly

verify: verify-claim

verify-all: verify-tables verify-corpus verify-m0 verify-transfer verify-counterexamples verify-falsifiers verify-lean verify-claim verify-atlas verify-literature verify-discovery verify-remote verify-run02 verify-guides verify-learn verify-public-hygiene

.PHONY: build-mathlib-semantic
TRUST_DIR ?= $(HOME)/.local/state/autoresearcher/trust
build-mathlib-semantic:
	@set -eu; config=$$(mktemp -d); \
		trap 'rm -rf "$$config"' EXIT; \
		$(RESOLVE_GO_EXEC_ENV); \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go telemetry off; \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go run ./cmd/autoresearcher mathlib-semantic --build --trust-dir "$(TRUST_DIR)" $(if $(LEAN_ROOT),--lean-root "$(LEAN_ROOT)",)

.PHONY: verify-v5 verify-offline
# Go 1.27 reads telemetry mode from its configuration directory. Leave the host setting alone.
verify-v5:
	@set -eu; config=$$(mktemp -d); \
		trap 'rm -rf "$$config"' EXIT; \
		$(RESOLVE_GO_EXEC_ENV); \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go telemetry off; \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go vet -tags=host_lean ./...; \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go test -tags=host_lean -race -count=1 -timeout=40m ./...

.PHONY: verify-tables
verify-tables:
	@set -eu; config=$$(mktemp -d); \
		trap 'rm -rf "$$config"' EXIT; \
		$(RESOLVE_GO_EXEC_ENV); \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go telemetry off; \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go run ./cmd/autoresearcher table-check --producer star-convex --tex internal/tablecheck/testdata/star_convex_p3.tex --label tab:pep

# Self-contained offline L1 gate inside rootless read-only df3-l1-sandbox:local.
verify-ci:
	@set -eu; config=$$(mktemp -d); logs=$$(mktemp -d); \
		trap 'rm -rf "$$config" "$$logs"' EXIT; \
		$(RESOLVE_GO_EXEC_ENV); \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go telemetry off; \
		( \
			$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" $(MAKE) --no-print-directory verify-tables && \
			$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go vet ./... \
		) >"$$logs/vet_tables.log" 2>&1 & pid_vt=$$!; \
		( \
			$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go test -race -count=1 -timeout=20m ./... \
		) >"$$logs/go_test.log" 2>&1 & pid_gt=$$!; \
		( \
			$(HYGIENE_ENV) $(PYTHON) -B verification/gates/verify_public_hygiene.py --self-test && \
			$(HYGIENE_ENV) $(PYTHON) -B verification/gates/verify_public_hygiene.py && \
			$(OFFLINE_ENV) $(PYTHON) -B verification/gates/verify_lean.py --mode=static --self-test && \
			$(OFFLINE_ENV) $(PYTHON) -B verification/gates/verify_lean.py --mode=static && \
			$(OFFLINE_ENV) $(PYTHON) -B -m pytest --require-complete -rs -o cache_dir=/tmp/pytest_cache -q $(CI_PYTEST_STDLIB_TESTS) && \
			$(OFFLINE_ENV) $(PYTHON) -B -O -m unittest discover -s tests -p test_ar_lean_guard.py \
		) >"$$logs/py_ci.log" 2>&1 & pid_py=$$!; \
		( \
			$(OFFLINE_ENV) sh -c 'cd verification/oracles/m0 && exec "$(PYTHON)" -B -m unittest discover -s pilot/baseline -p "test_*.py"' \
		) >"$$logs/m0_base.log" 2>&1 & pid_m0b=$$!; \
		( \
			$(OFFLINE_ENV) sh -c 'cd verification/oracles/m0 && exec "$(PYTHON)" -B -m unittest discover -s pilot/checkers -p "test_*.py"' \
		) >"$$logs/m0_chk.log" 2>&1 & pid_m0c=$$!; \
		status=0; \
		wait "$$pid_vt" || status=$$?; \
		wait "$$pid_gt" || status=$$?; \
		wait "$$pid_py" || status=$$?; \
		wait "$$pid_m0b" || status=$$?; \
		wait "$$pid_m0c" || status=$$?; \
		for f in vet_tables.log go_test.log py_ci.log m0_base.log m0_chk.log; do \
			cat "$$logs/$$f"; \
		done; \
		exit "$$status"

# Coverage-instrumented L1 gate emitting valid LCOV to $$QG_LCOV (default .scratch/quality/coverage.lcov).
verify-ci-cover:
	@set -eu; config=$$(mktemp -d); work=$$(mktemp -d); \
		trap 'rm -rf "$$config" "$$work"' EXIT; \
		$(RESOLVE_GO_EXEC_ENV); \
		cover="$$work/go.cover"; \
		if [ -n "$${QG_LCOV:-}" ]; then \
			lcov_out="$$QG_LCOV"; lcov_mode="append"; \
		else \
			lcov_out=".scratch/quality/coverage.lcov"; lcov_mode="write"; \
		fi; \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go telemetry off; \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go vet ./...; \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go test -race -count=1 -timeout=20m -covermode=atomic -coverpkg=./cmd/...,./internal/... -coverprofile="$$cover" ./...; \
		printf '%s\n' \
			'import pathlib, re, sys' \
			'cover_path, lcov_path = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])' \
			'append_mode = sys.argv[3] == "append"' \
			'mod = ""' \
			'for line in pathlib.Path("go.mod").read_text(encoding="utf-8").splitlines():' \
			'    s = line.strip()' \
			'    if s.startswith("module "):' \
			'        mod = s.split()[1].strip()' \
			'        break' \
			'prefix = (mod + "/") if mod else ""' \
			'pat = re.compile(r"^(.+):(\d+)\.\d+,(\d+)\.\d+\s+(\d+)\s+(\d+)$$")' \
			'files = {}' \
			'for raw in cover_path.read_text(encoding="utf-8").splitlines():' \
			'    if not raw or raw.startswith("mode:"):' \
			'        continue' \
			'    m = pat.match(raw)' \
			'    if not m:' \
			'        raise SystemExit(f"invalid coverprofile line: {raw}")' \
			'    src, s_ln, e_ln, stmts, cnt = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5))' \
			'    if stmts == 0:' \
			'        continue' \
			'    rel = src[len(prefix):] if prefix and src.startswith(prefix) else src' \
			'    if not pathlib.Path(rel).is_file():' \
			'        continue' \
			'    hits = files.setdefault(rel, {})' \
			'    for ln in range(s_ln, e_ln + 1):' \
			'        hits[ln] = hits.get(ln, 0) + cnt' \
			'out_lines = []' \
			'total_da = 0' \
			'for rel in sorted(files):' \
			'    hits = files[rel]' \
			'    if not hits:' \
			'        continue' \
			'    out_lines.append("TN:")' \
			'    out_lines.append(f"SF:{rel}")' \
			'    lh = 0' \
			'    for ln in sorted(hits):' \
			'        c = hits[ln]' \
			'        if c > 0:' \
			'            lh += 1' \
			'        out_lines.append(f"DA:{ln},{c}")' \
			'        total_da += 1' \
			'    out_lines.append(f"LF:{len(hits)}")' \
			'    out_lines.append(f"LH:{lh}")' \
			'    out_lines.append("end_of_record")' \
			'if total_da == 0:' \
			'    raise SystemExit("no LCOV DA records generated from coverprofile")' \
			'lcov_path.parent.mkdir(parents=True, exist_ok=True)' \
			'with lcov_path.open("a" if append_mode else "w", encoding="utf-8") as fh:' \
			'    fh.write("\n".join(out_lines) + "\n")' \
			'print(f"LCOV OK: {len(files)} files, {total_da} lines -> {lcov_path}")' \
			| $(OFFLINE_ENV) $(PYTHON) -B - "$$cover" "$$lcov_out" "$$lcov_mode"; \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" $(MAKE) --no-print-directory verify-tables; \
		$(HYGIENE_ENV) $(PYTHON) -B verification/gates/verify_public_hygiene.py --self-test; \
		$(HYGIENE_ENV) $(PYTHON) -B verification/gates/verify_public_hygiene.py; \
		$(OFFLINE_ENV) $(PYTHON) -B verification/gates/verify_lean.py --mode=static --self-test; \
		$(OFFLINE_ENV) $(PYTHON) -B verification/gates/verify_lean.py --mode=static; \
		$(OFFLINE_ENV) $(PYTHON) -B -m pytest --require-complete -rs -o cache_dir=/tmp/pytest_cache -q $(CI_PYTEST_STDLIB_TESTS); \
		$(OFFLINE_ENV) $(PYTHON) -B -O -m unittest discover -s tests -p test_ar_lean_guard.py; \
		$(OFFLINE_ENV) sh -c 'cd verification/oracles/m0 && "$(PYTHON)" -B -m unittest discover -s pilot/baseline -p "test_*.py" && "$(PYTHON)" -B -m unittest discover -s pilot/checkers -p "test_*.py"'

# Isolated legacy v4/v5 verification (host Lean + full Python venv).
verify-legacy:
	@set -eu; config=$$(mktemp -d); \
		trap 'rm -rf "$$config"' EXIT; \
		$(RESOLVE_GO_EXEC_ENV); \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go telemetry off; \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go vet -tags=host_lean ./internal/v5/...; \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go test -tags=host_lean -race -count=1 -timeout=40m ./internal/v5/...; \
		$(OFFLINE_ENV) $(PYTHON) -B -m pytest --require-complete -rs -o cache_dir=/tmp/pytest_cache -q verification/test_v5_cli.py verification/test_v4_lean_parity.py engine/tests

verify-offline: verify-tables
	@test -f "$$ARO_LH_REPO/.next/standalone/server.js" && \
		test -f "$$ARO_LH_REPO/skills/learnharness/scripts/graph.py" && command -v node >/dev/null || \
		{ echo 'Set ARO_LH_REPO to a built LearnHarness v0.7.0 checkout and install Node.js' >&2; exit 1; }
	@test -f "$$ARO_STYLE_LINTER" || \
		{ echo 'Set ARO_STYLE_LINTER to the technical style linter' >&2; exit 1; }
	@$(OFFLINE_TEST_ENV) $(PYTHON) -B -c 'import json, os, pathlib, sys; \
		root = pathlib.Path(os.environ["ARO_LH_REPO"]); \
		json.loads((root/"package.json").read_text()).get("version") == "0.7.0" or sys.exit("Expected LearnHarness v0.7.0")'
	@set -eu; config=$$(mktemp -d); trap 'rm -rf "$$config"' EXIT; \
		$(RESOLVE_GO_EXEC_ENV); \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go telemetry off; \
		mkdir -p bin; \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go build -o bin/autoresearcher ./cmd/autoresearcher; \
		$(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go build -o bin/ar-v6 ./cmd/ar-v6; \
		replay=$$($(OFFLINE_GO_ENV) GOCACHE="$$gocache" TMPDIR="$$tmpdir" go run ./internal/novelty/testdata/offline "$$config"); \
		$(OFFLINE_TEST_ENV) AR_V6_VERIFY_ARGS="$$replay" $(PYTHON) -B -m pytest --require-complete -q -rs; \
		$(OFFLINE_TEST_ENV) AR_V6_VERIFY_ARGS="$$replay" $(PYTHON) -B -O -m pytest --require-complete -q -rs
	@$(OFFLINE_TEST_ENV) $(MAKE_COMMAND) PYTHON="$(OFFLINE_PYTHON)" verify-v5 verify-all verify-lean-compile

verify-engine:
	@$(PYTHON) -B -m pytest -q engine domains
	@$(PYTHON) -B -O -m pytest -q engine domains

verify-corpus:
	@$(PYTHON) -B verification/gates/verify_baseline.py corpus
	@$(PYTHON) -B -O verification/gates/verify_baseline.py corpus

verify-m0:
	@cd verification/oracles/m0 && $(PYTHON) -B -m unittest discover -s pilot/baseline -p 'test_*.py'
	@cd verification/oracles/m0 && $(PYTHON) -B -m unittest discover -s pilot/checkers -p 'test_*.py'
	@cd verification/oracles/m0 && $(PYTHON) -B -O -m unittest discover -s pilot/baseline -p 'test_*.py'
	@cd verification/oracles/m0 && $(PYTHON) -B -O -m unittest discover -s pilot/checkers -p 'test_*.py'

verify-transfer:
	@$(PYTHON) -B -O -c 'import json, subprocess, sys; \
	a = subprocess.check_output(["$(PYTHON)", "-B", "research/claims/bridge-transfer-v1/check.py"], text=True); \
	b = subprocess.check_output(["$(PYTHON)", "-B", "-O", "research/claims/bridge-transfer-v1/check.py"], text=True); \
	(a == b) or sys.exit("normal vs -O stdout mismatch"); \
	d = json.loads(a); \
	(d["status"] == "checks_completed" and len(d["results"]) == 4) or sys.exit("unexpected transfer-v1 summary"); \
	tot = sum(len(r["controls"]) for r in d["results"]); \
	acc = sum(1 for r in d["results"] for c in r["controls"] if c["observation"] == "accepted"); \
	rej = sum(1 for r in d["results"] for c in r["controls"] if c["observation"] == "rejected"); \
	((tot, acc, rej) == (32, 16, 16)) or sys.exit(f"unexpected counts: {(tot, acc, rej)}"); \
	print(f"BRIDGE TRANSFER-V1 OK: 4 cases, {tot} controls ({acc} accepted, {rej} rejected), -B/-O byte-identical")'

verify-counterexamples:
	@$(PYTHON) -B research/counterexamples/D1-baseline/checks/check_candidate_v2.py research/counterexamples/D1-baseline/checks/candidate-v1.json >/dev/null && echo "COUNTEREXAMPLE D1 OK"
	@$(PYTHON) -B research/counterexamples/D2-structured/checks/certificate_check_v2.py >/dev/null && echo "COUNTEREXAMPLE D2-cert OK"
	@$(PYTHON) -B research/counterexamples/D2-structured/checks/trajectory_check_v2.py >/dev/null && echo "COUNTEREXAMPLE D2-traj OK"
	@$(PYTHON) -B research/counterexamples/E-rank1/checks/rank_one_check.py >/dev/null && echo "COUNTEREXAMPLE E-rank1 OK"
	@$(PYTHON) -B research/counterexamples/astra-probe-AS1/checks/check.py >/dev/null && echo "ASTRA PROBE A-S1 (38 checks) OK"
	@$(PYTHON) -B research/counterexamples/O8-sion-gap/checks/check_o8_gap.py >/dev/null && echo "COUNTEREXAMPLE O8-sion-gap (-B) OK"
	@$(PYTHON) -B -O research/counterexamples/O8-sion-gap/checks/check_o8_gap.py >/dev/null && echo "COUNTEREXAMPLE O8-sion-gap (-B -O) OK"
	@$(PYTHON) -B research/counterexamples/O4-supermodular-synergy/checks/check_o4_synergy.py >/dev/null && echo "COUNTEREXAMPLE O4-supermodular-synergy (-B) OK"
	@$(PYTHON) -B -O research/counterexamples/O4-supermodular-synergy/checks/check_o4_synergy.py >/dev/null && echo "COUNTEREXAMPLE O4-supermodular-synergy (-B -O) OK"
	@$(PYTHON) -B research/counterexamples/O1-fullrank-shear-gap/checks/check_o1_shear_gap.py >/dev/null && echo "COUNTEREXAMPLE O1-fullrank-shear-gap (-B) OK"
	@$(PYTHON) -B -O research/counterexamples/O1-fullrank-shear-gap/checks/check_o1_shear_gap.py >/dev/null && echo "COUNTEREXAMPLE O1-fullrank-shear-gap (-B -O) OK"
	@$(PYTHON) -B research/counterexamples/O2-separable-lifting-gap/checks/check_o2_lifting_gap.py >/dev/null && echo "COUNTEREXAMPLE O2-separable-lifting-gap (-B) OK"
	@$(PYTHON) -B -O research/counterexamples/O2-separable-lifting-gap/checks/check_o2_lifting_gap.py >/dev/null && echo "COUNTEREXAMPLE O2-separable-lifting-gap (-B -O) OK"

verify-falsifiers:
	@$(PYTHON) -B -m verification.falsifiers.battery_t1_t7
	@$(PYTHON) -B -O -m verification.falsifiers.battery_t1_t7
	@$(PYTHON) -B -m unittest discover -s verification/falsifiers/tests -p 'test_*.py'
	@$(PYTHON) -B -O -m unittest discover -s verification/falsifiers/tests -p 'test_*.py'

verify-lean:
	@$(PYTHON) -B verification/gates/verify_lean.py --mode=static
	@$(PYTHON) -B verification/gates/verify_lean.py --self-test
	@$(PYTHON) -B -O verification/gates/verify_lean.py --mode=static
	@$(PYTHON) -B -O verification/gates/verify_lean.py --self-test

verify-lean-compile:
	@$(PYTHON) -B verification/gates/verify_lean.py --mode=compile

verify-claim:
	@$(PYTHON) -B verification/gates/verify_claim.py --gate=all
	@$(PYTHON) -B verification/gates/verify_claim.py --self-test
	@$(PYTHON) -B -O verification/gates/verify_claim.py --gate=g2
	@$(PYTHON) -B -O verification/gates/verify_claim.py --self-test

verify-atlas:
	@$(PYTHON) -B research/atlas/verify_atlas.py
	@$(PYTHON) -B research/atlas/verify_atlas.py --self-test
	@$(PYTHON) -B -O research/atlas/verify_atlas.py
	@$(PYTHON) -B -O research/atlas/verify_atlas.py --self-test

verify-literature:
	@$(PYTHON) -B research/literature/verify_literature.py
	@$(PYTHON) -B research/literature/verify_literature.py --self-test
	@$(PYTHON) -B -m unittest discover -s research/literature/tests -p 'test_*.py'
	@$(PYTHON) -B -O research/literature/verify_literature.py
	@$(PYTHON) -B -O research/literature/verify_literature.py --self-test
	@$(PYTHON) -B -O -m unittest discover -s research/literature/tests -p 'test_*.py'

verify-discovery:
	@$(PYTHON) -B research/discovery/verify_discovery.py
	@$(PYTHON) -B research/discovery/verify_discovery.py --self-test
	@$(PYTHON) -B -m unittest discover -s research/discovery/tests -p 'test_*.py'
	@$(PYTHON) -B -O research/discovery/verify_discovery.py
	@$(PYTHON) -B -O research/discovery/verify_discovery.py --self-test
	@$(PYTHON) -B -O -m unittest discover -s research/discovery/tests -p 'test_*.py'

verify-remote:
	@$(PYTHON) -B research/remote/verify_remote.py
	@$(PYTHON) -B research/remote/verify_remote.py --self-test
	@$(PYTHON) -B -O research/remote/verify_remote.py
	@$(PYTHON) -B -O research/remote/verify_remote.py --self-test

verify-run02:
	@$(PYTHON) -B research/discovery/significance_gate.py --self-test
	@$(PYTHON) -B -O research/discovery/significance_gate.py --self-test
	@$(PYTHON) -B research/discovery/run02/run02_falsify.py
	@$(PYTHON) -B -O research/discovery/run02/run02_falsify.py

verify-guides:
	@$(PYTHON) -B verification/gates/verify_guides.py
	@$(PYTHON) -B verification/gates/verify_guides.py --self-test
	@$(PYTHON) -B -O verification/gates/verify_guides.py
	@$(PYTHON) -B -O verification/gates/verify_guides.py --self-test

verify-learn:
	@$(PYTHON) -B -m unittest discover -s learn/tests -p 'test_*.py' -v
	@$(PYTHON) -B -O -m unittest discover -s learn/tests -p 'test_*.py' -v

verify-public-hygiene:
	@$(HYGIENE_ENV) $(PYTHON) -B verification/gates/verify_public_hygiene.py
	@$(HYGIENE_ENV) $(PYTHON) -B verification/gates/verify_public_hygiene.py --self-test
	@$(HYGIENE_ENV) $(PYTHON) -B -O verification/gates/verify_public_hygiene.py
	@$(HYGIENE_ENV) $(PYTHON) -B -O verification/gates/verify_public_hygiene.py --self-test
