"""Offline checks for the Tier 1 transform/verification boundary."""

import json
import pathlib
import subprocess
import sys
from types import SimpleNamespace

import pytest

from engine.v6 import compressor as c
from engine.v6.sandbox import SandboxResult, SandboxTimeoutError, build_bwrap_args


@pytest.fixture
def problem(tmp_path):
    challenge = tmp_path / "Challenge.lean"
    challenge.write_text("def goal : Prop := True\n")
    solution = tmp_path / "Solution"
    solution.mkdir()
    (solution / "Main.lean").write_text(
        "import Challenge\nimport Need\nimport Unused\nopen Nat\nopen Nat\n"
        "private theorem dead : True := by\n  trivial\n"
        "private lemma live : True := by trivial\n"
        "theorem target : goal := by\n  have _dead : True := trivial\n  apply id\n  exact live\n"
    )
    return challenge, solution, tmp_path / "out"


def test_all_changes_one_authority_call(problem, monkeypatch):
    challenge, solution, out = problem
    original = (solution / "Main.lean").read_bytes()
    trials, verifies = [], []

    def check(self, directory, file, text):
        trials.append((self.root, file.name, text))
        return "import Need\n" in text

    def run(cmd, **kwargs):
        verifies.append((cmd, kwargs))
        assert cmd[1] == "verify"
        assert cmd[cmd.index("--lean-root") + 1] == "/opt/project"
        assert cmd[cmd.index("--challenge-decl") + 1] == "goal"
        assert kwargs["timeout"] == 127
        assert "AR_V6_VERIFY_ARGS" not in kwargs["env"]
        receipt = pathlib.Path(cmd[cmd.index("--receipt") + 1])
        receipt.write_text(json.dumps({"status": "verified", "target_decl": "target", "challenge_decl": "goal",
                                      "comparator_pass": True, "leanchecker_pass": True, "sandbox_enforced": True,
                                      "sorry_count": 0}))
        return subprocess.CompletedProcess(cmd, 0)

    monkeypatch.setenv("AR_V6_VERIFY_ARGS", '["--prover-family", "google"]')
    monkeypatch.setattr(c._LeanTrials, "check", check)
    monkeypatch.setattr(subprocess, "run", run)
    monkeypatch.setattr(sys, "argv", ["compressor", "--challenge", str(challenge), "--solution", str(solution),
                                     "--target", "target", "--out", str(out), "--verifier-bin", sys.executable,
                                     "--lean-root", "/opt/project", "--challenge-decl", "goal", "--verify-timeout", "127s"])
    # The verifier path is intentionally resolved: symlinks are not executable authority.
    sys.argv[sys.argv.index("--verifier-bin") + 1] = str(pathlib.Path(sys.executable).resolve())
    assert c.main() == 0
    assert len(verifies) == 1 and len(trials) >= 4
    assert all(root == pathlib.Path("/opt/project") and name == "Main.lean" for root, name, _ in trials)
    text = (out / "Main.lean").read_text()
    assert "dead" not in text and "lemma live" in text and "exact id live" in text
    assert "import Need" in text and "Unused" not in text and text.count("open Nat") == 1
    assert (solution / "Main.lean").read_bytes() == original


def test_fast_lean_trials_precompile_local_imports(problem, monkeypatch, tmp_path):
    challenge, solution, _ = problem
    (solution / "Fact.lean").write_text("import Challenge\nlemma fact : goal := trivial\n")
    file = solution / "Main.lean"
    src = "import Challenge\nimport Solution.Fact\ntheorem target : goal := fact\n"
    ctx = SimpleNamespace(lean_bin="/usr/bin/lean", lean_path="/olean", sysroot="/usr", ro_binds=())
    monkeypatch.setattr(c, "resolve_sandboxed_lean_context", lambda root: ctx)
    calls = []

    def invoke(spec, binary, args, timeout):
        argv = build_bwrap_args(spec, binary, args)
        assert {"--unshare-net", "--unshare-pid", "--die-with-parent"} <= set(argv)
        assert binary == ctx.lean_bin and 0 < timeout <= 45
        assert str(solution) not in argv and str(challenge) not in argv
        assert spec.work_dir in spec.ro_binds and spec.work_dir not in spec.rw_binds
        calls.append(pathlib.Path(args[-1]).name)
        if "-o" in args:
            pathlib.Path(args[args.index("-o") + 1]).write_bytes(b"test olean")
        return SandboxResult(int("bad" in pathlib.Path(args[-1]).read_text()), "", "", 1.0)

    monkeypatch.setattr(c, "run_sandboxed_tool", invoke)
    trials = c._LeanTrials(tmp_path / "lean", challenge, tmp_path, c.time.monotonic() + 120)
    assert trials.check(solution, file, src)
    assert not trials.check(solution, file, src.replace("fact", "bad"))
    assert not trials.check(solution, file, src.replace("fact", "by sorry"))
    assert calls == ["Challenge.lean", "Fact.lean", "Main.lean", "Main.lean"]
    # A sibling's own source can stay fixed while a transitive prerequisite changes.
    challenge.write_text("def goal : Prop := True -- revision\n")
    assert trials.check(solution, file, src)
    assert calls[-3:] == ["Challenge.lean", "Fact.lean", "Main.lean"]
    (solution / "Fact.lean").write_text("import Solution.Main\n")
    assert not trials.check(solution, file, src)
    assert len(calls) == 7


def test_single_trial_timeout_does_not_disable_siblings(problem, monkeypatch, tmp_path):
    challenge, solution, _ = problem
    trials = c._LeanTrials(tmp_path / "lean", challenge, tmp_path, c.time.monotonic() + 120)
    trials.context = SimpleNamespace(lean_bin="/usr/bin/lean", lean_path="/olean", sysroot="/usr", ro_binds=())
    calls = []

    def invoke(spec, binary, args, timeout):
        calls.append(pathlib.Path(args[-1]).name)
        if len(calls) == 1:
            raise SandboxTimeoutError("single-file timeout")
        return SandboxResult(0, "", "", 1.0)

    monkeypatch.setattr(c, "run_sandboxed_tool", invoke)
    for name in ("Heavy", "Light"):
        file = solution / f"{name}.lean"
        file.write_text(f"theorem {name} : True := trivial\n")
        assert trials.check(solution, file, file.read_text()) == (name == "Light")
        assert not trials.disabled
    assert calls == ["Heavy.lean", "Light.lean"]


def test_stage2b_collapses_adjacent_aliases():
    src = "  have h1 := x\n  have h2 := h1\n  exact h2\n"
    assert c.stage2b_tactic_chain_simplify(src, lambda _: True) == "  exact x\n"


def test_failed_trials_cannot_delete_needed_code():
    src = "import X\nprivate lemma a : True := trivial\ntheorem b : True := by\n  have h := True.intro\n  exact h\n"
    for stage in (c.stage2b_tactic_chain_simplify, c.stage4_prune_dead_private_decls, c.stage5_prune_unused_imports):
        calls = []
        assert stage(src, lambda code: calls.append(code) or False) == src
        assert len(calls) == 1
    assert "exact True.intro" in c.stage2b_tactic_chain_simplify(src, lambda _: True)
    assert "private" not in c.stage4_prune_dead_private_decls(src, lambda _: True)
    assert c.stage5_prune_unused_imports(src, lambda _: True).startswith("private")
    assert c.stage4_prune_dead_private_decls(src + "#check a\n", lambda _: True) == src + "#check a\n"


def test_failed_combined_verify_bisects_prefixes_only():
    stages = [(str(i), pathlib.Path(str(i))) for i in range(1, 6)]
    calls = []

    def verify(path):
        calls.append(int(path.name))
        return calls[-1] <= 3, {"prefix": calls[-1]}

    assert c._verified_prefix(stages, pathlib.Path("0"), verify) == (3, {"prefix": 3})
    assert calls == [5, 2, 3, 4]
    assert c._verified_prefix(stages[:1], pathlib.Path("0"), lambda _: (False, {})) == (-1, {})


def test_default_timeout_fails_closed(problem, monkeypatch):
    challenge, solution, out = problem
    calls = []

    def run(cmd, **kwargs):
        calls.append(kwargs["timeout"])
        raise subprocess.TimeoutExpired(cmd, kwargs["timeout"])

    monkeypatch.setattr(c._LeanTrials, "check", lambda *_: True)
    monkeypatch.setattr(subprocess, "run", run)
    result = c.compress_solution(challenge, solution, "target", out, verifier_bin=pathlib.Path(sys.executable).resolve())
    assert not result["verified"] and not out.exists() and calls == [480]
    for bad in (0, -1, 481, "nan", "inf"):
        with pytest.raises(ValueError):
            c._timeout_seconds(bad)


def test_rejected_or_unbound_receipts_are_not_published(problem, monkeypatch):
    challenge, solution, out = problem
    monkeypatch.setattr(c._LeanTrials, "check", lambda *_: False)
    receipt = {"status": "verified", "target_decl": "target", "challenge_decl": "goal", "sorry_count": 0,
               "comparator_pass": True, "leanchecker_pass": True, "sandbox_enforced": True}

    def run(cmd, **kwargs):
        path = pathlib.Path(cmd[cmd.index("--receipt") + 1])
        path.write_text(json.dumps({**receipt, **bad}))
        return subprocess.CompletedProcess(cmd, 0)

    monkeypatch.setattr(subprocess, "run", run)
    for bad in ({"challenge_decl": "other"}, {"outcome": "archive_replay"}, {"sandbox_enforced": False},
                {"sorry_count": False}, {"leanchecker_pass": False}, {"comparator_pass": False}):
        result = c.compress_solution(challenge, solution, "target", out, challenge_decl="goal",
                                     verifier_bin=pathlib.Path(sys.executable).resolve())
        assert not result["verified"] and not out.exists()


def test_static_screen_before_elaboration_and_no_aliases(problem, tmp_path, monkeypatch):
    challenge, solution, out = problem
    monkeypatch.setattr(c, "resolve_sandboxed_lean_context", lambda _: pytest.fail("unsafe invocation"))
    trials = c._LeanTrials(tmp_path, challenge, tmp_path, c.time.monotonic() + 60)
    assert not trials.check(solution, solution / "Main.lean", "axiom bad : False\n")
    (solution / "External.lean").hardlink_to(challenge)
    with pytest.raises(ValueError):
        c.compress_solution(challenge, solution, "target", out)
    assert not out.exists()
