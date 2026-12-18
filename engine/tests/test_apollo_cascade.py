"""Offline probes for the APOLLO source and sandbox contracts."""

import re
from pathlib import Path
from unittest.mock import patch

import pytest

from engine.v6 import apollo_cascade as apollo
from engine.v6.sandbox import SandboxError, SandboxResult, StaticForbiddenError, build_bwrap_args


@pytest.mark.parametrize(
    "header",
    [
        "/-! first /- nested -/ doc -/\nimport Challenge\n",
        "-- license\nimport Challenge\n/-! first doc -/\n",
        "/-! first\nimport Example.Fake\n-/\nimport Challenge\n/-! second -/\n",
        "module\npublic import Challenge\n/-! first doc -/\n",
    ],
)
def test_imports_before_module_docs_and_macro(header):
    text = apollo._insert_probe_preamble(header + "theorem ok : True := by sorry\n")
    doc = text.index("/-!")
    for module in ("Lean", "Challenge", "Mathlib.Tactic.Positivity", "Aesop"):
        assert text.index("import " + module) < doc
    assert text.index("import Challenge") < text.index("elab ") < text.index("theorem ok")
    assert "Example.Fake" not in text[:doc]
    if header.startswith("module"):
        assert text.startswith("module\npublic import Challenge")


def test_probe_and_cascade_are_identical():
    expected = (
        "rfl",
        "simp",
        "omega",
        "ring",
        "norm_num",
        "positivity",
        "linarith",
        "nlinarith",
        "grind",
        "decide",
        "aesop",
    )
    assert expected == apollo.CHEAP_TACTIC_CASCADE
    assert tuple(re.findall(r'\("(\w+)",', apollo.PROBE_MACRO_PREAMBLE)) == expected
    assert tuple(re.findall(r"\(tactic\| (\w+)\)", apollo.PROBE_MACRO_PREAMBLE)) == (
        *expected,
        "sorry",
    )


def test_positivity_persisted_without_probe_imports(tmp_path):
    source = tmp_path / "In.lean"
    target = tmp_path / "Out.lean"
    source.write_text(
        "/-! module -/\nimport Mathlib.Data.Real.Basic\nexample : 0 < (2 : ℝ) := by sorry\n"
    )
    clean = {"ok": True, "elapsed_ms": 1, "sandbox_enforced": True}
    with (
        patch.object(apollo, "_run_batched_probe", return_value=({0: "positivity"}, 1, 6, 1)),
        patch.object(apollo, "check_lean_file", return_value=clean),
    ):
        result = apollo.repair_file(source, target)
    assert result["compiled_ok"] and not result["partial_progress"]
    text = target.read_text()
    assert "by positivity" in text and "apollo_probe_" not in text
    assert text.index("import Mathlib.Tactic.Positivity") < text.index("/-!")
    assert apollo._repaired(text, {0: "positivity"}).count("import Mathlib.Tactic.Positivity") == 1
    assert "import Mathlib.Tactic.Positivity" not in apollo._repaired(
        source.read_text(), {0: "grind"}
    )


def test_bare_proof_term_and_tactic_hole():
    source = "example : True := /- hole -/ sorry\nexample : True := by sorry\n"
    assert apollo._replace_holes(source, {0: "rfl", 1: "grind"}) == (
        "example : True := /- hole -/ by rfl\nexample : True := by grind\n"
    )


def test_sequential_positivity_trial_can_see_its_import():
    def check(path, **_):
        text = path.read_text()
        ok = "by positivity" in text and "import Mathlib.Tactic.Positivity" in text
        return {"ok": ok, "elapsed_ms": 1, "diagnostics": []}

    with patch.object(apollo, "check_lean_file", side_effect=check):
        winners, hits, attempts, _ = apollo._run_sequential_fallback(
            "example : True := by sorry", [0]
        )
    assert (winners, hits, attempts) == ({0: "positivity"}, 1, 6)


@pytest.fixture
def branch(tmp_path, monkeypatch):
    lean = tmp_path / "verification/lean"
    (lean / ".lake").mkdir(parents=True)
    (lean / "lean-toolchain").write_text("test/lean:v1")
    (lean / "lakefile.toml").write_text('name = "test"')
    tc = tmp_path / "toolchains/test--lean---v1"
    tc.mkdir(parents=True)
    monkeypatch.setattr(apollo, "resolve_lean_toolchain", lambda _: (str(tc / "bin/lean"), str(tc)))
    challenge = tmp_path / "Challenge.lean"
    challenge.write_text("def target : Prop := True\n")
    solution = tmp_path / "Solution"
    (solution / "Vault").mkdir(parents=True)
    (solution / "Vault/Fact.lean").write_text("import Challenge\ntheorem fact : True := trivial\n")
    (solution / "Base.lean").write_text("import Solution.Vault.Fact\n")
    main = solution / "Main.lean"
    main.write_text(
        "import Solution.Base\n/-! demo -/\n"
        "example : True := by sorry\nexample : False := by sorry\n"
    )
    return {
        "input_path": main,
        "output_path": tmp_path / "Out.lean",
        "challenge_path": challenge,
        "solution_root": solution,
        "lean_root": lean,
    }


@pytest.mark.parametrize("module", ["Solution", "Solution.Solution"])
def test_solution_module_layout(branch, module):
    solution = branch["solution_root"]
    (solution / "Solution.lean").write_text("import Challenge\ntheorem helper : True := trivial\n")
    branch["input_path"].write_text(f"import {module}\nexample : True := helper\n")
    expected = Path(module.replace(".", "/"))

    def run(spec, binary, args, *, timeout):
        src = Path(args[-1])
        output = Path(args[args.index("-o") + 1])
        modules = Path(spec.lean_path.split(":")[1])
        if src.name == "Solution.lean":
            assert src == Path(spec.work_dir) / expected.with_suffix(".lean")
            assert output == modules / expected.with_suffix(".olean")
        if src.name == "Main.lean":
            assert (modules / expected.with_suffix(".olean")).is_file()
        output.write_bytes(b"compiled")
        return SandboxResult(0, "", "", 1)

    with patch.object(apollo, "run_sandboxed_tool", side_effect=run):
        assert apollo.repair_branch_file(**branch)["compiled_ok"]


@pytest.mark.parametrize("complete", [True, False])
def test_branch_build_and_progress(branch, complete):
    calls = []
    timeouts = []

    def run(spec, binary, args, *, timeout):
        argv = build_bwrap_args(spec, binary, args)
        assert {"--unshare-net", "--unshare-pid", "--die-with-parent", "--clearenv"}.issubset(argv)
        src = Path(args[-1])
        assert str(branch["solution_root"]) not in argv
        assert str(src) != str(branch["input_path"])
        timeouts.append(timeout)
        calls.append(src.name)
        if src.name != "Challenge.lean":
            challenge = Path(spec.lean_path.split(":")[0])
            assert (challenge / "Challenge.olean").is_file()
            assert str(challenge) in spec.ro_binds and str(challenge) not in spec.rw_binds
        if "-o" in args:
            Path(args[args.index("-o") + 1]).write_bytes(b"compiled")
            if src.name == "Main.lean":
                assert "import Mathlib.Tactic.Positivity" in src.read_text()
            return SandboxResult(0, "", "", 1)
        assert "apollo_probe_ 0" in src.read_text()
        second = "APOLLO_HIT:1:grind:9" if complete else "APOLLO_MISS:1:11"
        return SandboxResult(0, "APOLLO_HIT:0:positivity:6\n" + second, "", 1)

    with patch.object(apollo, "run_sandboxed_tool", side_effect=run):
        result = apollo.repair_branch_file(**branch)
    assert calls == ["Challenge.lean", "Fact.lean", "Base.lean", "Main.lean", "Main.lean"]
    assert 0 < min(timeouts) <= max(timeouts) <= 90 and sorted(timeouts, reverse=True) == timeouts
    assert result["compiled_ok"] is complete and result["partial_progress"] is not complete
    assert result["sorry_before"] == 2 and result["sorry_after"] == int(not complete)
    assert result["sandbox_enforced"]
    assert "by positivity" in branch["output_path"].read_text()
    assert "by sorry" in branch["input_path"].read_text()


@pytest.mark.parametrize(
    "issue", ["forbidden", "symlink", "hardlink", "cycle", "bad_timeout", "overlap"]
)
def test_branch_preflight_before_lean(branch, issue):
    extra = branch["solution_root"] / "Extra.lean"
    if issue == "forbidden":
        extra.write_text("#eval 1")
    elif issue == "symlink":
        extra.symlink_to(branch["input_path"])
    elif issue == "hardlink":
        extra.hardlink_to(branch["input_path"])
    elif issue == "cycle":
        extra.write_text("import Solution.Extra")
    elif issue == "bad_timeout":
        branch["timeout"] = 91
    else:
        branch["output_path"] = branch["challenge_path"]
    with (
        patch.object(apollo, "run_sandboxed_tool", side_effect=AssertionError),
        pytest.raises((StaticForbiddenError, ValueError, OSError)),
    ):
        apollo.repair_branch_file(**branch)


def test_branch_requires_real_olean_and_clean_exit(branch):
    with patch.object(apollo, "run_sandboxed_tool", return_value=SandboxResult(1, "error", "", 1)):
        result = apollo.repair_branch_file(**branch)
    assert not result["compiled_ok"] and not result["partial_progress"]
    assert not branch["output_path"].exists()
    with (
        patch.object(apollo, "run_sandboxed_tool", return_value=SandboxResult(0, "", "", 1)),
        pytest.raises((SandboxError, OSError)),
    ):
        apollo.repair_branch_file(**branch)
