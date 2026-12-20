"""Host only: installed solvers, actual network-isolated bwrap and prlimit."""

import json
import runpy
import subprocess
import sysconfig
import time
from pathlib import Path

from engine.tests.test_sublemma_falsifier import spec
from engine.v6 import lean_to_falsify as lean
from engine.v6 import sublemma_falsifier as exact

ROOT = Path(__file__).resolve().parents[2]
NUM = ROOT / "scripts/ar-falsify-num.py"
num = runpy.run_path(str(NUM))
D4 = (
    "∀ u : Fin 2 → ℝ, (∀ i, -1 ≤ u i ∧ u i ≤ 1) → ∃ y : ℝ, "
    "0 ≤ y ∧ y ≤ 1 ∧ y + u 0 ≤ 1 / 2 ∧ y - u 0 ≥ 1 / 2"
)
D5 = "∀ u : ℝ, ∃ y : ℝ, y = u"
F5 = "∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → (∑ i, (x i) ^ 2) ≥ 1 / 2"


def sandbox(statement, digest=None):
    ir = lean.translate_lean_statement(statement)
    args = [
        "/usr/bin/bwrap",
        "--unshare-net",
        "--unshare-pid",
        "--die-with-parent",
        "--new-session",
        "--ro-bind",
        "/usr",
        "/usr",
        "--symlink",
        "usr/lib",
        "/lib",
        "--symlink",
        "usr/lib64",
        "/lib64",
        "--dev",
        "/dev",
        "--proc",
        "/proc",
        "--tmpfs",
        "/tmp",
        "--clearenv",
        "--setenv",
        "HOME",
        "/tmp",
        "--setenv",
        "LANG",
        "C.UTF-8",
        "--setenv",
        "OPENBLAS_NUM_THREADS",
        "1",
        "--setenv",
        "OMP_NUM_THREADS",
        "1",
        "--ro-bind",
        sysconfig.get_path("purelib"),
        "/site",
        "--setenv",
        "PYTHONPATH",
        "/site",
    ]
    for path in (
        NUM,
        ROOT / "engine/v6/lean_to_falsify.py",
        ROOT / "engine/v6/sublemma_falsifier.py",
    ):
        args += ["--ro-bind", str(path), "/opt/" + path.name]
    args += [
        "--chdir",
        "/opt",
        "--",
        "/usr/bin/prlimit",
        "--as=2147483648:2147483648",
        "--cpu=6:6",
        "--",
        "/usr/bin/python3",
        "-B",
        "-s",
        NUM.name,
        digest or lean.canonical_hash(ir),
    ]
    result = subprocess.run(
        args,
        input=json.dumps(spec(statement, "numeric")),
        text=True,
        capture_output=True,
        timeout=5,
        check=True,
    )
    return json.loads(result.stdout)


def test_sandbox_recourse_and_replay():
    assert sandbox(D4, "0" * 64)["verdict"] == "inconclusive_translation_mismatch"
    out = sandbox(D4)
    assert out["diagnostic"]["defect_class"] == "general_numeric_violation"
    assert out["evaluated_feasible_points"] >= 32 and not out["witness_replayed"]
    out = sandbox(D5)
    assert "diagnostic" not in out and out["verdict"] == "inconclusive_unknown"
    out = sandbox("∀ (a b : Bool), a = true → b = false → ∃ y : ℝ, y = 0")
    assert out["evaluated_feasible_points"] >= 32
    assert "diagnostic" not in out and out["verdict"] == "inconclusive_unknown"
    out = sandbox(F5)
    assert out["witness_replayed"] and exact.replay_witness(
        lean.translate_lean_statement(F5), out["witness"]
    )


def test_recourse_balanced_and_feasible_control():
    for s in (D4, D5):
        samples, defect = num["search"](lean.translate_lean_statement(s), time.monotonic() + 5)
        assert len(samples) >= 32 and all(x.residual < 1e-9 for x in samples)
        if s == D4:
            assert sum(x.margin > 1e-3 for x in samples) * 2 == len(samples)
            assert defect == "general_numeric_violation"
        else:
            assert not any(x.margin > 1e-3 for x in samples) and defect is None


def test_psd_symmetry_and_phase1():
    for scale in (1, 10000):
        p = {"A": [[scale, scale / 2], [0, scale]]}
        ir = lean.translate_lean_statement(
            "∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.PosSemidef → A.PosSemidef"
        )
        assert num["normalized_hypothesis_residual"](ir, p) == 0.5
        assert abs(num["normalized_margin"](ir, p) - 1 / 3) < 1e-12
    assert num["psd_residual"]([[0]], positive=True) == 1e-9
    assert num["psd_residual"]([[-2]]) == 2
    ir = lean.translate_lean_statement("∀ x : ℝ, x = 317 → x ≤ 0")
    point = num["convex_phase1"](ir)
    assert point and num["normalized_hypothesis_residual"](ir, point) < 1e-9
    out = sandbox("∀ x : ℝ, 1 ≤ x → x ≤ 0 → x = 2")
    assert out["diagnostic"]["defect_class"] == "infeasible_hypotheses"


def test_exact_stage_and_tiny_infeasibility():
    for kind in ("smt2_structured", "sympy"):
        out = exact.falsify(spec("∀ x : ℝ, 0 ≤ x → x ≤ -1 / 1000000 → False", kind))
        assert out["verdict"] == "inconclusive_empty_domain" and out["infeasible_hypotheses"]
    d1 = "∀ x : Fin 3 → ℝ, (∀ i, 1 ≤ x i) → (∑ i, x i) = 1 → x 0 ≤ 0"
    assert exact.falsify(spec(d1))["infeasible_hypotheses"]
    for typ, verdict in (("Fin 2 → ℝ", "falsified"), ("EuclideanSpace ℝ (Fin 2)", "survived")):
        s = f"∀ x : {typ}, ‖x‖ ≤ 1 → (x 0)^2 + (x 1)^2 ≤ 1"
        assert exact.falsify(spec(s))["verdict"] == verdict
    for n in (2, 3, 4):
        s = f"∀ A : Matrix (Fin {n}) (Fin {n}) ℝ, A.PosSemidef → 0 ≤ A 1 1"
        assert exact.falsify(spec(s))["verdict"] == (
            "survived" if n < 4 else "inconclusive_unknown"
        )
    assert exact.falsify(spec(D4))["verdict"] == "inconclusive_unknown"
