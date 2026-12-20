"""No numerical libraries or process/network access needed for this suite."""

import itertools
import random
import runpy
from pathlib import Path

from engine.tests.test_sublemma_falsifier import spec
from engine.v6 import lean_to_falsify as lean

num = runpy.run_path(str(Path(__file__).parents[2] / "scripts/ar-falsify-num.py"))
Sample = num["Sample"]


def test_computed_normalization():
    ir = lean.translate_lean_statement("∀ (x y : ℝ), x ≤ y → x = y")
    for scale in (1.0, 10000.0):
        p = {"x": scale, "y": 0.75 * scale}
        assert num["point_scale"](p) == scale
        assert num["normalized_hypothesis_residual"](ir, p) == 0.25
        assert num["normalized_margin"](ir, p) == 0.25
    p = {"a": [[1, 2], [3, -10000]], "b": [0.01, -0.1], "f": "fn:abs"}
    assert num["point_scale"](p) == 10000
    assert num["point_scale"]({}) == 1
    for typ, expected in (("Fin 2 → ℝ", 4), ("EuclideanSpace ℝ (Fin 2)", 5)):
        ir = lean.translate_lean_statement(f"∀ x : {typ}, ‖x‖ ≤ 1")
        assert num["normalized_margin"](ir, {"x": [-3, 4]}) == (expected - 1) / expected


def test_warning_precedence_and_strict_thresholds():
    classify = num["classify"]
    ok = Sample({}, 1, 0, 0, True)
    bad = Sample({}, 1, 0, 0.25, True)
    boundary = Sample({}, 1, 0, 0.25, False)
    assert classify([Sample({}, 1, 0.002, 0, False)]) == "infeasible_hypotheses"
    assert classify([Sample({}, 1, 0.001, 0, False)]) is None
    assert classify([ok._replace(margin=0.001), bad._replace(residual=1e-9)]) is None
    assert classify([ok] + [boundary] * 19) == "boundary_only_failure"
    assert classify([ok] + [bad] * 19) == "direction_inverted"
    assert classify([ok] + [bad] * 18) == "general_numeric_violation"
    assert classify([bad] * 31, recourse=True) is None
    assert classify([ok, bad] * 16, recourse=True) == "general_numeric_violation"
    assert classify([ok] * 32, recourse=True) is None


def test_independent_discrete_points_and_recourse():
    statement = "∀ (a b : Bool), a = true → b = false → ∃ y : ℝ, y = 0"
    ir = lean.translate_lean_statement(statement)
    out = num["falsify"](spec(statement, "numeric"), lean.canonical_hash(ir))
    assert out["verdict"] == "inconclusive_unknown" and "diagnostic" not in out
    assert out["evaluated_feasible_points"] >= 32
    ir = lean.translate_lean_statement("∀ (a b : Fin 16), a = b")
    points = itertools.islice(num["points"](ir, random.Random(42)), 256)
    assert {(p["a"], p["b"]) for p in points} == set(itertools.product(range(16), repeat=2))


def test_partial_discrete_search_cannot_claim_phase1():
    statement = "∀ (a b c : Fin 16), a = b → a ≠ b → ∃ y : ℝ, y = 0"
    ir = lean.translate_lean_statement(statement)
    points = list(num["points"](ir, random.Random(42)))
    assert points == list(num["points"](ir, random.Random(42)))
    assert any(len(set(p.values())) == 3 for p in points)
    out = num["falsify"](spec(statement, "numeric"), lean.canonical_hash(ir))
    assert out["verdict"] == "inconclusive_unknown" and "diagnostic" not in out
    assert out["evaluated_feasible_points"] == 0


def test_exact_rationalization():
    point = {"x": [1 / 3, 0.5, -3], "A": [[0.0]], "b": True}
    assert num["rationalize"](point) == {"x": '["1/3","1/2","-3"]', "A": '[["0"]]', "b": "true"}
