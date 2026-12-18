"""Offline, dependency-free tests of the translation and authority boundary."""

import hashlib
import itertools
from fractions import Fraction
from unittest.mock import patch

import pytest

from engine.v6 import lean_to_falsify as lean
from engine.v6 import sublemma_falsifier as solver

TYPED = "∀ (x₁ : ℝ) (y : ℤ), 0 ≤ x₁ → y ≠ 0 → ¬ (√x₁ < |x₁|) ∧ max y 0 ≥ min 0 y"


def spec(statement, kind="auto", **kwargs):
    return {
        "schema_version": "ar.sublemma_check.v1",
        "node_id": "node",
        "node_revision": 1,
        "lean_statement": statement,
        "lean_statement_sha256": hashlib.sha256(statement.encode()).hexdigest(),
        "kind": kind,
        "variables": [],
        "assumptions": [],
        "conclusion": "",
        "smt2_conclusion": "",
        **kwargs,
    }


def grid(statement, *axes):
    variables = lean.translate_lean_statement(statement)["variables"]
    return spec(
        statement,
        "finite_grid",
        variables=[{**v, "grid": axis} for v, axis in zip(variables, axes, strict=True)],
    )


def test_closed_typed_ir_go_parity():
    ir = lean.translate_lean_statement(TYPED)
    assert ir["schema_version"] == "ar.sublemma_ir.v1"
    assert ir["variables"] == [{"name": "x₁", "sort": "Real"}, {"name": "y", "sort": "Int"}]
    assert [a["op"] for a in ir["assumptions"]] == ["≤", "≠"]
    assert ir["conclusion"]["op"] == "∧"
    assert (
        lean.canonical_hash(ir)
        == "2d6f5a58c8b84a96c1005b66b928760d026c4eab0a96b8bd7921a0157c5d87c5"
    )
    assert solver.falsify(grid(TYPED, ["2"], ["-1"]))["witness_replayed"]


@pytest.mark.parametrize(
    "statement",
    [
        "∀ f : Function ℝ ℝ, f 1 = 0",
        "∀ x : Sum ℕ ℤ, x = x",
        "∀ x : ℤ, x = y",
        "∀ x : ℕ, x = __import__('os')",
        "1 = 1 ; True",
        "1 = 1 = 1",
        "1 + True = 1",
        "∀ x : ℝ, Real.sqrtx ≤ 0",
        "∀ x : ℕ, -x ≤ x",
        "∀ (x x : ℤ), x = x",
        "∀ x : ℝ, x--1 = 2",
        "¬" * 70 + "True",
        "∀ (x : ℝ) (y : ℤ), x + y = 0",
        "∀ x : ℕ, x ≥ 2 → x",
        "∃ x : ℤ, x = 0",
    ],
)
def test_unsupported_never_calls_solver(statement):
    with patch.object(solver, "_z3", side_effect=AssertionError):
        assert solver.falsify(spec(statement))["verdict"] == "inconclusive_unsupported"


@pytest.mark.parametrize(
    "bad",
    [
        {"conclusion": "x ** 2 < 0"},
        {"conclusion": "x ** 2 >= y"},
        {"conclusion": "__import__('os').system('false')"},
        {"conclusion": "abs(x) >= 0"},
        {"assumptions": ["x > 0"]},
        {"assumptions": []},
        {"smt2_conclusion": "(< (^ x 2) 0)"},
        {"smt2_conclusion": "(not (>= (^ x 2) 0))"},
        {"smt2_conclusion": "(>= (^ x 2) 0) (assert false)"},
        {"variables": [{"name": "x", "sort": "Nat", "grid": []}]},
    ],
)
def test_correct_sha_does_not_authorize_a_different_formula(bad):
    check = spec(
        "∀ x : ℝ, x ≥ 0 → x ^ 2 ≥ 0",
        "smt2_structured",
        assumptions=["(>= x 0)"],
        conclusion="x ** 2 >= 0",
        smt2_conclusion="(>= (^ x 2) 0)",
    )
    with patch.object(solver, "_z3", side_effect=AssertionError):
        out = solver.falsify({**check, **bad})
    assert out["verdict"] == "inconclusive_translation_mismatch"
    assert not out["witness_replayed"]


def test_smt_core_symbols_as_variables():
    ir = lean.translate_lean_statement("∀ (distinct xor : ℤ), distinct < xor")
    assert "(< |distinct| |xor|)" in solver.build_smt2(ir)


def test_structured_smt_derived_and_negated_once():
    check = spec(
        "∀ x : ℤ, x ≤ 2 → x + 1 < 2",
        "smt2_structured",
        assumptions=["(<= x 2)"],
        smt2_conclusion="(< (+ x 1) 2)",
    )
    ir = lean.translate_lean_statement(check["lean_statement"])
    assert lean.equivalent_spec(ir, check)
    assert (
        solver.build_smt2(ir)
        == "(declare-const x Int)\n(assert (<= x 2))\n(assert (not (< (+ x 1) 2)))"
    )
    assert lean.equivalent_spec(ir, {**check, "smt2_conclusion": ""})


@pytest.mark.parametrize("axis", [[], ["0", "1", "2"]])
def test_zero_feasible_points(axis):
    out = solver.falsify(grid("∀ x : ℝ, x > 2 → x > 0", axis))
    assert out["evaluated_feasible_points"] == 0
    assert out["verdict"] == "inconclusive_empty_domain"


@pytest.mark.parametrize("axis", [["0.1 + 0.2"], ["__import__('os')"], ["1/0"], ["-1"], ["1/2"]])
def test_grid_rejects_untyped_or_executable_values(axis):
    assert solver.falsify(grid("∀ x : ℕ, x = 1", axis))["verdict"] == "inconclusive_error"


def test_fraction_interval_and_lean_division():
    for statement, axis in [
        ("∀ x : ℝ, x / 0 = 0 ∧ √(x ^ 2) = |x|", ["-1/3", "0", "0.1"]),
        ("∀ x : ℕ, x - 1 ≤ x ∧ x / 2 ≤ x", ["0", "1", "2"]),
        ("∀ x : ℤ, x = -3 → x / (-2) = 2", ["-3"]),
        ("∀ x : ℝ, x = 2 → √x > 1 ∧ √x < 2", ["2"]),
        ("∀ x : ℝ, -x^2 ≤ 0 ∨ x < 0", ["2"]),
    ]:
        assert solver.falsify(grid(statement, axis))["verdict"] == "survived"
    check = grid("∀ x : ℝ, x ≥ 0 → x + 1 / 3 = 1", ["-1", "2/3", "1/3"])
    result = solver.falsify(check)
    assert result["verdict"] == "falsified" and result["witness_replayed"]
    assert result["evaluated_feasible_points"] == 2
    assert result["witness"] == {"x": "1/3"}
    assert not solver.replay_witness(lean.translate_lean_statement("√2 * √2 = 2"), {})


@pytest.mark.parametrize(
    "witness",
    [{}, {"x": "-1"}, {"x": "1/2"}, {"x": "1", "y": "1"}, {"x": "0"}, {"x": "nan"}, {"x": "1/0"}],
)
def test_sat_not_enough(witness):
    check = spec("∀ x : ℤ, x ≥ 0 → x = 0")
    with patch.object(solver, "_z3", return_value=("sat", witness, 0)):
        result = solver.falsify(check)
    assert result["verdict"] == "inconclusive_unreplayed"
    assert not result["witness_replayed"] and not result["witness"]


def test_independent_replay_exhaustive_small_domain():
    ir = lean.translate_lean_statement("∀ (x y : ℤ), y ≠ 0 → x / y > 0 → |x| < max y 2")
    for x, y in itertools.product(range(-4, 5), repeat=2):
        expect = y != 0 and (x // abs(y)) * (1 if y > 0 else -1) > 0 and abs(x) >= max(y, 2)
        assert solver.replay_witness(ir, {"x": str(x), "y": str(y)}) == expect
    assert solver._root_bound(Fraction(1, 9), True) == Fraction(1, 3)


def test_bad_hash_and_time_limit():
    check = spec("False")
    with pytest.raises(ValueError):
        solver.falsify({**check, "lean_statement": "True"})
    for seconds in (0, -1, 16, float("nan")):
        with pytest.raises(ValueError):
            solver.falsify(check, timeout=seconds)
    with patch.object(solver, "_z3", side_effect=TimeoutError):
        assert solver.falsify(check)["verdict"] == "inconclusive_timeout"
