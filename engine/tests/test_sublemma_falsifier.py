"""Offline, dependency-free tests of the translation and authority boundary."""

import hashlib
import importlib.util
import itertools
import json
from fractions import Fraction
from pathlib import Path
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


def test_z3_power_zero_preserves_exact_sort():
    half = "(x ^ 0) / (x ^ 0 + x ^ 0)"
    for statement, expected in (
        (f"∀ x : ℝ, {half} = 0", "falsified"),
        (f"∀ x : ℝ, {half} = 1 / 2 → False", "falsified"),
        (f"∀ x : ℝ, {half} = 0 → False", "inconclusive_empty_domain"),
        (f"∀ x : ℕ, {half} = 0", "survived"),
        (f"∀ x : ℤ, {half} = 0", "survived"),
    ):
        exact = solver.falsify(grid(statement, ["0", "2"]))
        assert exact["verdict"] == expected
        # The stdlib-only CI lane runs the exact oracle; the host lane also
        # compares real Z3, whose presence is mandatory in test_v4_host_tools.
        if importlib.util.find_spec("z3") is not None:
            out = solver.falsify(spec(statement, "smt2_structured"))
            assert out["verdict"] == exact["verdict"]
            if expected == "falsified":
                assert solver.replay_witness(lean.translate_lean_statement(statement), out["witness"])


def test_z3_nonliteral_power_is_unknown():
    for exponent in ("n", "n + 1"):
        statement = f"∀ (x : ℝ) (n : ℕ), x ^ ({exponent}) = 1"
        assert solver.falsify(grid(statement, ["2"], ["1"]))["verdict"] == "falsified"
        if importlib.util.find_spec("z3") is not None:
            out = solver.falsify(spec(statement))
            assert out["verdict"] == "inconclusive_unknown" and not out["witness_replayed"]


def test_long_sum_ir_go_parity():
    statement = "∀ (x y : ℤ), " + "x * y + " * 96 + "x ≥ 0"
    ir = lean.translate_lean_statement(statement)
    assert (
        lean.canonical_hash(ir)
        == "6b813de0e753ad007f61f3413feac5b4df9a151bfcc7208ca348d8848ccbe291"
    )


def test_ir_node_budget():
    leaf = {"op": "True", "sort": "Prop"}
    ir = {"assumptions": [leaf] * 2047, "conclusion": leaf}
    assert len(list(lean._terms(ir))) == 2048
    ir["assumptions"].append(leaf)
    with pytest.raises(lean.Unsupported):
        list(lean._terms(ir))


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
        "∃ x : Type, x = x",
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


def _wire_goldens():
    # Both test suites consume one frozen table, never the other parser's output.
    source = Path(__file__).resolve().parents[2] / "internal/proof/falsifier_test.go"
    block = (
        source.read_text(encoding="utf-8").split("const wireGoldens = `\n", 1)[1].split("\n`", 1)[0]
    )
    rows = [line.split("\t") for line in block.splitlines()]
    assert len(rows) == 17
    return [pytest.param(*row, id=row[0]) for row in rows]


@pytest.mark.parametrize("name,statement,sha,wire", _wire_goldens())
def test_wire_goldens(name, statement, sha, wire):
    ir = lean.translate_lean_statement(statement)
    assert json.dumps(ir, sort_keys=True, ensure_ascii=False, separators=(",", ":")) == wire
    assert lean.canonical_hash(ir) == sha
    assert ir.IsDiscrete() == (name in ("F1", "F2", "Bool", "Fin"))
    assert ir.IsHardPrunable() == (name not in ("Exists", "FinExists", "Convex", "VecFun", "D4"))
    if name in ("F1", "F2", "False"):
        assert ir["schema_version"] == lean.IR_SCHEMA
        assert ir.EffectiveDomainTags() == (None if name == "False" else ["discrete"])
        assert "hard_prunable" not in ir and "domain_tags" not in ir
    else:
        assert ir["schema_version"] == lean.IR_SCHEMA_V2
        assert ir.EffectiveDomainTags() == ir.get("domain_tags")
    if name in ("F5", "D1", "D4"):
        assert len(ir["variables"]) == 1
        assert ir["assumptions"][0]["op"] == "fin_forall"
        assert ir["assumptions"][0]["value"] == ("i:Fin:2" if name == "D4" else "i:Fin:3")
        assert ir["quantifier_class"] == ("forall_exists" if name == "D4" else "bounded_forall")
    if name == "Nested":
        assert ir["dimensions"] == ["n", "m"]
        outer = ir["conclusion"]["args"][0]
        assert outer["value"] == "i:Fin:m" and outer["args"][0]["value"] == "j:Fin:n"


@pytest.mark.parametrize("kind", ["auto", "smt2_structured", "sympy", "finite_grid"])
def test_ir_v2_activated(kind):
    statement = "∀ i : Fin 2, i = 0 ∨ i = 1"
    ir = lean.translate_lean_statement(statement)
    assert ir["schema_version"] == lean.IR_SCHEMA_V2 and ir.IsDiscrete() and ir.IsHardPrunable()
    if kind == "finite_grid":
        result = solver.falsify(
            spec(statement, kind, variables=[{"name": "i", "sort": "Fin", "grid": ["0", "1"]}])
        )
    else:
        with patch.object(
            solver, "_sympy" if kind == "sympy" else "_z3", return_value=("survived", {}, 0)
        ):
            result = solver.falsify(spec(statement, kind))
    assert result["verdict"] == "survived"
    assert result["solver_backend"] and not result["witness_replayed"] and not result["witness"]
    assert result["ir_sha256"] == lean.canonical_hash(ir)


@pytest.mark.parametrize(
    "statement,tags,hard",
    [
        ("∀ n : ℕ, √2 = 0", "", True),
        ("∀ x : Fin 9 → ℝ, norm x ≥ 0", "vector", False),
        ("∀ x : EuclideanSpace ℝ (Fin 8), norm x ≥ 0", "soc vector", True),
        ("∀ x : Fin 3 → ℝ, √(∑ i, (x i)^2) ≤ 1", "polyhedral soc vector", True),
        ("∀ A : Matrix (Fin 5) (Fin 5) ℝ, A.PosDef → A.IsSymm", "matrix psd", False),
        (
            "∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ), A *ᵥ x ≤ y",
            "matrix polyhedral vector",
            True,
        ),
        ("∀ (x : Fin 4 → ℝ) (y : EuclideanSpace ℝ (Fin 4)), x 0 = y 0", "vector", True),
        ("∀ x : Fin 4 → ℝ, (∀ i, (x i)^2 ≥ 0) → True", "vector", True),
        ("∀ n : ℕ, ∃ (i : Fin n), i = 0", "discrete recourse", False),
        ("∀ (x : ℝ) (h : x ≥ 0), x = 1", "", True),
        ("∀ f : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) f → f 0 ≤ 1", "convex", False),
        ("∀ f : ℝ → ℝ, IsLinearMap ℝ f → f 0 = 0", "convex", False),
        ("∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Ici 0) f → f 1 > 0", "convex", False),
        (
            "∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (h : Matrix.PosSemidef A), A.IsSymm",
            "matrix psd",
            True,
        ),
        (
            "∀ (A : Matrix (Fin 2) (Fin 3) ℝ) (x : Fin 3 → ℝ), A *ᵥ x ≤ 0",
            "matrix polyhedral vector",
            True,
        ),
        (
            "∀ (A B : Matrix (Fin 2) (Fin 2) ℝ), Matrix.trace ((A + B)ᵀ * (2 • A - B)) = 0",
            "matrix",
            True,
        ),
        ("∀ (x y : Fin 2 → ℝ), dotProduct (2 • x - y) (x + y) = 0", "vector", True),
    ],
)
def test_ir_v2_classification(statement, tags, hard):
    ir = lean.translate_lean_statement(statement)
    assert ir.IsHardPrunable() == hard
    assert (ir.EffectiveDomainTags() or []) == tags.split()


@pytest.mark.parametrize(
    "short,explicit",
    [
        ("(∀ i, 0 ≤ x i) → True", "(∀ (i : Fin 2), 0 ≤ x i) → True"),
        ("∃ i, x i = 1", "∃ i : Fin 2, x i = 1"),
        ("(∑ i, x i) ≤ 1", "(∑ i : Fin 2, x i) ≤ 1"),
        ("(∑ i, 1) = 2", "(∑ i : Fin 2, 1) = 2"),
        ("norm x ≥ 0", "‖x‖ ≥ 0"),
    ],
)
def test_ir_v2_inference(short, explicit):
    prefix = "∀ x : Fin 2 → ℝ, "
    assert lean.translate_lean_statement(prefix + short) == lean.translate_lean_statement(
        prefix + explicit
    )


@pytest.mark.parametrize(
    "statement",
    [
        "∀ x : Fin 2 → ℝ, (∑ x, x) = 1",
        "∀ x : Fin 2 → ℝ, ∃ i, ∃ i, x i = 0",
        "∀ x : Fin 2 → ℝ, (∑ i, x i) = x i",
        "∀ (x : Fin 2 → ℝ) (y : Fin 3 → ℝ), ∃ i, x i = y i",
        "∀ (x : Fin 2 → ℝ) (y : Fin 3 → ℝ), (∑ i, 1) = 2",
        "∃ i, True",
        "(∑ i, 1) = 0",
        "∀ (x : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 2)), x = y",
        "∀ (x : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 2)), ‖x + y‖ ≤ 1",
        "∀ (x : Fin 2 → ℝ) (i : Fin 3), x i = 0",
        "∀ x : Fin 2 → ℝ, x 2 = 0",
        "∀ (x : Fin 2 → ℝ) (j : Fin 3), ∃ i, i = j ∧ x i = 0",
        "∀ A : Matrix (Fin 2) (Fin 3) ℝ, A.PosSemidef",
        "∀ A : Matrix (Fin 9) (Fin 1) ℝ, True",
        "∀ f : ℝ → ℝ, f 1 = 2",
        "∀ f : (Fin 2 → ℝ) → ℝ, True",
        "∀ f g : ℝ → ℝ, ConvexOn ℝ Set.univ f → g 1 = 0",
        "∀ i : Fin n, i = 0",
        "∀ i : Fin 0, True",
        "∀ x : Fin 17 → ℝ, True",
        "∀ b : Bool, b = 0",
        "∀ (x : ℝ) (h : x ≥ 0) (h : x ≤ 1), True",
        "True /- x -/",
        "True -- comment",
    ],
)
def test_ir_v2_rejections(statement):
    with pytest.raises(lean.Unsupported):
        lean.translate_lean_statement(statement)


def test_ir_limits():
    outer = "∀ " + " ".join(f"x{i}" for i in range(24))
    scoped = "".join(f"∃ i{i} : Fin 2, " for i in range(16))
    for statement in (
        outer + " : Bool, True",
        scoped + "True",
        "True → " * 511 + "True",
        " " * 16380 + "True",
    ):
        lean.translate_lean_statement(statement)
    for statement in (
        outer + " extra : Bool, True",
        scoped + "∃ j : Fin 2, True",
        "True → " * 512 + "True",
        " " * 16381 + "True",
    ):
        with pytest.raises(lean.Unsupported):
            lean.translate_lean_statement(statement)


def test_witness_typed_v2():
    empty = lean.translate_lean_statement("False")
    assert lean.witnessTypedV2(empty, {}) and not lean.witnessTypedV2(empty, {"x": "0"})
    ir = lean.translate_lean_statement(
        "∀ (n : ℕ) (i : Fin n) (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin 2)) "
        "(A : Matrix (Fin n) (Fin 2) ℝ) (b : Bool) (r : ℝ) (z : ℤ), True"
    )
    valid = {
        "n": "2",
        "i": "1",
        "x": '["1/2","-3"]',
        "y": '["1","0"]',
        "A": '[["1","0"],["0","2"]]',
        "b": "false",
        "r": "-3/2",
        "z": "-1",
    }
    assert lean.witness_typed_v2(ir, valid)
    for field, invalid in {
        "n": ["0", "02", "17", "-1"],
        "i": ["2", "-1", "1/2"],
        "b": ["1", "True", True],
        "r": ["2/4", "1/1", "0.5", "-0", "1/0", "9" * 257],
        "z": ["1/2", "1.0"],
        "x": ['["1"]', "[1,2]", '["1", "2"]', '["2/4","1"]'],
        "y": [r'["0","\u0031"]'],
        "A": ['[["1"],["2","3"]]', '["1","2"]', '[["1","0"],["1/2","2/4"]]'],
    }.items():
        for raw in invalid:
            assert not lean.witness_typed_v2(ir, {**valid, field: raw})
    valid["other"] = valid.pop("i")
    assert not lean.witness_typed_v2(ir, valid)
    fn = lean.translate_lean_statement("∀ f : ℝ → ℝ, IsLinearMap ℝ f")
    assert not lean.witness_typed_v2(fn, {"f": "fn:x"})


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


def test_existential_is_recognized_but_not_exactly_lowered():
    result = solver.falsify(spec("∃ x : ℤ, x = 0"))
    assert result["verdict"] == "inconclusive_unknown"
    assert not result["witness_replayed"]


def test_exact_composites_and_all_principal_minors():
    for n in (2, 3, 4):
        a = [[solver._num(int(i == j)) for j in range(n)] for i in range(n)]
        assert len(list(solver.principal_minors(a, False))) == 2**n - 1
        assert len(list(solver.principal_minors(a, True))) == n
        ir = lean.translate_lean_statement(
            f"∀ A : Matrix (Fin {n}) (Fin {n}) ℝ, A.PosSemidef → False"
        )
        m = [[str(int(i == j)) for j in range(n)] for i in range(n)]

        def valid(m, ir=ir):
            return solver.replay_witness(ir, {"A": json.dumps(m, separators=(",", ":"))})

        assert valid(m)
        m[0][1] = "1"
        assert not valid(m)
        m[0][1] = m[0][0] = "0"
        m[-1][-1] = "-1"
        assert not valid(m)  # all leading determinants zero, non-leading minor negative
    for typ, expected in [("Fin 2 → ℝ", True), ("EuclideanSpace ℝ (Fin 2)", False)]:
        ir = lean.translate_lean_statement(f"∀ x : {typ}, ‖x‖ ≤ 1 → False")
        assert solver.replay_witness(ir, {"x": '["1","1"]'}) == expected


def test_cpu_limit_never_raised():
    with (
        patch.object(solver.resource, "getrlimit", return_value=(3, 3)),
        patch.object(solver.resource, "setrlimit") as limits,
    ):
        solver.clamp_limits(5)
        limits.assert_any_call(solver.resource.RLIMIT_CPU, (3, 3))


def test_bad_hash_and_time_limit():
    check = spec("False")
    with pytest.raises(ValueError):
        solver.falsify({**check, "lean_statement": "True"})
    for seconds in (0, -1, 5.01, 16, float("nan")):
        with pytest.raises(ValueError):
            solver.falsify(check, timeout=seconds)
    with patch.object(solver, "_z3", side_effect=TimeoutError):
        assert solver.falsify(check)["verdict"] == "inconclusive_timeout"
