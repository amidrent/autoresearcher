"""Domain B sub-lemma checker. Only the Go launcher can attest sandbox enforcement.

Backends propose witnesses, never verdicts. The independent replay below has no
solver dependencies and evaluates the Lean-derived IR, not solver expressions.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import re
import resource
import sys
import time
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

if __package__:
    from . import lean_to_falsify as lean
else:  # The sandbox mounts only these two files, not the repository.
    import lean_to_falsify as lean

MAX_BYTES = 1 << 20
MAX_SECONDS = 15
RATIONAL = re.compile(r"-?[0-9]{1,256}(?:/[1-9][0-9]{0,255}|\.[0-9]{1,256})?")


class Unknown(ArithmeticError):
    """Inexact comparison or a calculation beyond the replay budget."""


def _value(text: str, sort: str) -> Fraction:
    if not isinstance(text, str) or not RATIONAL.fullmatch(text):
        raise ValueError("not a rational")
    x = Fraction(text)
    if (sort != "Real" and x.denominator != 1) or (sort == "Nat" and x < 0):
        raise ValueError("wrong witness sort")
    return x


def _point(ir: lean.Term, witness: dict[str, str]) -> dict[str, Fraction]:
    variables = ir["variables"]
    if not isinstance(witness, dict) or set(witness) != {v["name"] for v in variables}:
        raise ValueError("incomplete or extraneous witness")
    return {v["name"]: _value(witness[v["name"]], v["sort"]) for v in variables}


def _root_bound(x: Fraction, upper: bool) -> Fraction:
    # Real.sqrt is zero on negative arguments. Detect rational squares before
    # outward rounding so that e.g. sqrt(1/9) = 1/3 is decided exactly.
    if x <= 0:
        return Fraction(0)
    n = x.numerator * x.denominator
    root = math.isqrt(n)
    if root * root == n:
        return Fraction(root, x.denominator)
    return Fraction(math.isqrt(n << 256) + int(upper), x.denominator << 128)


@dataclass(frozen=True)
class Interval:
    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        if self.lo > self.hi or any(
            x.numerator.bit_length() + x.denominator.bit_length() > 8192 for x in (self.lo, self.hi)
        ):
            raise Unknown

    def mul(self, b: Interval) -> Interval:
        ends = (self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi)
        return Interval(min(ends), max(ends))

    def absolute(self) -> Interval:
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return Interval(-self.hi, -self.lo)
        return Interval(Fraction(0), max(-self.lo, self.hi))

    def power(self, b: Interval) -> Interval:
        if b.lo != b.hi or b.lo.denominator != 1 or not 0 <= b.lo <= 128:
            raise Unknown
        exponent = int(b.lo)
        base = self if exponent % 2 else self.absolute()
        return Interval(base.lo**exponent, base.hi**exponent)

    def divide(self, b: Interval, sort: str) -> Interval:
        if b.lo == b.hi == 0:
            return _exact(Fraction(0))
        if b.lo <= 0 <= b.hi:
            raise Unknown
        if sort == "Real":
            return self.mul(Interval(1 / b.hi, 1 / b.lo))
        if self.lo != self.hi or b.lo != b.hi:
            raise Unknown
        # Lean Int.ediv uses a nonnegative remainder even for negative divisors.
        q = self.lo // abs(b.lo)
        return _exact(Fraction(q if b.lo > 0 else -q))


def _exact(x: Fraction) -> Interval:
    return Interval(x, x)


def _arith(t: lean.Term, point: dict[str, Fraction]) -> Interval:
    op = t["op"]
    if op == "var":
        return _exact(point[t["value"]])
    if op == "num":
        return _exact(Fraction(t["value"]))
    a = _arith(t["args"][0], point)
    if op == "abs":
        return a.absolute()
    if op == "neg":
        return Interval(-a.hi, -a.lo)
    if op == "sqrt":
        return Interval(_root_bound(a.lo, False), _root_bound(a.hi, True))
    b = _arith(t["args"][1], point)
    if op == "+":
        return Interval(a.lo + b.lo, a.hi + b.hi)
    if op == "-":
        lo, hi = a.lo - b.hi, a.hi - b.lo
        if t["sort"] == "Nat":
            lo, hi = max(lo, Fraction(0)), max(hi, Fraction(0))
        return Interval(lo, hi)
    if op == "*":
        return a.mul(b)
    if op == "/":
        return a.divide(b, t["sort"])
    if op == "^":
        return a.power(b)
    if op in ("min", "max"):
        fn = min if op == "min" else max
        return Interval(fn(a.lo, b.lo), fn(a.hi, b.hi))
    raise Unknown


def _holds(t: lean.Term, point: dict[str, Fraction]) -> bool:
    op = t["op"]
    if op in ("True", "False"):
        return op == "True"
    args = t["args"]
    if op == "¬":
        return not _holds(args[0], point)
    if op == "∧":
        return all(_holds(arg, point) for arg in args)
    if op == "∨":
        return any(_holds(arg, point) for arg in args)
    a, b = (_arith(arg, point) for arg in args)
    if op in ("=", "≠"):
        if a.hi < b.lo or b.hi < a.lo:
            return op == "≠"
        if a.lo == a.hi == b.lo == b.hi:
            return op == "="
        raise Unknown
    if op in (">", "≥"):
        a, b = b, a
    if op in ("<", ">"):
        if a.hi < b.lo:
            return True
        if a.lo >= b.hi:
            return False
    if op in ("≤", "≥"):
        if a.hi <= b.lo:
            return True
        if a.lo > b.hi:
            return False
    raise Unknown


def replay_witness(ir: lean.Term, witness: dict[str, str]) -> bool:
    try:
        point = _point(ir, witness)
        return all(_holds(t, point) for t in ir["assumptions"]) and not _holds(
            ir["conclusion"], point
        )
    except (ArithmeticError, ValueError, KeyError, TypeError):
        return False


def build_smt2(ir: lean.Term) -> str:
    """Derive the whole query. Never append user SMT or negate pre-negated metadata."""
    lines = []
    for v in ir["variables"]:
        name = lean.smt_symbol(v["name"])
        sort = "Real" if v["sort"] == "Real" else "Int"
        lines.append(f"(declare-const {name} {sort})")
        if v["sort"] == "Nat":
            lines.append(f"(assert (>= {name} 0))")
    lines.extend(f"(assert {lean.smt_term(t)})" for t in ir["assumptions"])
    lines.append(f"(assert (not {lean.smt_term(ir['conclusion'])}))")
    return "\n".join(lines)


def _z3(ir: lean.Term, deadline: float) -> tuple[str, dict[str, str], int]:
    import z3

    solver = z3.Solver()
    solver.set(timeout=max(1, int((deadline - time.monotonic()) * 1000)))
    try:
        solver.from_string(build_smt2(ir))
        status = solver.check()
    except z3.Z3Exception:
        return "inconclusive_error", {}, 0
    if status == z3.unsat:
        return "survived", {}, 0
    if status != z3.sat:
        verdict = (
            "inconclusive_timeout"
            if "timeout" in solver.reason_unknown()
            else "inconclusive_unknown"
        )
        return verdict, {}, 0
    model = solver.model()
    witness = {}
    for v in ir["variables"]:
        make = z3.Real if v["sort"] == "Real" else z3.Int
        value = model.eval(make(v["name"]), model_completion=True)
        if z3.is_int_value(value):
            witness[v["name"]] = str(value.as_long())
        elif z3.is_rational_value(value):
            witness[v["name"]] = str(value.as_fraction())
        else:
            return "inconclusive_unreplayed", {}, 0
    return "sat", witness, 0


def _grid(ir: lean.Term, spec: lean.Term, deadline: float) -> tuple[str, dict[str, str], int]:
    grids = []
    for v, supplied in zip(ir["variables"], spec["variables"], strict=True):
        grids.append([_value(x, v["sort"]) for x in supplied["grid"]])
    if math.prod(map(len, grids)) > 65536:
        raise ValueError("oversized grid")
    names = [v["name"] for v in ir["variables"]]
    count = 0
    for values in itertools.product(*grids):
        if time.monotonic() >= deadline:
            raise TimeoutError
        point = dict(zip(names, values, strict=True))
        if not all(_holds(t, point) for t in ir["assumptions"]):
            continue
        count += 1
        if not _holds(ir["conclusion"], point):
            return "sat", {k: str(v) for k, v in point.items()}, count
    return ("survived" if count else "inconclusive_empty_domain"), {}, count


def _sympy(ir: lean.Term, deadline: float) -> tuple[str, dict[str, str], int]:
    """Construct symbolic terms without sympify/parse_expr on any user text.

    SymPy's simplifier and exact substitutions are a bounded witness search,
    not a proof of an infinite universal statement by sampling.
    """
    import sympy as sp

    symbols = {v["name"]: sp.Dummy(real=True) for v in ir["variables"]}
    candidates = [0, 1, -1, 2, -2, sp.Rational(1, 2), sp.Rational(-1, 2)]

    def lower(t: lean.Term) -> Any:
        op, sort = t["op"], t["sort"]
        if op == "var":
            return symbols[t["value"]]
        if op == "num":
            n = int(t["value"])
            candidates.extend((n, n - 1, n + 1))
            return sp.Integer(n)
        if op in ("True", "False"):
            return sp.true if op == "True" else sp.false
        args = [lower(x) for x in t["args"]]
        a, b = args[0], args[-1]
        if op == "-" and sort == "Nat":
            return sp.Max(a - b, 0)
        if op == "/":
            if b == 0:
                return sp.Integer(0)
            expr = a / b if sort == "Real" else sp.sign(b) * sp.floor(a / sp.Abs(b))
            return sp.Piecewise((0, sp.Eq(b, 0)), (expr, True))
        if op == "^" and (not b.is_Integer or b < 0 or b > 128):
            raise Unknown
        fn = {
            "=": sp.Eq,
            "≠": sp.Ne,
            "<": sp.Lt,
            "≤": sp.Le,
            ">": sp.Gt,
            "≥": sp.Ge,
            "∧": sp.And,
            "∨": sp.Or,
            "¬": sp.Not,
            "min": sp.Min,
            "max": sp.Max,
            "neg": lambda x: -x,
            "abs": sp.Abs,
            "sqrt": lambda x: sp.sqrt(sp.Max(0, x)),
            "+": sp.Add,
            "*": sp.Mul,
            "-": lambda x, y: x - y,
            "^": sp.Pow,
        }[op]
        return fn(*args)

    check = sp.And(*(lower(t) for t in ir["assumptions"]), sp.Not(lower(ir["conclusion"])))
    if check == sp.false:
        return "survived", {}, 0
    choices = []
    for v in ir["variables"]:
        vals = [
            x
            for x in dict.fromkeys(candidates)
            if (v["sort"] == "Real" or int(x) == x) and (v["sort"] != "Nat" or x >= 0)
        ]
        choices.append(vals)
    for values in itertools.islice(itertools.product(*choices), 4096):
        if time.monotonic() >= deadline:
            raise TimeoutError
        if check.subs(dict(zip(symbols.values(), values, strict=True))) == sp.true:
            return "sat", dict(zip(symbols, map(str, values), strict=True)), 0
    return "inconclusive_unknown", {}, 0


def _validate(spec: lean.Term) -> None:
    strings = {
        "node_id",
        "lean_statement",
        "lean_statement_sha256",
        "conclusion",
        "smt2_conclusion",
    }
    required = strings | {"schema_version", "node_revision", "kind", "variables", "assumptions"}
    if not isinstance(spec, dict) or set(spec) != required:
        raise ValueError("expected closed check record")
    if (
        spec["schema_version"] != "ar.sublemma_check.v1"
        or not all(isinstance(spec[k], str) for k in strings)
        or not spec["node_id"].strip()
        or not spec["lean_statement"].strip()
        or type(spec["node_revision"]) is not int
        or spec["node_revision"] < 1
        or spec["kind"]
        not in ("auto", "smt2_structured", "sympy", "finite_grid", "unsupported_abstract")
        or not isinstance(spec["assumptions"], list)
        or not all(isinstance(a, str) for a in spec["assumptions"])
        or not isinstance(spec["variables"], list)
    ):
        raise ValueError("invalid check fields")
    for v in spec["variables"]:
        if (
            not isinstance(v, dict)
            or set(v) != {"name", "sort", "grid"}
            or not isinstance(v["name"], str)
            or not isinstance(v["sort"], str)
            or not isinstance(v["grid"], list)
            or not all(isinstance(x, str) for x in v["grid"])
        ):
            raise ValueError("invalid variable")


def falsify(spec: lean.Term, *, timeout: float = MAX_SECONDS) -> lean.Term:
    _validate(spec)
    if not 0 < timeout <= MAX_SECONDS:
        raise ValueError("timeout outside (0,15]")
    deadline = time.monotonic() + timeout
    statement = spec["lean_statement"]
    if hashlib.sha256(statement.encode()).hexdigest() != spec["lean_statement_sha256"]:
        raise ValueError("statement digest mismatch")
    out = {
        "verdict": "inconclusive_unsupported",
        "solver_backend": "",
        "ir_sha256": "",
        "witness": {},
        "witness_replayed": False,
        "evaluated_feasible_points": 0,
    }
    try:
        ir = lean.translate_lean_statement(statement)
    except lean.Unsupported:
        return out
    out["ir_sha256"] = lean.canonical_hash(ir)
    # W1-R1-12: no legacy solver can authorize v2 before kernel replay.
    if ir["schema_version"] == lean.IR_SCHEMA_V2:
        return out
    out["verdict"] = "inconclusive_translation_mismatch"
    try:
        if not lean.equivalent_spec(ir, spec):
            return out
    except (ValueError, KeyError, TypeError):
        return out
    backend = {
        "auto": "z3",
        "smt2_structured": "z3",
        "sympy": "sympy",
        "finite_grid": "finite_grid",
    }
    out["solver_backend"] = backend[spec["kind"]]
    try:
        if spec["kind"] == "finite_grid":
            verdict, witness, count = _grid(ir, spec, deadline)
        elif spec["kind"] == "sympy":
            verdict, witness, count = _sympy(ir, deadline)
        else:
            verdict, witness, count = _z3(ir, deadline)
        out["evaluated_feasible_points"] = count
        if spec["kind"] == "finite_grid" and count == 0:
            verdict = "inconclusive_empty_domain"
        if verdict in ("sat", "falsified"):
            verdict = "inconclusive_unreplayed"
            if replay_witness(ir, witness):
                verdict = "falsified"
                out.update(witness=witness, witness_replayed=True)
        if time.monotonic() >= deadline:
            raise TimeoutError
        out["verdict"] = verdict
    except (TimeoutError, MemoryError):
        out.update(verdict="inconclusive_timeout", witness={}, witness_replayed=False)
    except Unknown:
        out["verdict"] = "inconclusive_unknown"
    except (KeyError, ValueError, TypeError, ArithmeticError):
        out["verdict"] = "inconclusive_error"
    return out


def main() -> int:
    resource.setrlimit(resource.RLIMIT_CPU, (15, 15))
    resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))
    raw = sys.stdin.buffer.read(MAX_BYTES + 1)
    if len(raw) > MAX_BYTES:
        return 2
    spec = json.loads(raw)
    data = json.dumps(falsify(spec), ensure_ascii=False, separators=(",", ":")).encode() + b"\n"
    if len(data) > MAX_BYTES:
        return 2
    sys.stdout.buffer.write(data)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
