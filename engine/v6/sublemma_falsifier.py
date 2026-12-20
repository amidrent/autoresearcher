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
from contextlib import suppress
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

if __package__:
    from . import lean_to_falsify as lean
else:  # The sandbox mounts only these two files, not the repository.
    import lean_to_falsify as lean

MAX_BYTES = 1 << 20
MAX_SECONDS = 5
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


def _node(op, *args, sort="Real"):
    return {"op": op, "sort": sort, "args": args}


def _num(n):
    return {"op": "num", "sort": "Real", "value": str(n)}


def _fold(op, values):
    it = iter(values)
    acc = next(it)
    for x in it:
        acc = _node(op, acc, x, sort="Prop" if op == "∧" else "Real")
    return acc


def _det(a):
    if len(a) == 1:
        return a[0][0]
    acc = _num(0)
    for j, x in enumerate(a[0]):
        minor = [row[:j] + row[j + 1 :] for row in a[1:]]
        acc = _node("-" if j % 2 else "+", acc, _node("*", x, _det(minor)))
    return acc


def principal_minors(a, positive):
    # Sylvester's leading-minor criterion is NOT sufficient for PSD.
    for k in range(1, len(a) + 1):
        for indices in itertools.combinations(range(len(a)), k):
            yield _det([[a[i][j] for j in indices] for i in indices])
            if positive:
                break


def _matrix_predicate(op, a):
    tests = [_node("=", a[i][j], a[j][i], sort="Prop") for i in range(len(a)) for j in range(i)]
    if op != "is_symmetric":
        pd = op == "pos_def"
        tests.extend(
            _node(">" if pd else "≥", d, _num(0), sort="Prop") for d in principal_minors(a, pd)
        )
    return _fold("∧", tests) if tests else {"op": "True", "sort": "Prop"}


def _pair(a, b, fn):
    if not isinstance(a, list) and not isinstance(b, list):
        return fn(a, b)
    size = len(a) if isinstance(a, list) else len(b)
    return [
        _pair(a[i] if isinstance(a, list) else a, b[i] if isinstance(b, list) else b, fn)
        for i in range(size)
    ]


def _entries(x):
    if isinstance(x, list):
        for y in x:
            yield from _entries(y)
    else:
        yield x


def _dot(x, y):
    return _fold("+", (_node("*", a, b) for a, b in zip(x, y, strict=True)))


def _index(a, i):
    if i["op"] == "num":
        return a[int(i["value"])]
    result = a[-1]
    for j in reversed(range(len(a) - 1)):
        result = _node("ite", _node("=", i, _num(j), sort="Prop"), a[j], result)
    return result


def _composite(op, a, b):
    if op in ("pos_def", "pos_semidef", "is_symmetric"):
        return _matrix_predicate(op, a)
    if op == "vec_get":
        return _index(a, b)
    if op == "transpose":
        return list(map(list, zip(*a, strict=True)))
    if op == "trace":
        return _fold("+", (r[i] for i, r in enumerate(a)))
    if op == "dot":
        return _dot(a, b)
    if op == "mul_vec":
        return [_dot(row, b) for row in a]
    if op == "mat_mul":
        return [[_dot(row, col) for col in zip(*b, strict=True)] for row in a]
    if op == "pi_norm":
        return _fold("max", (_node("abs", x) for x in a))
    if op == "euclid_norm":
        return _node("sqrt", _dot(a, a))
    if op in ("v_add", "v_sub", "v_smul", "m_add", "m_sub", "m_smul"):
        symbol = {"add": "+", "sub": "-", "smul": "*"}[op[2:]]
        return _pair(a, b, lambda x, y: _node(symbol, x, y))
    if op in ("=", "≠", "≤", "≥", "<", ">"):
        # Strict Pi order means <= everywhere, not equal everywhere.
        if op in ("<", ">"):
            return _node(
                "∧", _composite("≤" if op == "<" else "≥", a, b), _composite("≠", a, b), sort="Prop"
            )
        rel = "=" if op == "≠" else op
        tests = _pair(a, b, lambda x, y: _node(rel, x, y, sort="Prop"))
        pred = _fold("∧", _entries(tests))
        return _node("¬", pred, sort="Prop") if op == "≠" else pred
    raise Unknown


def expand(ir, witness=None):
    """Lower once to a scalar tree shared by SMT, SymPy, grid and interval replay."""
    if ir["schema_version"] == lean.IR_SCHEMA:
        return ir, {v["name"]: (v["sort"], v["name"]) for v in ir["variables"]}
    layout, env, variables, bounds = {}, {}, [], []

    def dim(d):
        if d.isdigit():
            return int(d)
        if witness is None:
            raise Unknown
        return int(witness[d])

    def scalar(sort):
        name = f"a{len(variables)}"
        variables.append({"name": name, "sort": sort})
        return {"op": "var", "sort": sort, "value": name}

    for v in ir["variables"]:
        name, sort = v["name"], v["sort"]
        m, n = dim(v.get("dim_m", "1")), dim(v.get("dim_n", "1"))
        if sort in ("PiVec", "EuclidVec") and m <= 8:
            val = [scalar("Real") for _ in range(m)]
        elif sort == "Mat" and max(m, n) <= (4 if witness is not None else 3):
            val = [[scalar("Real") for _ in range(n)] for _ in range(m)]
        elif sort in ("Fin", "Bool"):
            val = scalar("Nat")
            bounds.append(_node("<", val, _num(2 if sort == "Bool" else m), sort="Prop"))
        elif sort in ("Real", "Nat", "Int"):
            val = scalar(sort)
        else:
            raise Unknown
        env[name] = val

        def names(x):
            return [names(y) for y in x] if isinstance(x, list) else x["value"]

        layout[name] = (sort, names(val))

    budget = 32768

    def lower(t, scope):
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Unknown
        op = t["op"]
        if op == "var":
            return scope[t["value"]]
        if op in ("true", "false"):
            return _num(int(op == "true"))
        if op in ("fin_forall", "fin_sum"):
            name, _, d = t["value"].split(":")
            return _fold(
                "∧" if op == "fin_forall" else "+",
                (lower(t["args"][0], {**scope, name: _num(i)}) for i in range(dim(d))),
            )
        if op in ("exists", "fin_exists", "convex_on", "concave_on", "is_linear_map"):
            raise Unknown
        args = [lower(x, scope) for x in t.get("args", ())]
        if op == "mat_get":
            a, i, j = args
            return _index([_index(row, j) for row in a], i)
        if any(isinstance(a, list) for a in args):
            return _composite(op, args[0], args[-1])
        return {**t, "args": args}

    return {
        "schema_version": lean.IR_SCHEMA,
        "variables": variables,
        "assumptions": bounds + [lower(h, env) for h in ir["assumptions"]],
        "conclusion": lower(ir["conclusion"], env),
    }, layout


def flatten(layout, witness):
    out = {}
    for key, (sort, names) in layout.items():
        value = witness[key]
        if sort == "Bool":
            value = str(int(value == "true"))
        if isinstance(names, list):
            value = json.loads(value)
        out.update(zip(_entries(names), _entries(value), strict=True))
    return out


def pack(layout, values):
    def get(names):
        return [get(x) for x in names] if isinstance(names, list) else values[names]

    out = {}
    for key, (sort, names) in layout.items():
        x = get(names)
        if sort == "Bool":
            x = "true" if x == "1" else "false"
        out[key] = json.dumps(x, separators=(",", ":")) if isinstance(x, list) else x
    return out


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
    if op == "ite":
        return _arith(t["args"][1 if _holds(t["args"][0], point) else 2], point)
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
        if ir["schema_version"] == lean.IR_SCHEMA_V2:
            if not lean.witness_typed_v2(ir, witness):
                return False
            ir, layout = expand(ir, witness)
            witness = flatten(layout, witness)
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
    ir, layout = expand(ir)
    import z3

    solver = z3.Solver()
    symbols = {}
    for v in ir["variables"]:
        name = v["name"]
        x = z3.Real(name) if v["sort"] == "Real" else z3.Int(name)
        if v["sort"] == "Nat":
            solver.add(x >= 0)
        symbols[name] = x

    def lower(t):
        op = t["op"]
        if op == "var":
            return symbols[t["value"]]
        if op == "num":
            return (z3.RealVal if t["sort"] == "Real" else z3.IntVal)(t["value"])
        if op in ("True", "False"):
            return z3.BoolVal(op == "True")
        args = [lower(x) for x in t["args"]]
        a, b = args[0], args[-1]
        if op == "sqrt":
            root = z3.FreshReal()
            solver.add(root >= 0, root * root == z3.If(a < 0, 0, a))
            return root
        if op == "-" and t["sort"] == "Nat":
            return z3.If(a < b, 0, a - b)
        if op == "/":
            return z3.If(b == 0, 0, a / b)
        if op == "^":
            if not z3.is_int_value(b):
                raise Unknown
            power = b.as_long()
            if not 0 <= power <= 128:
                raise Unknown
            one = z3.RealVal(1) if z3.is_real(a) else z3.IntVal(1)
            return math.prod([a] * power, start=one)
        return {
            "=": lambda: a == b,
            "≠": lambda: a != b,
            "≤": lambda: a <= b,
            "<": lambda: a < b,
            "≥": lambda: a >= b,
            ">": lambda: a > b,
            "∧": lambda: z3.And(*args),
            "∨": lambda: z3.Or(*args),
            "¬": lambda: z3.Not(a),
            "ite": lambda: z3.If(*args),
            "min": lambda: z3.If(a < b, a, b),
            "max": lambda: z3.If(a > b, a, b),
            "abs": lambda: z3.If(a < 0, -a, a),
            "neg": lambda: -a,
            "+": lambda: a + b,
            "-": lambda: a - b,
            "*": lambda: a * b,
        }[op]()

    def check(*constraints):
        solver.set(timeout=max(1, int((deadline - time.monotonic()) * 1000)))
        return solver.check(*constraints)

    try:
        for t in ir["assumptions"]:
            solver.add(lower(t))
        status = check(z3.Not(lower(ir["conclusion"])))
        if status == z3.unsat:
            if ir["assumptions"]:
                feasible = check()
                if feasible == z3.unsat:
                    return "inconclusive_empty_domain", {}, 0
                if feasible != z3.sat:
                    return "inconclusive_unknown", {}, 0
            return "survived", {}, 0
        if status != z3.sat:
            return (
                (
                    "inconclusive_timeout"
                    if "timeout" in solver.reason_unknown()
                    else "inconclusive_unknown"
                ),
                {},
                0,
            )
        model = solver.model()
        witness = {}
        for name, symbol in symbols.items():
            value = model.eval(symbol, model_completion=True)
            if z3.is_int_value(value):
                witness[name] = str(value.as_long())
            elif z3.is_rational_value(value):
                witness[name] = str(value.as_fraction())
            else:
                return "inconclusive_unreplayed", {}, 0
        return "sat", pack(layout, witness), 0
    except z3.Z3Exception:
        return "inconclusive_error", {}, 0


def _grid(ir: lean.Term, spec: lean.Term, deadline: float) -> tuple[str, dict[str, str], int]:
    grids = []
    composite = ir["schema_version"] == lean.IR_SCHEMA_V2
    for v, supplied in zip(ir["variables"], spec["variables"], strict=True):
        grids.append(
            supplied["grid"] if composite else [_value(x, v["sort"]) for x in supplied["grid"]]
        )
    if math.prod(map(len, grids)) > 65536:
        raise ValueError("oversized grid")
    names = [v["name"] for v in ir["variables"]]
    count = 0
    scalar, layout = expand(ir)
    for values in itertools.product(*grids):
        if time.monotonic() >= deadline:
            raise TimeoutError
        witness = dict(zip(names, map(str, values), strict=True))
        if not lean.witness_typed_v2(ir, witness):
            raise ValueError("invalid grid point")
        point = _point(scalar, flatten(layout, witness))
        if not all(_holds(t, point) for t in scalar["assumptions"]):
            continue
        count += 1
        if not _holds(scalar["conclusion"], point):
            return "sat", witness, count
    return ("survived" if count else "inconclusive_empty_domain"), {}, count


def _sympy(ir: lean.Term, deadline: float) -> tuple[str, dict[str, str], int]:
    """Construct symbolic terms without sympify/parse_expr on any user text.

    SymPy's simplifier and exact substitutions are a bounded witness search,
    not a proof of an infinite universal statement by sampling.
    """
    ir, layout = expand(ir)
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
        if op == "ite":
            return sp.Piecewise((args[1], a), (b, True))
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

    hypotheses = [lower(t) for t in ir["assumptions"]]
    hypotheses.extend(symbols[v["name"]] >= 0 for v in ir["variables"] if v["sort"] == "Nat")
    feasible = sp.And(*hypotheses)
    if len(symbols) == 1 and hypotheses:
        with suppress(NotImplementedError, ValueError):
            feasible = sp.reduce_inequalities(hypotheses, list(symbols.values()))
    if feasible == sp.false:
        return "inconclusive_empty_domain", {}, 0
    check = sp.And(feasible, sp.Not(lower(ir["conclusion"])))
    if check == sp.false and feasible == sp.true:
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
        point = dict(zip(symbols.values(), values, strict=True))
        if check == sp.false and feasible.subs(point) == sp.true:
            return "survived", {}, 0
        if check.subs(point) == sp.true:
            return "sat", pack(layout, dict(zip(symbols, map(str, values), strict=True))), 0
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
        not in (
            "auto",
            "smt2_structured",
            "sympy",
            "finite_grid",
            "unsupported_abstract",
            "numeric",
        )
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
        raise ValueError("timeout outside (0,5]")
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
    out["verdict"] = "inconclusive_translation_mismatch"
    try:
        if ir["schema_version"] == lean.IR_SCHEMA_V2 and spec["kind"] == "finite_grid":
            axes = [(v["name"], v["sort"]) for v in spec["variables"]]
            if axes != [(v["name"], v["sort"]) for v in ir["variables"]] or any(
                spec[k] for k in ("conclusion", "smt2_conclusion", "assumptions")
            ):
                return out
        elif not lean.equivalent_spec(ir, spec):
            return out
    except (ValueError, KeyError, TypeError):
        return out
    backend = {
        "auto": "z3",
        "smt2_structured": "z3",
        "sympy": "sympy",
        "finite_grid": "finite_grid",
    }
    if spec["kind"] not in backend:
        return out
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
        if verdict == "inconclusive_empty_domain" and spec["kind"] != "finite_grid":
            out["infeasible_hypotheses"] = True
        out["verdict"] = verdict
    except (TimeoutError, MemoryError):
        out.update(verdict="inconclusive_timeout", witness={}, witness_replayed=False)
    except Unknown:
        out["verdict"] = "inconclusive_unknown"
    except (
        KeyError,
        IndexError,
        ValueError,
        TypeError,
        ArithmeticError,
        ImportError,
        RecursionError,
    ):
        out["verdict"] = "inconclusive_error"
    return out


def clamp_limits(timeout):
    for which, cap in ((resource.RLIMIT_CPU, math.ceil(timeout)), (resource.RLIMIT_AS, 2 << 30)):
        soft, hard = resource.getrlimit(which)
        limit = min(x for x in (soft, hard, cap) if x != resource.RLIM_INFINITY)
        resource.setrlimit(which, (limit, hard))


def main() -> int:
    clamp_limits(MAX_SECONDS)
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
