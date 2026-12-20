"""Bounded Domain-B candidate search. Numerical evidence is never proof."""

import hashlib
import json
import math
import random
import sys
import time
from fractions import Fraction
from itertools import islice
from typing import NamedTuple

if __name__ == "__main__":  # RO FD mounts in /opt
    import lean_to_falsify as lean
    import sublemma_falsifier as exact
else:
    from engine.v6 import lean_to_falsify as lean
    from engine.v6 import sublemma_falsifier as exact


class Sample(NamedTuple):
    point: dict
    scale: float
    residual: float
    margin: float
    interior: bool


def point_scale(point):
    values = (abs(x) for x in exact._entries(list(point.values())) if not isinstance(x, str))
    return max(1.0, max(values, default=0.0))


def psd_residual(matrix, positive=False):
    import numpy as np

    a = np.asarray(matrix, dtype=float)
    skew = float(np.max(np.abs(a - a.T)))
    least = float(np.linalg.eigvalsh((a + a.T) / 2)[0])
    return max(skew, 0.0, (1e-9 if positive else 0.0) - least)


def _dim(d, point):
    n = int(d) if d.isdigit() else int(point[d])
    if not 1 <= n <= 16:
        raise exact.Unknown
    return n


def _bindings(t, p):
    name, _, d = t["value"].split(":")
    for i in range(_dim(d, p)):
        yield {**p, name: i}


def _dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def _function(label, x):
    x = x if isinstance(x, list) else [x]
    a = sum(x)
    if label == "fn:norm2":
        return _dot(x, x)
    if label == "fn:abs":
        return sum(map(abs, x))
    if label == "fn:relu":
        return max(0, a - 0.5)
    if label == "fn:quad":
        return 0.5 * _dot(x, x) + a
    if label == "fn:affine":
        return a + 1
    if label == "fn:linear":
        return a
    if label.startswith("fn:neg_"):
        return -_function("fn:" + label[7:], x)
    raise exact.Unknown


def value(t, p):
    op = t["op"]
    if op == "var":
        return p[t["value"]]
    if op == "num":
        return float(t["value"])
    if op in ("true", "false"):
        return op == "true"
    if op == "fin_sum":
        return sum(value(t["args"][0], q) for q in _bindings(t, p))
    args = [value(x, p) for x in t["args"]]
    a, b = args[0], args[-1]
    if op == "vec_get":
        return a[int(b)]
    if op == "mat_get":
        return a[int(args[1])][int(b)]
    if op == "fun_apply":
        return _function(a, b)
    if op == "pi_norm":
        return max(map(abs, a))
    if op == "euclid_norm":
        return math.sqrt(_dot(a, a))
    if op == "dot":
        return _dot(a, b)
    if op == "mul_vec":
        return [_dot(row, b) for row in a]
    if op == "mat_mul":
        return [[_dot(row, col) for col in zip(*b, strict=True)] for row in a]
    if op == "transpose":
        return list(map(list, zip(*a, strict=True)))
    if op == "trace":
        return sum(row[i] for i, row in enumerate(a))
    if op in ("v_add", "v_sub", "v_smul", "m_add", "m_sub", "m_smul"):
        fn = {"add": lambda x, y: x + y, "sub": lambda x, y: x - y, "smul": lambda x, y: x * y}
        return exact._pair(a, b, fn[op[2:]])
    if op == "-" and t["sort"] == "Nat":
        return max(0, a - b)
    if op == "/":
        if b == 0:
            return 0
        if t["sort"] == "Real":
            return a / b
        return (a // abs(b)) * (1 if b > 0 else -1)
    return {
        "neg": lambda: -a,
        "sqrt": lambda: math.sqrt(max(a, 0)),
        "abs": lambda: abs(a),
        "min": lambda: min(a, b),
        "max": lambda: max(a, b),
        "+": lambda: a + b,
        "-": lambda: a - b,
        "*": lambda: a * b,
        "^": lambda: a**b,
    }[op]()


def _comparison(op, a, b, normalized):
    if not math.isfinite(a) or not math.isfinite(b):
        raise exact.Unknown
    if op in ("≥", ">"):
        a, b = b, a
    raw = abs(a - b) if op == "=" else max(0.0, a - b)
    if op == "≠":
        raw = float(a == b)
    if normalized:
        raw /= max(1.0, abs(a), abs(b))
    return raw


def violation(t, p, normalized=False):
    op, args = t["op"], t.get("args", [])
    if op in ("True", "False"):
        return float(op == "False")
    if op in ("∧", "∨"):
        return (max if op == "∧" else min)(violation(a, p, normalized) for a in args)
    if op in ("fin_forall", "fin_exists"):
        return (max if op == "fin_forall" else min)(
            violation(args[0], q, normalized) for q in _bindings(t, p)
        )
    if op == "exists":
        return inner_margin(t, p)
    if op == "¬":
        inverse = {"≤": ">", "≥": "<", "<": "≥", ">": "≤", "=": "≠", "≠": "="}
        return violation({**args[0], "op": inverse[args[0]["op"]]}, p, normalized)
    if op in ("pos_semidef", "pos_def", "is_symmetric"):
        a = value(args[0], p)
        if op == "is_symmetric":
            r = max(abs(x - a[j][i]) for i, row in enumerate(a) for j, x in enumerate(row))
        else:
            r = psd_residual(a, op == "pos_def")
        return r / max(1.0, math.hypot(*exact._entries(a))) if normalized else r
    if op in ("convex_on", "concave_on", "is_linear_map"):
        label = value(args[-1], p)
        if op == "is_linear_map":
            return float(label != "fn:linear")
        return float(
            label not in ("fn:linear", "fn:affine")
            and label.startswith("fn:neg_") != (op == "concave_on")
        )
    if op not in ("<", "≤", ">", "≥", "=", "≠"):
        raise exact.Unknown
    a, b = (value(x, p) for x in args)
    vals = exact._pair(a, b, lambda x, y: _comparison(op, x, y, normalized))
    return (min if op == "≠" else max)(exact._entries(vals))


def normalized_hypothesis_residual(ir, point):
    return max((violation(h, point) for h in ir["assumptions"]), default=0.0) / point_scale(point)


def normalized_margin(ir, point):
    return violation(ir["conclusion"], point, True)


def _slack(t, p):
    op, args = t["op"], t.get("args", [])
    if op == "fin_forall":
        return min(_slack(args[0], q) for q in _bindings(t, p))
    if op == "∧":
        return min(_slack(x, p) for x in args)
    if op in ("≤", "<", "≥", ">"):
        a, b = (value(x, p) for x in args)
        return min(
            exact._entries(exact._pair(a, b, lambda x, y: y - x if op in ("≤", "<") else x - y))
        )
    if op in ("pos_semidef", "pos_def"):
        import numpy as np

        return float(np.linalg.eigvalsh(value(args[0], p))[0])
    return math.inf


def inner_margin(t, point):
    """Optimize only the existential variables, holding the outer point fixed."""
    names = []
    while t["op"] == "exists":
        name, sort, *dims = t["value"].split(":")
        if sort not in ("Real", "PiVec", "EuclidVec"):
            raise exact.Unknown
        names.append((name, _dim(dims[0], point) if dims else 0))
        t = t["args"][0]
    size = sum(n or 1 for _, n in names)

    def objective(y):
        p, k = point.copy(), 0
        for name, n in names:
            p[name] = list(y[k : k + n]) if n else float(y[k])
            k += n or 1
        return violation(t, p, True)

    starts = [[a] * size for a in (0.5, 0.0, -1.0, 1.0)]
    outer = [x for x in exact._entries(list(point.values())) if not isinstance(x, str)]
    if len(outer) >= size:
        starts.append(outer[:size])
    best = min(map(objective, starts))
    if best > 1e-9:
        from scipy.optimize import minimize

        for start in sorted(starts, key=objective)[:2]:
            result = minimize(objective, start, method="Nelder-Mead", options={"maxfev": 120})
            best = min(best, objective(result.x))
            if best <= 1e-9:
                break
    return best


def classify(samples, recourse=False):
    feasible = [x for x in samples if x.residual < 1e-9]
    if not feasible:
        if samples and min(x.residual for x in samples) > 1e-3:
            return "infeasible_hypotheses"
        return None
    if recourse and len(feasible) < 32:
        return None
    failures = [x for x in feasible if x.margin > 1e-3]
    if not failures:
        return None
    if any(x.interior and x.margin == 0 for x in feasible) and not any(
        x.interior for x in failures
    ):
        return "boundary_only_failure"
    if len(feasible) >= 10 and len(failures) * 100 >= 95 * len(feasible):
        return "direction_inverted"
    return "general_numeric_violation"


def _basis(ir, name, index):
    kinds = {
        t["op"]
        for t in ir["assumptions"]
        if t["op"] in ("convex_on", "concave_on", "is_linear_map")
        and t["args"][-1].get("value") == name
    }
    if "is_linear_map" in kinds or len(kinds) > 1:
        return "fn:linear"
    terms = ("norm2", "abs", "relu", "quad", "affine")
    return ("fn:neg_" if "concave_on" in kinds else "fn:") + terms[index % len(terms)]


def discrete_grid(ir):
    """Bounded product, including dependent Fin dimensions. Never expand a large grid."""
    axes = [v for v in ir["variables"] if v["sort"] in ("Bool", "Fin", "Nat", "Int")]

    def walk(i, p):
        if i == len(axes):
            yield p
            return
        v = axes[i]
        name, sort = v["name"], v["sort"]
        if sort == "Bool":
            values = (False, True)
        elif sort == "Fin":
            values = range(_dim(v["dim_m"], p))
        elif name in ir.get("dimensions", []):
            values = range(1, 5)
        else:
            values = range(16) if sort == "Nat" else range(-15, 16)
        for x in values:
            yield from walk(i + 1, {**p, name: x})

    grid = list(islice(walk(0, {}), 257))
    return grid if len(grid) <= 256 else []


def points(ir, rng, grid=None):
    if grid is None:
        grid = discrete_grid(ir)
    # Paired signs keep the two halves of symmetric uncertainty sets balanced.
    for strategy, count in (("random", 256), ("boundary", 64), ("ill", 32)):
        for i in range(count):
            if i % 2 == 0:
                seed = rng.getrandbits(64)
            stream = random.Random(seed)
            sign = 1 if i % 2 else -1
            discrete = grid[i % len(grid)] if grid else {}
            p = {}
            for v in ir["variables"]:
                name, sort = v["name"], v["sort"]
                m, n = _dim(v.get("dim_m", "1"), p), _dim(v.get("dim_n", "1"), p)

                def draw(strategy=strategy, i=i, m=m, sign=sign, stream=stream):
                    if strategy == "boundary":
                        return (0.0, 1.0, -1.0, 0.5, 1 / m, 2.0, -2.0, 1e-8)[i % 8]
                    if strategy == "ill":
                        return sign * 10 ** stream.uniform(-4, 4)
                    return sign * stream.random() * (1 if i < 128 else 4)

                if name in discrete:
                    x = discrete[name]
                elif name in ir.get("dimensions", []):
                    x = rng.randint(1, 4)
                elif sort == "Bool":
                    x = bool(rng.getrandbits(1))
                elif sort == "Fin":
                    x = rng.randrange(m)
                elif sort in ("Nat", "Int"):
                    x = rng.randrange(16) if sort == "Nat" else rng.randint(-15, 15)
                elif sort.endswith("Fun"):
                    x = _basis(ir, name, i)
                elif sort in ("PiVec", "EuclidVec"):
                    x = [draw() for _ in range(m)]
                    if strategy == "random" and i >= 192:
                        norm = sum(map(abs, x))
                        x = [abs(a) / norm for a in x]
                elif sort == "Mat":
                    x = [
                        [draw() * (1 if stream.random() < 0.5 else -1) for _ in range(n)]
                        for _ in range(m)
                    ]
                    if m == n and i % 3 == 0:
                        x = [[_dot(a, b) for b in x] for a in x]
                    elif m == n and i % 3 == 1:
                        x = [[x[min(j, k)][max(j, k)] for k in range(n)] for j in range(m)]
                else:
                    x = draw()
                p[name] = x
            yield p


def convex_phase1(ir):
    """One bounded DCP restart for affine real constraints, never an UNSAT oracle."""
    if not ir["variables"] or any(
        v["sort"] not in ("Real", "PiVec", "EuclidVec") for v in ir["variables"]
    ):
        return None
    import cvxpy as cp

    try:
        scalar, layout = exact.expand(ir)
    except exact.Unknown:
        return None
    x = {v["name"]: cp.Variable() for v in scalar["variables"]}
    slack = cp.Variable(nonneg=True)
    constraints = []

    def affine(t):
        if t["op"] == "var":
            return x[t["value"]]
        if t["op"] == "num":
            return float(t["value"])
        args = [affine(a) for a in t["args"]]
        a, b = args[0], args[-1]
        return {
            "+": lambda: a + b,
            "-": lambda: a - b,
            "neg": lambda: -a,
            "*": lambda: a * b,
            "/": lambda: a / b,
        }[t["op"]]()

    def constrain(t):
        op = t["op"]
        if op == "∧":
            for sub in t["args"]:
                constrain(sub)
            return
        if op not in ("≤", "<", "≥", ">", "="):
            raise exact.Unknown
        a, b = map(affine, t["args"])
        if op in ("≤", "<", "="):
            constraints.append(a - b <= slack)
        if op in ("≥", ">", "="):
            constraints.append(b - a <= slack)

    try:
        for h in scalar["assumptions"]:
            constrain(h)
        problem = cp.Problem(cp.Minimize(slack), constraints)
        if not problem.is_dcp():
            return None
        problem.solve(solver="CLARABEL", max_iter=200, max_threads=1)
        if problem.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
            return None

        def unpack(names):
            if isinstance(names, list):
                return [unpack(k) for k in names]
            return float(x[names].value)

        p = {k: unpack(names) for k, (_, names) in layout.items()}
        if normalized_hypothesis_residual(ir, p) < 1e-9:
            return p
    except (cp.error.SolverError, ArithmeticError, KeyError, ValueError, TypeError):
        return None
    return None


def optimize(ir, samples):
    """Continuous restarts. Recompute both residuals outside the optimizer."""
    from scipy.optimize import minimize

    keys = [
        v["name"] for v in ir["variables"] if v["sort"] in ("Real", "PiVec", "EuclidVec", "Mat")
    ]
    if not keys:
        return
    restarts = 8
    if samples and min(x.residual for x in samples) >= 1e-9:
        restarts -= 1
        candidate = convex_phase1(ir)
        if candidate is not None:
            yield candidate
    for sample in sorted(samples, key=lambda x: (x.residual, -x.margin))[:restarts]:
        x0 = list(exact._entries([sample.point[k] for k in keys]))

        def unpack(xs, sample=sample):
            it = iter(xs)

            def rebuild(x):
                return [rebuild(y) for y in x] if isinstance(x, list) else float(next(it))

            return {**sample.point, **{k: rebuild(sample.point[k]) for k in keys}}

        def objective(xs):
            p = unpack(xs)
            return 1e4 * normalized_hypothesis_residual(ir, p) - normalized_margin(ir, p)

        result = minimize(objective, x0, method="Nelder-Mead", options={"maxfev": 200})
        yield unpack(result.x)


def rationalize(point):
    def rational(x):
        if isinstance(x, list):
            return [rational(a) for a in x]
        if isinstance(x, bool):
            return str(x).lower()
        if isinstance(x, str):
            return x
        return str(Fraction(x).limit_denominator(1024))

    return {
        k: json.dumps(rational(x), separators=(",", ":")) if isinstance(x, list) else rational(x)
        for k, x in point.items()
    }


def search(ir, deadline):
    rng = random.Random(int(lean.canonical_hash(ir), 16))
    samples = []
    recourse = ir.get("quantifier_class") == "forall_exists"

    def observe(p):
        scale = point_scale(p)
        residual = normalized_hypothesis_residual(ir, p)
        margin = normalized_margin(ir, p) if residual < 1e-9 else 0.0
        interior = all(_slack(h, p) > 1e-6 * scale for h in ir["assumptions"])
        if all(map(math.isfinite, (scale, residual, margin))):
            samples.append(Sample(p, scale, residual, margin, interior))

    grid = discrete_grid(ir)
    for i, p in enumerate(points(ir, rng, grid), 1):
        observe(p)
        if i >= len(grid) and recourse and sum(x.residual < 1e-9 for x in samples) >= 64:
            break
        if time.monotonic() >= deadline:
            raise TimeoutError
    if not recourse and ir.get("quantifier_class") != "exists":
        for p in optimize(ir, samples):
            observe(p)
            if time.monotonic() >= deadline:
                raise TimeoutError
    defect = classify(samples, recourse)
    if defect == "infeasible_hypotheses":
        # Large products, unbounded integer axes and non-finite observations
        # leave holes. Missing a feasible assignment is not phase-I evidence.
        if not grid or any(v["sort"] in ("Nat", "Int") for v in ir["variables"]):
            return samples, None
        keys = tuple(grid[0])
        if len({tuple(s.point[k] for k in keys) for s in samples}) != len(grid):
            return samples, None
    return samples, defect


def falsify(spec, ir_sha256, timeout=5):
    exact._validate(spec)
    if not 0 < timeout <= 5:
        raise ValueError("invalid timeout")
    deadline = time.monotonic() + timeout
    statement = spec["lean_statement"]
    ir = lean.translate_lean_statement(statement)
    out = {
        "verdict": "inconclusive_translation_mismatch",
        "solver_backend": "numeric",
        "ir_sha256": lean.canonical_hash(ir),
        "evaluated_feasible_points": 0,
        "witness": {},
        "witness_replayed": False,
    }
    if (
        out["ir_sha256"] != ir_sha256
        or not lean.equivalent_spec(ir, spec)
        or hashlib.sha256(statement.encode()).hexdigest() != spec["lean_statement_sha256"]
    ):
        return out
    try:
        samples, defect = search(ir, deadline)
        feasible = [s for s in samples if s.residual < 1e-9]
        out["evaluated_feasible_points"] = len(feasible)
        if not defect:
            return dict(out, verdict="inconclusive_unknown")
        if not feasible:
            best = min(samples, key=lambda x: x.residual)
            out["verdict"] = "inconclusive_empty_domain"
        else:
            failures = sorted((x for x in feasible if x.margin > 1e-3), key=lambda x: -x.margin)
            best = failures[0]
            out["verdict"] = "inconclusive_unreplayed"
            if ir.IsHardPrunable():
                for sample in failures:
                    candidate = rationalize(sample.point)
                    if exact.replay_witness(ir, candidate):
                        best = sample
                        out.update(verdict="falsified", witness=candidate, witness_replayed=True)
                        break
        out["diagnostic"] = {
            "defect_class": defect,
            "normalized_margin": best.margin,
            "normalized_hypothesis_residual": best.residual,
            "point_scale": best.scale,
            "candidate_point": rationalize(best.point),
        }
    except (TimeoutError, MemoryError):
        out["verdict"] = "inconclusive_timeout"
    except (ArithmeticError, KeyError, IndexError, RecursionError, TypeError, ValueError):
        out["verdict"] = "inconclusive_unknown"
    return out


def main():
    exact.clamp_limits(5)
    raw = sys.stdin.buffer.read(exact.MAX_BYTES + 1)
    if len(raw) > exact.MAX_BYTES:
        return 2
    result = falsify(json.loads(raw), sys.argv[1])
    print(json.dumps(result, allow_nan=False, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
