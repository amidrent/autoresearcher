"""Frozen finite-vertex robust inventory benchmark (worst-case cost minimization).

Base capacity is committed before the horizon. Period t observes disturbance t
before dispatch. Only ADR and OU-ARO are feedback policies; K-Adapt and C&CG
have full information. No guarantee between vertices is inferred for them.
"""

import argparse
import hashlib
import itertools
import json
import math
import sys
import warnings
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Instance:
    name: str
    gamma: float
    demand: tuple
    alpha: tuple
    capacity: tuple
    recourse: tuple
    holding: tuple
    reserve: int
    budget: int

    @property
    def horizon(self):
        return len(self.demand)

    def loads(self, vertex):
        return tuple(d + a * z for d, a, z in zip(self.demand, self.alpha, vertex, strict=True))


INSTANCES = (
    Instance("I1", 1.0, (6, 8), (3, 2), (6, 8), (3, 4), (1, 2), 1, 9),
    Instance("I2", 1.5, (7, 6), (2, 4), (7, 5), (2, 3), (2, 1), 2, 8),
    Instance("I3", 1.5, (6, 8, 7), (4, 2, 3), (5, 8, 7), (3, 2, 4), (2, 1, 3), 1, 13),
    Instance("I4", 2.0, (8, 5, 7), (3, 4, 2), (8, 6, 9), (4, 3, 2), (1, 3, 2), 2, 12),
    Instance(
        "I5", 1.5, (7, 5, 8, 6), (3, 4, 2, 3), (7, 9, 6, 8), (2, 4, 3, 5), (2, 1, 3, 2), 2, 17
    ),
    Instance(
        "I6", 2.0, (6, 9, 5, 7), (4, 2, 3, 4), (9, 6, 8, 7), (3, 4, 2, 3), (1, 3, 2, 4), 1, 16
    ),
)
COUNTS = (4, 8, 24, 12, 48, 24)
POLICIES = ("static_ro", "adr", "k_adapt", "ccg", "ou_aro")
HEADERS = ("Instance", "T", "Gamma", "Static RO", "ADR", "K-Adapt", "C&CG", "OU-ARO")
LABEL = "tab:aro-bench"
TOL = 1e-7


def require(condition, message):
    if not condition:
        print(f"aro-bench: {message}", file=sys.stderr)
        raise SystemExit(2)


def vertices(horizon, gamma):
    require(0 < gamma <= horizon, "invalid uncertainty budget")
    k = math.floor(gamma)
    fraction = gamma - k
    points = []
    for full in itertools.combinations(range(horizon), k):
        residual = [i for i in range(horizon) if i not in full] if fraction else [None]
        for partial in residual:
            for signs in itertools.product((-1, 1), repeat=k + int(bool(fraction))):
                v = [0] * horizon
                for i, sign in zip(full, signs[:k], strict=True):
                    v[i] = sign
                if partial is not None:
                    v[partial] = fraction * signs[-1]
                points.append(tuple(v))
    return tuple(points)


def observed(t):
    # Lower triangular W, including W[t,t].
    return range(t + 1)


def self_test():
    for p, count in zip(INSTANCES, COUNTS, strict=True):
        points = vertices(p.horizon, p.gamma)
        require(len(points) == len(set(points)) == count, "incomplete vertex set")
        for v in points:
            require(sum(map(abs, v)) == p.gamma and max(map(abs, v)) == 1, "invalid vertex")
        for t in range(p.horizon):
            require(max(observed(t)) == t, "incorrect observation timing")
            require(p.capacity[t] > p.recourse[t] > 0 and p.holding[t] > 0, "invalid costs")


class Model:
    """Columns are integer indices; each constraint is a sparse row and RHS."""

    def __init__(self):
        self.cost = []
        self.lower = []
        self.upper = []
        self.binary = []
        self.eq = []
        self.le = []

    def var(self, lower=0, upper=math.inf, cost=0):
        self.lower.append(lower)
        self.upper.append(upper)
        self.cost.append(cost)
        return len(self.cost) - 1

    def solve(self):
        # Only the numerical entrypoint needs the host scientific environment.
        import numpy as np
        from scipy import optimize

        def matrix(rows):
            a = np.zeros((len(rows), len(self.cost)))
            for i, (row, _) in enumerate(rows):
                for j, value in row.items():
                    a[i, j] = value
            return a, np.array([rhs for _, rhs in rows])

        a, b = matrix(self.le)
        e, f = matrix(self.eq)
        options = {"threads": 1, "presolve": True}
        with warnings.catch_warnings():
            # SciPy forwards the native HiGHS thread/tolerance options verbatim.
            warnings.filterwarnings("ignore", message="Unrecognized options detected.*")
            if self.binary:
                integrality = np.zeros(len(self.cost), dtype=int)
                integrality[self.binary] = 1
                options.update(mip_rel_gap=1e-9, mip_abs_gap=0.0, mip_feasibility_tolerance=1e-9)
                res = optimize.milp(
                    self.cost, integrality=integrality, options=options,
                    bounds=optimize.Bounds(self.lower, self.upper),
                    constraints=[optimize.LinearConstraint(a, -np.inf, b),
                                 optimize.LinearConstraint(e, f, f)],
                )
            else:
                res = optimize.linprog(
                    self.cost, A_ub=a, b_ub=b, A_eq=e, b_eq=f, method="highs",
                    bounds=list(zip(self.lower, self.upper, strict=True)), options=options,
                )
        require(res.success and res.status == 0, "HiGHS did not return OPTIMAL")
        value, x = float(res.fun), np.asarray(res.x, dtype=float)
        require(math.isfinite(value) and np.isfinite(x).all(), "non-finite solution")
        require(x.shape == (len(self.cost),), "incomplete solution")
        integers = x[self.binary]
        residuals = (
            (a @ x - b).max(),
            np.abs(e @ x - f).max(),
            (self.lower - x).max(),
            (x - self.upper).max(),
            np.abs(integers - np.rint(integers)).max(initial=0),
            abs(self.cost @ x - value),
        )
        require(all(r < TOL for r in residuals), "primal residual exceeds tolerance")
        return value, x


def trajectory(model, periods):
    return [model.var(0, 8) for _ in periods]


def affine(model, periods, points):
    base = trajectory(model, periods)
    weights = [[model.var(-math.inf) for _ in observed(t)] for t in periods]
    for v in points:
        y = trajectory(model, periods)
        for t in periods:
            row = {weights[t][k]: -v[k] for k in observed(t)}
            model.eq.append(({**row, y[t]: 1, base[t]: -1}, 0))
        yield y


def contingencies(model, periods, points):
    # Full-information K=2: one binary chooses an entire trajectory. M=8
    # is the exact diameter of each dispatch interval, not a cost estimate.
    first, second = trajectory(model, periods), trajectory(model, periods)
    for i, _ in enumerate(points):
        z = model.var(0, int(i != 0))  # fix the first assignment by symmetry
        model.binary.append(z)
        y = trajectory(model, periods)
        for t in periods:
            for sign in (-1, 1):
                model.le.append(({y[t]: sign, first[t]: -sign, z: -8}, 0))
                model.le.append(({y[t]: sign, second[t]: -sign, z: 8}, 8))
        yield y


def causal(model, periods, points):
    # One LP column per observed history enforces non-anticipativity by identity.
    nodes = {}
    for v in points:
        y = []
        for t in periods:
            history = v[: t + 1]
            if history not in nodes:
                nodes[history] = model.var(0, 8)
            y.append(nodes[history])
        yield y


def actions(model, p, policy, points):
    """One recourse vector per vertex, sharing exactly the allowed decisions."""
    periods = range(p.horizon)
    if policy == "static_ro":
        return itertools.repeat(trajectory(model, periods), len(points))
    if policy == "ccg":
        return (trajectory(model, periods) for _ in points)
    require(policy in POLICIES, "unknown policy")
    factory = {"adr": affine, "k_adapt": contingencies, "ou_aro": causal}
    return factory[policy](model, periods, points)


def optimize_policy(p, policy, points, *, fixed=None, floors=()):
    model = Model()
    x = [model.var(0, 10, c) for c in p.capacity]
    if fixed is not None:
        for col, value in zip(x, fixed, strict=True):
            model.eq.append(({col: 1}, value))
    for t, floor in enumerate(floors):
        model.le.append(({col: -1 for col in x[: t + 1]}, -floor))
    worst = model.var(cost=1)
    for v, y in zip(points, actions(model, p, policy, points), strict=True):
        model.le.append(({col: 1 for col in y}, p.budget))
        cost = {worst: -1}
        state = None  # initial stock is zero
        for t, load in enumerate(p.loads(v)):
            stock = model.var(p.reserve if t == p.horizon - 1 else 0)
            balance = {stock: 1, x[t]: -1, y[t]: -1}
            if state is not None:
                balance[state] = -1
            model.eq.append((balance, -load))
            state = stock
            cost[y[t]], cost[stock] = p.recourse[t], p.holding[t]
        model.le.append((cost, 0))
    value, solution = model.solve()
    return value, solution[x]


def ccg(p, points):
    # Exact feasibility projection: front-loading the budget simultaneously
    # maximizes every prefix supply. Thus every separation LP is feasible, even
    # before the master contains the worst cost scenario.
    floors = []
    for n in range(1, p.horizon + 1):
        peak = max(sum(p.loads(v)[:n]) for v in points)
        reserve = p.reserve if n == p.horizon else 0
        floors.append(peak + reserve - min(8 * n, p.budget))
    active = [points[0]]
    while True:
        lower, x = optimize_policy(p, "ccg", active, floors=floors)
        upper, worst = max((optimize_policy(p, "ccg", [v], fixed=x)[0], v) for v in points)
        require(upper >= lower - TOL, "inverted C&CG bounds")
        if upper - lower <= TOL:
            return lower, {"lb": lower, "ub": upper, "iterations": len(active)}
        require(worst not in active, "C&CG separation stalled")
        active.append(worst)


def check_dominance(values):
    require(all(math.isfinite(values[k]) for k in POLICIES), "non-finite cost")
    hierarchy = (
        ("ccg", "ou_aro"), ("ou_aro", "adr"), ("adr", "static_ro"), ("k_adapt", "static_ro")
    )
    for better, worse in hierarchy:
        require(values[better] <= values[worse] + 1e-6, f"{better} exceeds {worse}")
    causal_cost = values["ou_aro"]
    return values["static_ro"] - causal_cost > 0.10 and values["adr"] - causal_cost > 0.01


def benchmark():
    report = {}
    cells = []
    strict_gain = False
    for p in INSTANCES:
        points = vertices(p.horizon, p.gamma)
        values = {k: optimize_policy(p, k, points)[0] for k in POLICIES if k != "ccg"}
        values["ccg"], bounds = ccg(p, points)
        strict_gain |= check_dominance(values)
        report[p.name] = {"vertices": len(points), "costs": values, "separation": bounds}
        row = (p.horizon, p.gamma, *(values[k] for k in POLICIES))
        for col, value in enumerate(row, 2):
            cells.append({
                "row_key": p.name, "col": col, "expected": f"{value:.4f}",
                "mode": "abs", "abs_tol": "0.0005",
            })
    require(strict_gain, "no strict causal recourse gain")
    headers = [{"col": i, "contains": name} for i, name in enumerate(HEADERS, 1)]
    table = {"label": LABEL, "header_checks": headers, "skip_row_keys": [], "cells": cells}
    metrics = {
        "schema_version": "ar.metrics.v1",
        "producer": "aro-bench",
        "producer_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "tables": [table],
        "scalars": [],
    }
    return metrics, report


def emit(path, data):
    raw = json.dumps(data, sort_keys=True, separators=(",", ":"), allow_nan=False)
    path.write_text(raw, encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--self-test", action="store_true")
    mode.add_argument("--emit-table-metrics", type=Path)
    parser.add_argument("--label", choices=[LABEL], default=LABEL)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    self_test()
    if args.self_test:
        print("aro-bench: self-test passed")
        return
    metrics, report = benchmark()
    if args.report_json:
        emit(args.report_json, report)
    emit(args.emit_table_metrics, metrics)


if __name__ == "__main__":
    try:
        main()
    except (ImportError, OSError, ValueError, RuntimeError) as error:
        print(f"aro-bench: {error}", file=sys.stderr)
        raise SystemExit(2) from error
