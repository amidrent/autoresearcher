"""Offline L1: exercise the actual scenario and policy builders without SciPy."""

import ast
import itertools
import runpy
import subprocess
import sys
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[2] / "scripts/ar-aro-bench.py"
BENCH = runpy.run_path(str(SCRIPT))


def test_vertices_are_complete_and_unique():
    expected = [(2, 1, 4), (2, 1.5, 8), (3, 1.5, 24), (3, 2, 12), (4, 1.5, 48), (4, 2, 24)]
    for i, (p, (t, gamma, count)) in enumerate(zip(BENCH["INSTANCES"], expected, strict=True), 1):
        assert (p.name, p.horizon, p.gamma) == (f"I{i}", t, gamma)
        points = BENCH["vertices"](t, gamma)
        # Independent grid filter: exactly floor(Gamma) saturated coordinates.
        grid = itertools.product((-1, -0.5, 0, 0.5, 1), repeat=t)
        vertices = {
            v for v in grid
            if sum(map(abs, v)) == gamma and sum(abs(z) == 1 for z in v) == int(gamma)
        }
        assert len(points) == len(vertices) == count
        assert set(points) == vertices


def test_adr_uses_current_observation_and_no_future_coefficients():
    model = BENCH["Model"]()
    p = BENCH["INSTANCES"][-1]
    v = (1, -1, 0.5, -0.5)  # probe every coefficient, independently of vertex support
    y, = BENCH["actions"](model, p, "adr", [v])
    for t, (row, rhs) in enumerate(model.eq):
        assert rhs == 0 and row[y[t]] == 1 and row[t] == -1
        weights = [a for col, a in row.items() if col not in (y[t], t)]
        assert weights == [-z for z in v[: t + 1]]
    assert len(model.eq) == p.horizon


def test_scenario_tree_and_information_sets():
    p = BENCH["INSTANCES"][4]
    points = BENCH["vertices"](p.horizon, p.gamma)
    for policy in ("static_ro", "ou_aro", "ccg", "k_adapt"):
        model = BENCH["Model"]()
        recourse = list(BENCH["actions"](model, p, policy, points))
        assert len(recourse) == len(points)
        if policy == "k_adapt":
            assert len(model.binary) == len(points)
            assert len(model.le) == 4 * len(points) * p.horizon
            continue
        for i, j in itertools.combinations(range(len(points)), 2):
            for t in range(p.horizon):
                same_history = points[i][: t + 1] == points[j][: t + 1]
                shared = policy == "static_ro" or (policy == "ou_aro" and same_history)
                assert (recourse[i][t] == recourse[j][t]) == shared


def test_stdlib_only_and_validation_survives_optimization(tmp_path):
    assert not any(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(SCRIPT.read_text())))
    out = tmp_path / "unavailable.json"
    for flags in ([], ["-O"]):
        cmd = [sys.executable, "-I", "-S", "-B", *flags, str(SCRIPT)]
        subprocess.run([*cmd, "--self-test"], check=True)
        missing = subprocess.run([*cmd, "--emit-table-metrics", str(out)], capture_output=True)
        assert missing.returncode == 2 and b"No module named" in missing.stderr
        assert not out.exists()
        code = f"import runpy; runpy.run_path({str(SCRIPT)!r})['vertices'](3, 4)"
        invalid = subprocess.run([*cmd[:-1], "-c", code], capture_output=True)
        assert invalid.returncode == 2 and b"uncertainty budget" in invalid.stderr
