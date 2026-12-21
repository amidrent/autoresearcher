"""Host-only checks against HiGHS and the released metrics wire format."""

import hashlib
import json
import math
import runpy
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest
from scipy import optimize

SCRIPT = Path(__file__).resolve().parents[2] / "scripts/ar-aro-bench.py"
BENCH = runpy.run_path(str(SCRIPT))


def test_live_metrics_replay_and_optima(tmp_path):
    normal, optimized, report = (tmp_path / name for name in ("a.json", "b.json", "diag.json"))
    for target, flags in ((normal, []), (optimized, ["-O"])):
        cmd = [sys.executable, "-B", *flags, str(SCRIPT), "--emit-table-metrics", str(target)]
        if target == normal:
            cmd.extend(["--label", "tab:aro-bench", "--report-json", str(report)])
        subprocess.run(cmd, check=True, timeout=120)
    raw = normal.read_bytes()
    m = json.loads(raw)
    assert raw == optimized.read_bytes()
    assert raw == json.dumps(m, sort_keys=True, separators=(",", ":")).encode()
    assert set(m) == {"schema_version", "producer", "producer_sha256", "tables", "scalars"}
    assert m["schema_version"] == "ar.metrics.v1" and m["producer"] == "aro-bench"
    assert m["producer_sha256"] == hashlib.sha256(SCRIPT.read_bytes()).hexdigest()
    assert m["scalars"] == []
    table, = m["tables"]
    assert table["label"] == "tab:aro-bench" and table["skip_row_keys"] == []
    assert table["header_checks"] == [
        {"col": i, "contains": name} for i, name in enumerate(BENCH["HEADERS"], 1)
    ]
    diag = json.loads(report.read_bytes())
    expected = [
        (110, 92, 97, 92, 92),
        (100, 84, 91, 84, 84),
        (179.5, 128.6944, 146, 123, 125),
        (231, 165, 193, 161, 161),
        (246.5, 180.3871, 208.5, 179, 179),
        (307, 189.3929, 243, 185.1429, 185.1429),
    ]
    cells = []
    for p, optima in zip(BENCH["INSTANCES"], expected, strict=True):
        row = diag[p.name]
        vertices = BENCH["vertices"](p.horizon, p.gamma)
        assert row["vertices"] == len(vertices)
        bounds = row["separation"]
        assert 1 < bounds["iterations"] <= len(vertices)
        assert abs(bounds["ub"] - bounds["lb"]) <= 1e-7
        # Solve the full-information extensive form without any separation cuts.
        extensive, _ = BENCH["optimize_policy"](p, "ccg", vertices)
        assert abs(extensive - row["costs"]["ccg"]) < 1e-7
        for col, val in enumerate((p.horizon, p.gamma, *optima), 2):
            cells.append({
                "row_key": p.name, "col": col, "mode": "abs",
                "expected": f"{val:.4f}", "abs_tol": "0.0005",
            })
    assert table["cells"] == cells


def test_infeasible_recourse_fails_closed():
    p = BENCH["INSTANCES"][0]
    with pytest.raises(SystemExit) as failed:
        BENCH["optimize_policy"](p, "ccg", [(1, 0)], fixed=[0, 0])
    assert failed.value.code == 2


@pytest.mark.parametrize(("policy", "solver"), [("adr", "linprog"), ("k_adapt", "milp")])
@pytest.mark.parametrize("defect", ["unsuccessful", "status", "nonfinite", "primal", "residual"])
def test_reject_uncertified_solver_results(monkeypatch, policy, solver, defect):
    solve = getattr(optimize, solver)

    def bad_result(cost, **kwargs):
        options = kwargs["options"]
        assert options["threads"] == 1 and options["presolve"] is True
        if solver == "milp":
            assert options["mip_rel_gap"] == 1e-9
        else:
            assert kwargs["method"] == "highs"
        valid = solve(cost, **kwargs)
        assert valid.success and valid.status == 0
        if defect == "primal":
            valid.x[0] = math.inf
        if defect == "residual":
            valid.x[-1] += 1  # break the terminal balance, keeping solver status OPTIMAL
        return SimpleNamespace(
            success=defect != "unsuccessful", status=1 if defect == "status" else 0,
            fun=math.nan if defect == "nonfinite" else valid.fun, x=valid.x,
        )

    monkeypatch.setattr(optimize, solver, bad_result)
    with pytest.raises(SystemExit) as failed:
        BENCH["optimize_policy"](BENCH["INSTANCES"][0], policy, [(0, 1)])
    assert failed.value.code == 2


def test_hierarchy_and_strict_separation(monkeypatch):
    costs = dict(zip(BENCH["POLICIES"], [10, 9, 9, 7, 8], strict=True))
    assert BENCH["check_dominance"](costs)
    for policy in ("ccg", "ou_aro", "adr", "k_adapt"):
        with pytest.raises(SystemExit) as failed:
            BENCH["check_dominance"]({**costs, policy: 11})
        assert failed.value.code == 2
    # A weak hierarchy alone cannot certify the benchmark.
    globals_ = BENCH["benchmark"].__globals__
    monkeypatch.setitem(globals_, "optimize_policy", lambda *_: (1, None))
    monkeypatch.setitem(globals_, "ccg", lambda *_: (1, {}))
    with pytest.raises(SystemExit) as failed:
        BENCH["benchmark"]()
    assert failed.value.code == 2
