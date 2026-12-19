"""Linux host gate: pinned dependencies, real namespaces and Lean, no skip path."""

import json
import os
import select
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import pytest

from engine.tests.test_sublemma_falsifier import spec
from engine.v6 import apollo_cascade, lean_to_falsify, sandbox, sublemma_falsifier

REPO = Path(__file__).resolve().parents[2]
LEAN = Path(os.environ.get("AR_V6_TEST_LEAN_ROOT") or REPO / "verification/lean").absolute()
LAUNCHER = "/opt/engine/v6/ar-lean-lsp-bwrap.py"
CHECKER = "/opt/sublemma_falsifier.py"
STATEMENT = "∀ (x : ℝ), x = 1 / 2 → x ≥ 1"
GOAL = "import Challenge\ntheorem result (n : Nat) : n = n := by\n  sorry\n"
ALLOWED = {
    "lean_goal",
    "lean_term_goal",
    "lean_diagnostic_messages",
    "lean_hover_info",
    "lean_file_outline",
    "lean_completions",
}
FORBIDDEN = ("lean_multi_attempt", "lean_declaration_file", "lean_run_code", "lean_build")


def domain(*, site=False, mounts=None, env=None, status=0):
    """Extend the production minimal root, never mount the checkout or user home."""
    config = sandbox.SandboxSpec(status_fd=status, lean_num_threads="2")
    args = sandbox.build_bwrap_args(config, "/usr/bin/python3")[:-2]  # before -- executable
    binds = dict(mounts or {})
    settings = {"HOME": "/tmp", **(env or {})}
    if site:
        (packages,) = Path(sys.prefix).resolve().glob("lib/python*/site-packages")
        assert sys.prefix != sys.base_prefix and packages.is_dir()
        binds["/opt/venv-site"] = packages
        settings["PYTHONPATH"] = "/opt/venv-site"
    for dest, source in binds.items():
        args.extend(["--ro-bind", str(source), dest])
    for key, value in settings.items():
        args.extend(["--setenv", key, value])
    return ["/usr/bin/bwrap", *args]


def solver_command(status=0):
    modules = {
        f"/opt/{name}": REPO / "engine/v6" / name
        for name in ("lean_to_falsify.py", "sublemma_falsifier.py")
    }
    return [
        *domain(site=True, mounts=modules, status=status),
        "--chdir", "/opt", "--", "/usr/bin/python3", "-B", "-s",
    ]


@pytest.mark.parametrize("kind,backend", [("smt2_structured", "z3"), ("sympy", "sympy")])
def test_real_counterexample_and_exact_replay(kind, backend):
    proc = subprocess.run(
        [*solver_command(), CHECKER], input=json.dumps(spec(STATEMENT, kind)),
        text=True, capture_output=True, timeout=20, check=True,
    )
    result = json.loads(proc.stdout)
    ir = lean_to_falsify.translate_lean_statement(STATEMENT)
    assert result["ir_sha256"] == lean_to_falsify.canonical_hash(ir)
    assert result["solver_backend"] == backend and result["verdict"] == "falsified"
    assert result["witness_replayed"] and result["witness"] == {"x": "1/2"}
    assert sublemma_falsifier.replay_witness(ir, result["witness"])
    assert not sublemma_falsifier.replay_witness(ir, {"x": "0"})  # premise fails


def test_solver_hard_cpu_kill():
    # Stall at the real backend entry, after main has installed both rlimits.
    # No parent-side kill or probabilistically expensive SAT instance as evidence.
    stall = """
import resource, sys, sublemma_falsifier as checker
def on_call(frame, event, arg):
    if event == 'call' and frame.f_code is checker._z3.__code__:
        assert resource.getrlimit(resource.RLIMIT_CPU) == (15, 15)
        assert resource.getrlimit(resource.RLIMIT_AS) == (2 << 30, 2 << 30)
        print('entered solver', file=sys.stderr, flush=True)
        while True: pass
sys.setprofile(on_call)
checker.main()
"""
    with tempfile.TemporaryFile() as receipt:
        fd = receipt.fileno()
        proc = subprocess.run(
            [*solver_command(fd), "-c", stall], pass_fds=(fd,), input=json.dumps(spec(STATEMENT)),
            capture_output=True, text=True, timeout=90,
        )
        receipt.seek(0)
        raw = receipt.read().decode().strip()
    start, end = json.JSONDecoder().raw_decode(raw)
    assert start["net-namespace"] and start["pid-namespace"]
    assert "entered solver" in proc.stderr and not proc.stdout
    assert json.loads(raw[end:])["exit-code"] == proc.returncode == 128 + signal.SIGKILL


def test_domain_has_no_network():
    probe = """
import errno, os, socket, sympy, z3
assert all(m.__file__.startswith('/opt/venv-site/') for m in (sympy, z3))
assert [name for _, name in socket.if_nameindex()] == ['lo']
with socket.socket(type=socket.SOCK_DGRAM) as sock:
    assert sock.connect_ex(('192.0.2.1', 9)) == errno.ENETUNREACH
print(os.readlink('/proc/self/ns/net'))
"""
    net = subprocess.check_output([*solver_command(), "-c", probe], text=True, timeout=10)
    assert net.strip() != str(Path("/proc/self/ns/net").readlink())


@pytest.mark.parametrize("open_goal", [False, True], ids=["closed", "partial"])
def test_branch_cascade(tmp_path, open_goal):
    challenge = tmp_path / "Challenge.lean"
    challenge.write_text("import Mathlib.Data.Real.Basic\n")
    solution = tmp_path / "Solution"
    solution.mkdir()
    (solution / "Support.lean").write_text("import Challenge\n")
    main = solution / "Main.lean"
    src = (
        "import Solution.Support\n/-! Local goals. -/\n"
        "example (x : ℝ) : 0 ≤ x^2 := by sorry\n"
        "example (α β : Type) (f : α → β) (a b : α) (h : a = b) : f a = f b := by sorry\n"
    )
    if open_goal:
        src += "example : False := by sorry\n"
    main.write_text(src)
    out = tmp_path / "Repaired.lean"
    result = apollo_cascade.repair_branch_file(
        main, out, challenge_path=challenge, solution_root=solution, lean_root=LEAN,
    )
    assert result["sandbox_enforced"] and result["compiled_ok"] is not open_goal, result
    assert result["partial_progress"] is open_goal
    assert (result["sorry_before"], result["sorry_after"]) == (2 + int(open_goal), int(open_goal))
    assert result["replacements"] == {"0": "positivity", "1": "grind"}
    repaired = out.read_text()
    assert repaired.index("import Mathlib.Tactic.Positivity") < repaired.index("/-!")
    assert "by grind" in repaired and "by positivity" in repaired
    assert "apollo_probe_" not in repaired
    assert ("False := by sorry" in repaired) is open_goal and main.read_text() == src


def launcher_files():
    return {
        LAUNCHER: REPO / "scripts" / Path(LAUNCHER).name,
        "/opt/engine/v6/sandbox.py": REPO / "engine/v6/sandbox.py",
    }


def screen(source):
    # No Lean executable, project or site-packages are available to this process.
    command = [*domain(mounts=launcher_files()), "--", "/usr/bin/python3", "-B", "-s", "-S"]
    return subprocess.run(
        [*command, LAUNCHER, "--screen"],
        input=json.dumps({"Solution/Main.lean": source}),
        text=True, capture_output=True, timeout=15,
    )


@pytest.mark.parametrize(
    "bad", ["#eval 1", "axiom bogus : False", "example : 1 = 1 := by native_decide"]
)
def test_before_elaboration(bad):
    result = screen(GOAL + bad + "\n")
    assert result.returncode != 0 and not result.stdout
    assert "rejected by pre-compile static screen" in result.stderr


def mcp_workspace(root):
    checked = screen(GOAL)
    assert checked.returncode == 0, checked.stderr
    assert json.loads(checked.stdout) == [
        {"file": "Solution/Main.lean", "name": "result", "lean_statement": "∀ (n : Nat), n = n"}
    ]
    (root / "Solution").mkdir()
    (root / "Solution/Main.lean").write_text(GOAL)
    (root / "Challenge.lean").write_text("def target : Prop := True\n")
    (root / "lean-toolchain").write_bytes((LEAN / "lean-toolchain").read_bytes())
    (root / "lakefile.toml").write_text(
        'name = "proofBranch"\nmoreServerArgs = ["-M", "4096", "-j", "2"]\n'
        '[[lean_lib]]\nname = "Challenge"\nroots = ["Challenge"]\nglobs = []\n'
        '[[lean_lib]]\nname = "Solution"\nroots = ["Solution"]\nglobs = []\n'
    )
    (root / "lake-manifest.json").write_text(json.dumps({
        "version": "1.2.0", "name": "proofBranch", "packages": [], "packagesDir": ".lake/packages",
        "lakeDir": ".lake", "fixedToolchain": True,
    }))
    _, toolchain = sandbox.resolve_lean_toolchain(LEAN)
    build = ".lake/build/lib/lean"
    (root / build).mkdir(parents=True)
    mounts = {"/opt/lean": toolchain, "/workspace": root}
    env = {"LEAN_PATH": f"/workspace/{build}:/opt/lean/lib/lean", "LEAN_SYSROOT": "/opt/lean"}
    compile_cmd = [
        *domain(mounts=mounts, env=env), "--bind", str(root / build), "/out",
        "--chdir", "/workspace", "--", "/opt/lean/bin/lean", "-M", "4096", "-j", "2",
        "--root=/workspace", "-o", "/out/Challenge.olean", "Challenge.lean",
    ]
    subprocess.run(compile_cmd, check=True, timeout=60)
    assert (root / build / "Challenge.olean").stat().st_size > 0
    mounts.update(launcher_files())
    env.update(
        LEAN_LSP_MAX_OPEN_FILES="1",
        LEAN_MCP_SCRATCH_SLOTS="0",
        LEAN_REPL="false",
        LEAN_MCP_DISABLED_TOOLS=",".join(FORBIDDEN),
        LEAN_LOG_LEVEL="ERROR",
    )
    return [
        *domain(site=True, mounts=mounts, env=env), "--chdir", "/workspace", "--",
        "/usr/bin/python3", "-B", "-s", LAUNCHER, "--serve", "formalizer",
    ]


def rpc(proc, method, seq=None, **params):
    msg = {"jsonrpc": "2.0", "method": method, "params": params}
    if seq is not None:
        msg["id"] = seq
    proc.stdin.write(json.dumps(msg).encode() + b"\n")
    if seq is None:
        return None
    deadline = time.monotonic() + 90
    while True:
        assert select.select([proc.stdout], [], [], max(0, deadline - time.monotonic()))[0], method
        line = proc.stdout.readline(1 << 20)
        assert line.endswith(b"\n"), f"missing or oversized response during {method}"
        reply = json.loads(line)
        if "id" not in reply and reply.get("method", "").startswith("notifications/"):
            continue
        assert reply["jsonrpc"] == "2.0" and reply["id"] == seq
        return reply["result"]


def test_real_mcp_catalog_goal_and_disabled_tools(tmp_path):
    with subprocess.Popen(
        mcp_workspace(tmp_path), stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0
    ) as proc:
        try:
            hello = rpc(
                proc, "initialize", 1, protocolVersion="2025-11-25", capabilities={},
                clientInfo={"name": "host-test", "version": "1"},
            )
            assert "tools" in hello["capabilities"]
            rpc(proc, "notifications/initialized")
            catalog = rpc(proc, "tools/list", 2)
            assert not catalog.get("nextCursor") and len(catalog["tools"]) == 6
            assert {tool["name"] for tool in catalog["tools"]} == ALLOWED
            file = {"file_path": "/workspace/Solution/Main.lean"}
            args = {**file, "line": 3, "column": 3}
            goal = rpc(proc, "tools/call", 3, name="lean_goal", arguments=args)
            assert not goal["isError"] and "n = n" in json.dumps(goal["content"]), goal
            report = rpc(proc, "tools/call", 4, name="lean_diagnostic_messages", arguments=file)
            diagnostics = report["structuredContent"]["result"]
            assert diagnostics["success"] and not diagnostics["timed_out"], diagnostics
            assert any(item["category"] == "sorry" for item in diagnostics["items"])
            for i, tool in enumerate(FORBIDDEN, 5):
                refusal = rpc(proc, "tools/call", i, name=tool, arguments={})
                assert refusal["isError"], refusal
                assert f"Unknown tool: {tool}" in refusal["content"][0]["text"]
        finally:
            proc.stdin.close()
            try:
                assert proc.wait(timeout=10) == 0
            except subprocess.TimeoutExpired:
                proc.kill()
                raise
