"""Linux host gate: pinned dependencies, real namespaces and Lean, no skip path."""

import json
import os
import runpy
import select
import signal
import subprocess
import sys
import tempfile
import time
import unicodedata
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


def solver_command(status=0, *, prlimit=False):
    modules = {
        f"/opt/{name}": REPO / "engine/v6" / name
        for name in ("lean_to_falsify.py", "sublemma_falsifier.py")
    }
    return [
        *domain(site=True, mounts=modules, status=status),
        "--chdir", "/opt", "--",
        *(["/usr/bin/prlimit", "--cpu=6:6", "--as=2147483648:2147483648", "--"] if prlimit else []),
        "/usr/bin/python3", "-B", "-s",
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
    direct = """
import resource, sublemma_falsifier as checker
assert checker.MAX_SECONDS == 5
cpu, mem = resource.RLIMIT_CPU, resource.RLIMIT_AS
hard = [resource.getrlimit(which)[1] for which in (cpu, mem)]
checker.clamp_limits(checker.MAX_SECONDS)
assert resource.getrlimit(cpu) == (5, hard[0])
assert resource.getrlimit(mem) == (2 << 30, hard[1])
"""
    subprocess.run([*solver_command(), "-c", direct], timeout=10, check=True)
    # Stall at the real backend entry, after main has installed both rlimits.
    # No parent-side kill or probabilistically expensive SAT instance as evidence.
    stall = """
import resource, signal, sys, sublemma_falsifier as checker
# Survive the soft warning so only the inherited hard limit ends this process.
signal.signal(signal.SIGXCPU, signal.SIG_IGN)
def on_call(frame, event, arg):
    if event == 'call' and frame.f_code is checker._z3.__code__:
        assert resource.getrlimit(resource.RLIMIT_CPU) == (5, 6)
        assert resource.getrlimit(resource.RLIMIT_AS) == (2 << 30, 2 << 30)
        print('entered solver', file=sys.stderr, flush=True)
        while True: pass
sys.setprofile(on_call)
checker.main()
"""
    with tempfile.TemporaryFile() as receipt:
        fd = receipt.fileno()
        proc = subprocess.run(
            [*solver_command(fd, prlimit=True), "-c", stall], pass_fds=(fd,), input=json.dumps(spec(STATEMENT)),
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


NODE_BIN = "/usr/bin/node"
PROOF_RUNNER = runpy.run_path(str(REPO / "scripts/ar-proof-runner.py"))
NODE_DRIVER = r'''import {pathToFileURL} from "node:url";
const [, , mode, adapterPath] = process.argv;
const chunks = [];
for await (const chunk of process.stdin) chunks.push(chunk);
const input = JSON.parse(Buffer.concat(chunks).toString("utf8"));
const mod = await import(pathToFileURL(adapterPath).href);
if (mode === "format") {
  process.stdout.write(JSON.stringify(input.map(item => mod.formatReply(item))));
} else if (mode === "render") {
  const out = input.map(item => {
    const component = mod.renderResult(item.result, item.options, item.theme, item.context);
    if (!component || typeof component.render !== "function" || typeof component.invalidate !== "function") {
      throw new Error("renderResult did not return a Component");
    }
    const lines = component.render(item.width);
    component.invalidate();
    const widths = lines.map(line => mod.visibleWidth(line));
    return {lines, widths};
  });
  process.stdout.write(JSON.stringify(out));
} else {
  throw new Error("unknown mode");
}
'''


def node_eval(tmp_path, mode, payload):
    assert Path(NODE_BIN).is_file(), "host /usr/bin/node is required"
    adapter = tmp_path / "ar-tools.mjs"
    adapter.write_text(PROOF_RUNNER["TOOL_ADAPTER"], encoding="utf-8")
    driver = tmp_path / "driver.mjs"
    driver.write_text(NODE_DRIVER, encoding="utf-8")
    proc = subprocess.run(
        [NODE_BIN, str(driver), mode, str(adapter)],
        input=json.dumps(payload), text=True, encoding="utf-8",
        capture_output=True, timeout=30,
    )
    assert proc.returncode == 0, proc.stderr
    return json.loads(proc.stdout)


def _is_zero_width(ch):
    cp = ord(ch)
    if cp in (0, 0x200b, 0x200c, 0x200d, 0xfeff):
        return True
    if cp < 32 or 0x7f <= cp < 0xa0:
        return True
    if (0x300 <= cp <= 0x36f or 0x1ab0 <= cp <= 0x1aff or 0x1dc0 <= cp <= 0x1dff
            or 0x20d0 <= cp <= 0x20ff or 0xfe00 <= cp <= 0xfe0f or 0xfe20 <= cp <= 0xfe2f
            or 0xe0100 <= cp <= 0xe01ef):
        return True
    return unicodedata.category(ch).startswith("M")


def _char_width(ch):
    cp = ord(ch)
    if _is_zero_width(ch):
        return 0
    if unicodedata.east_asian_width(ch) in ("W", "F"):
        return 2
    # Emoji-presentation symbols whose East_Asian_Width is Neutral.
    if (0x1f1e6 <= cp <= 0x1f1ff or 0x1f200 <= cp <= 0x1f251
            or 0x1f300 <= cp <= 0x1faff):
        return 2
    return 1


def display_width(text):
    width = 0
    cluster = ""

    def flush(part):
        nonlocal width
        if not part:
            return
        base_width = _char_width(part[0])
        if base_width == 1 and "\ufe0f" in part:
            width += 2
        else:
            width += base_width

    for ch in text:
        if cluster and _is_zero_width(ch):
            cluster += ch
        else:
            flush(cluster)
            cluster = ch
    flush(cluster)
    return width


def test_node_tool_adapter_format_reply(tmp_path):
    cases = [
        {
            "content": [{"type": "text", "text": '{"b":2,"a":1}'}],
            "structuredContent": {"a": 1, "b": 2},
        },
        {
            "content": [{"type": "text", "text": '{"a":1,"b":2}'}],
            "structuredContent": {"b": 2, "a": 1},
        },
        {
            "content": [{"type": "text", "text": "plain output"}],
            "structuredContent": None,
        },
        {
            "content": [{"type": "text", "text": "error: bad proof"}],
            "structuredContent": {"code": "E1"},
            "isError": True,
        },
        {
            "content": [
                {"type": "text", "text": ' {"a": 1} '},
                {"type": "text", "text": "diagnostic: line 3"},
                {"type": "image", "data": "AAAA", "mimeType": "image/png"},
            ],
            "structuredContent": {"a": 1},
        },
        {
            "content": [{"type": "text", "text": "[1,2]"}],
            "structuredContent": [1, 2],
        },
        {
            "content": [],
            "structuredContent": {"x": 1},
            "isError": True,
        },
        {
            "content": [],
            "structuredContent": None,
        },
        {
            "content": [
                {"type": "text", "text": '{"a":{"y":2,"x":1}}'},
                {"type": "text", "text": '{"a":{"x":1,"y":2}}'},
                {"type": "text", "text": "kept diagnostic"},
                {"type": "text", "text": '{"a":{"y":2,"x":1}}'},
            ],
            "structuredContent": {"a": {"x": 1, "y": 2}},
        },
        {
            "content": [
                {"type": "text", "text": '{"k":[1,{"b":2,"a":1}]}'},
                {"type": "image", "data": "BBBB", "mimeType": "image/png"},
                {"type": "text", "text": '{"k":[1,{"a":1,"b":2}]}'},
            ],
            "structuredContent": {"k": [1, {"a": 1, "b": 2}]},
        },
    ]
    results = node_eval(tmp_path, "format", cases)
    assert all("fullText" not in item["details"] for item in results)
    assert results[0] == {
        "content": [{"type": "text", "text": '{"a":1,"b":2}'}],
        "details": {"structured": {"a": 1, "b": 2}, "isError": False},
    }
    assert results[1]["content"] == [{"type": "text", "text": '{"b":2,"a":1}'}]
    assert results[1]["details"] == {"structured": {"b": 2, "a": 1}, "isError": False}
    assert results[2] == {
        "content": [{"type": "text", "text": "plain output"}],
        "details": {"structured": None, "isError": False},
    }
    assert results[3] == {
        "content": [{"type": "text", "text": "error: bad proof"}],
        "details": {"structured": {"code": "E1"}, "isError": True},
    }
    assert results[4]["content"] == [
        {"type": "text", "text": '{"a":1}'},
        {"type": "text", "text": "diagnostic: line 3"},
        {"type": "image", "data": "AAAA", "mimeType": "image/png"},
    ]
    assert results[4]["details"] == {"structured": {"a": 1}, "isError": False}
    assert results[5] == {
        "content": [{"type": "text", "text": "[1,2]"}],
        "details": {"structured": None, "isError": False},
    }
    assert results[6] == {
        "content": [{"type": "text", "text": '{"x":1}'}],
        "details": {"structured": {"x": 1}, "isError": True},
    }
    assert json.loads(results[7]["content"][0]["text"]) == {"content": [], "structuredContent": None}
    assert results[7]["details"] == {"structured": None, "isError": False}
    assert results[8] == {
        "content": [
            {"type": "text", "text": '{"a":{"x":1,"y":2}}'},
            {"type": "text", "text": "kept diagnostic"},
        ],
        "details": {"structured": {"a": {"x": 1, "y": 2}}, "isError": False},
    }
    assert results[9] == {
        "content": [
            {"type": "text", "text": '{"k":[1,{"a":1,"b":2}]}'},
            {"type": "image", "data": "BBBB", "mimeType": "image/png"},
        ],
        "details": {"structured": {"k": [1, {"a": 1, "b": 2}]}, "isError": False},
    }


def test_node_tool_adapter_render_result(tmp_path):
    ansi_text = "\x1b[31mred\x1b[0m \x1b]0;title\x07 ok\x00\x07\x08\x0b\x7f\x1b[32mgreen\x1b[0m"
    cases = [
        {"name": "collapsed-explicit", "result": {"content": [{"type": "text", "text": "line one\nline two\nline three"}], "details": {"structured": {"a": 1}}}, "options": {"expanded": False}, "width": 24},
        {"name": "collapsed-default", "result": {"content": [{"type": "text", "text": "compact summary"}], "details": {}}, "options": {}, "width": 24},
        {"name": "expanded-wrap", "result": {"content": [{"type": "text", "text": "word " * 30}], "details": None}, "options": {"expanded": True}, "width": 12},
        {"name": "lean-unicode", "result": {"content": [{"type": "text", "text": "∀∃→ℝℕ≤≥ λ α β π theorem proof"}], "details": {}}, "options": {"expanded": True}, "width": 12},
        {"name": "cyrillic", "result": {"content": [{"type": "text", "text": "Привет мир доказательство теорем"}], "details": {}}, "options": {"expanded": True}, "width": 12},
        {"name": "wide-cjk-emoji", "result": {"content": [{"type": "text", "text": "汉😀a" * 10}], "details": {}}, "options": {"expanded": True}, "width": 12},
        {"name": "combining", "result": {"content": [{"type": "text", "text": "e\u0301" * 20}], "details": {}}, "options": {"expanded": True}, "width": 12},
        {"name": "ansi-controls", "result": {"content": [{"type": "text", "text": ansi_text}], "details": {}}, "options": {"expanded": True}, "width": 24},
        {"name": "null-details", "result": {"content": [], "details": None}, "options": {"expanded": True}, "width": 12},
        {"name": "null-result", "result": None, "options": {"expanded": False}, "width": 12},
        {"name": "narrow-one", "result": {"content": [{"type": "text", "text": "汉😀a"}], "details": {}}, "options": {"expanded": True}, "width": 1},
        {"name": "collapsed-wide", "result": {"content": [{"type": "text", "text": "汉😀 a long summary ∀∃"}], "details": {}}, "options": {"expanded": False}, "width": 12},
        {"name": "mahjong-wrap", "result": {"content": [{"type": "text", "text": "12345678901\U0001f004"}], "details": {}}, "options": {"expanded": True}, "width": 12},
        {"name": "mahjong-exact", "result": {"content": [{"type": "text", "text": "12345678901\U0001f004"}], "details": {}}, "options": {"expanded": True}, "width": 13},
        {"name": "emoji-presentation-wrap", "result": {"content": [{"type": "text", "text": "\u2764\ufe0fa\U0001f234b\u2764\ufe0f"}], "details": {}}, "options": {"expanded": True}, "width": 2},
        {"name": "emoji-presentation-exact", "result": {"content": [{"type": "text", "text": "\u2764\ufe0fa\U0001f234b\u2764\ufe0f"}], "details": {}}, "options": {"expanded": True}, "width": 20},
        {"name": "regional-flag", "result": {"content": [{"type": "text", "text": "\U0001f1fa\U0001f1f8"}], "details": {}}, "options": {"expanded": True}, "width": 20},
        {"name": "c1-osc", "result": {"content": [{"type": "text", "text": "\u009d0;title\u009cok"}], "details": {}}, "options": {"expanded": True}, "width": 24},
        {"name": "c1-csi", "result": {"content": [{"type": "text", "text": "\u009b31mred\u009b0m"}], "details": {}}, "options": {"expanded": True}, "width": 24},
        {"name": "line-cap", "result": {"content": [{"type": "text", "text": "0123456789" * 30}], "details": {}}, "options": {"expanded": True}, "width": 4},
        {"name": "heart-truncate", "result": {"content": [{"type": "text", "text": "a\u2764\ufe0fb"}], "details": {}}, "options": {"expanded": False}, "width": 2},
        {"name": "heart-truncate-fit", "result": {"content": [{"type": "text", "text": "a\u2764\ufe0fb"}], "details": {}}, "options": {"expanded": False}, "width": 3},
    ]
    rendered = node_eval(tmp_path, "render", cases)
    for case, item in zip(cases, rendered):
        lines = item["lines"]
        limit = max(1, case["width"])
        assert isinstance(lines, list) and all(isinstance(line, str) for line in lines), case["name"]
        assert all(display_width(line) <= limit for line in lines), (case["name"], lines)
        assert item["widths"] == [display_width(line) for line in lines], (case["name"], lines)
        if case["options"].get("expanded") is True:
            assert 0 < len(lines) <= 40, case["name"]
        else:
            assert len(lines) == 1 and "\n" not in lines[0], case["name"]
    assert len(rendered[2]["lines"]) > 1
    assert "".join(rendered[3]["lines"]) == "∀∃→ℝℕ≤≥ λ α β π theorem proof"
    assert "".join(rendered[4]["lines"]) == "Привет мир доказательство теорем"
    assert "".join(rendered[5]["lines"]) == "汉😀a" * 10
    assert "".join(rendered[6]["lines"]) == "e\u0301" * 20
    ansi_joined = "".join(rendered[7]["lines"])
    assert "red" in ansi_joined and "green" in ansi_joined and "ok" in ansi_joined
    assert "[31m" not in ansi_joined and "title" not in ansi_joined
    assert all(not (ord(ch) < 32 or ord(ch) == 127) for ch in ansi_joined)
    assert len(rendered[11]["lines"]) == 1
    assert display_width(rendered[11]["lines"][0]) <= 12
    # Independent golden width oracle coverage (wide emoji + FE0F presentation).
    assert display_width("12345678901\U0001f004") == 13
    assert display_width("\U0001f004") == 2
    assert display_width("\U0001f234") == 2
    assert display_width("\u2764\ufe0f") == 2
    assert display_width("\u2764") == 1
    assert display_width("\U0001f1fa\U0001f1f8") == 4
    assert display_width("e\u0301") == 1
    mahjong_lines = rendered[12]["lines"]
    assert mahjong_lines == ["12345678901", "\U0001f004"]
    assert "".join(mahjong_lines) == "12345678901\U0001f004"
    assert all(display_width(line) <= 12 for line in mahjong_lines)
    assert rendered[12]["widths"] == [11, 2]
    assert rendered[13]["lines"] == ["12345678901\U0001f004"]
    assert rendered[13]["widths"] == [13]
    emoji_lines = rendered[14]["lines"]
    assert emoji_lines == ["\u2764\ufe0f", "a", "\U0001f234", "b", "\u2764\ufe0f"]
    assert "".join(emoji_lines) == "\u2764\ufe0fa\U0001f234b\u2764\ufe0f"
    assert all(display_width(line) <= 2 for line in emoji_lines)
    assert not any(line.startswith("\ufe0f") for line in emoji_lines)
    assert all("\ufe0f" not in line or line.index("\ufe0f") > 0 for line in emoji_lines)
    assert rendered[15]["lines"] == ["\u2764\ufe0fa\U0001f234b\u2764\ufe0f"]
    assert rendered[15]["widths"] == [8]
    assert rendered[16]["lines"] == ["\U0001f1fa\U0001f1f8"]
    assert rendered[16]["widths"] == [4]
    # C1 8-bit OSC/CSI stripping.
    assert rendered[17]["lines"] == ["ok"]
    assert rendered[17]["widths"] == [2]
    assert rendered[18]["lines"] == ["red"]
    assert rendered[18]["widths"] == [3]
    # Expanded preview line cap (> 40 wrapped lines collapses to exactly 40).
    assert len(rendered[19]["lines"]) == 40
    assert all(display_width(line) <= 4 for line in rendered[19]["lines"])
    # Truncation never splits a base away from its variation selector or marks.
    assert rendered[20]["lines"] == ["a"]
    assert rendered[21]["lines"] == ["a\u2764\ufe0f"]
