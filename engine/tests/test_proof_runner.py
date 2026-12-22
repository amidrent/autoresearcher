"""Offline transport contract: no real credentials, Pi processes or Herdr tabs."""

import base64
import io
import json
import os
from pathlib import Path
import re
import runpy
import socket
import stat
import sys
import unittest
from types import SimpleNamespace

import pytest


RUN = runpy.run_path(str(Path(__file__).resolve().parents[2] / "scripts/ar-proof-runner.py"))
GLOBALS = RUN["main"].__globals__


def config(root, role="formalizer", family="openai"):
    return SimpleNamespace(role=role, family=family, model=RUN["MODELS"][family], trust_dir=str(root / "trust"),
                           hc_bin="/bin/hc", hc_space_bin="/bin/hc-space", bwrap_bin="/bin/bwrap")


def wire(root, args):
    rw = {"formalizer": "04_proof/.branches/b01/Solution", "simplify-editor": "04_proof/.simplify_work/Solution"}
    return dict(schema_version="ar.proof_runner_req.v1", controller_tab_id="proof-turn-1", run_id="demo",
                role=args.role, family=args.family, model=args.model, task="Inspect the goal.",
                evidence_files={"Challenge.lean": base64.b64encode(b"def goal : Prop := True").decode()},
                rw_dir=str(root / rw[args.role]) if args.role in rw else "",
                tool_socket=str(root / "tools/ar-tools.sock") if args.role not in {"strategist", "critic"} else "", timeout_sec=60)


def stage(root, args):
    return RUN["request"](json.dumps(wire(root, args)).encode(), args)


class ProofRouteContract(unittest.TestCase):
    """Keep the CLI smoke check runnable with unittest discovery as well as pytest."""

    def test_closed_role_and_model_matrix(self):
        models = {"openai": "gpt-6.3-astra", "google": "gemini-4-neon", "deepseek": "deepseek-v4.1-flash"}
        self.assertEqual(RUN["MODELS"], models)
        self.assertEqual(RUN["RO"], {"critic", "strategist", "simplify-finder"})
        self.assertEqual(RUN["RW"], {"formalizer", "simplify-editor"})
        root = Path("/fixture")
        for family, model in models.items():
            for role in RUN["RO"] | RUN["RW"]:
                with self.subTest(role=role, family=family):
                    args = config(root, role, family)
                    self.assertEqual(stage(root, args)["model"], model)
                    changed = dict(wire(root, args), model="unapproved")
                    with self.assertRaises(ValueError):
                        RUN["request"](json.dumps(changed).encode(), args)

    def test_critic_rejects_tool_socket(self):
        root = Path("/fixture")
        args = config(root, "critic", "deepseek")
        req = dict(wire(root, args), tool_socket=str(root / "ar-tools.sock"))
        with self.assertRaises(ValueError):
            RUN["request"](json.dumps(req).encode(), args)


@pytest.fixture
def turn(tmp_path):
    args = config(tmp_path)
    req = stage(tmp_path, args)
    rw = Path(req["rw_dir"])
    rw.mkdir(parents=True, mode=0o700)
    (rw / "Main.lean").write_text("theorem goal : True := by trivial\n")
    sock = Path(req["tool_socket"])
    sock.parent.mkdir(mode=0o700)
    with socket.socket(socket.AF_UNIX) as listener:
        listener.bind(str(sock))
        os.chmod(sock, 0o600)
        yield args, req, rw, sock


def test_three_proof_routes_but_six_trust_keys(tmp_path, monkeypatch):
    trust = tmp_path / "trust"
    trust.mkdir(mode=0o700)
    keys = trust / "keys"
    keys.mkdir(mode=0o700)
    assert set(RUN["MODELS"]) == {"google", "openai", "deepseek"}
    expected = {role + ".ed25519" for role in ("owner", "sweep", "redteam-google", "redteam-openai",
                                              "redteam-anthropic", "redteam-deepseek")}
    assert set(RUN["KEYS"]) == expected
    for name in expected:
        path = keys / name
        path.write_bytes(base64.b64encode(os.urandom(64)) + b"\n")
        path.chmod(0o600)
    argv = ["proof", "--hc-space-bin", "/bin/false", "--hc-bin", "/bin/false", "--bwrap-bin", "/bin/false",
            "--trust-dir", str(trust), "--role", "strategist", "--family", "google", "--model", "gemini-4-neon"]
    monkeypatch.setattr(sys, "argv", argv)
    assert RUN["configuration"]().family == "google"
    new = keys / "redteam-deepseek.ed25519"
    new.rename(tmp_path / "missing")
    with pytest.raises(ValueError):
        RUN["configuration"]()
    new.symlink_to(tmp_path / "missing")
    with pytest.raises(ValueError):
        RUN["configuration"]()
    new.unlink()
    (tmp_path / "missing").rename(new)
    (keys / "extra").touch()
    with pytest.raises(ValueError):
        RUN["configuration"]()
    (keys / "extra").unlink()
    argv[-3:] = ["deepseek", "--model", "deepseek-v4.1-flash"]
    assert RUN["configuration"]().family == "deepseek"
    argv[-1] = "unapproved"
    with pytest.raises(ValueError):
        RUN["configuration"]()


@pytest.mark.parametrize("family", sorted(RUN["MODELS"]))
def test_critic_evidence_and_isolation(tmp_path, family):
    args = config(tmp_path, "critic", family)
    raw = wire(tmp_path, args)
    allowed = ("04_proof/candidate_blueprint.json", "04_proof/critic_reviews/1_l01_r0.json",
               "04_proof/critic_reviews/12_l99_r1.json")
    raw["evidence_files"] = dict.fromkeys(allowed, "e30=")
    assert RUN["request"](json.dumps(raw).encode(), args)["evidence_files"] == dict.fromkeys(allowed, b"{}")
    for key, path in (("tool_socket", "ar-tools.sock"), ("rw_dir", "Solution")):
        with pytest.raises(ValueError):
            RUN["request"](json.dumps({**raw, key: str(tmp_path / path)}).encode(), args)
    for bad in ("1_l01_r2.json", "1_b01_r0.json", "1_l1_r0.json", "../1_l01_r0.json", "1_l01_r0.json.bak"):
        raw["evidence_files"] = {"04_proof/critic_reviews/" + bad: "e30="}
        with pytest.raises(ValueError):
            RUN["request"](json.dumps(raw).encode(), args)


@pytest.mark.parametrize("name", ["04_proof/falsify_warnings.jsonl", "04_proof/falsify_log.jsonl",
                                   "04_proof/guard_state.json", "04_proof/run_meta.json"])
def test_request_accepts_advisory_warnings_and_known_evidence(tmp_path, name):
    args = config(tmp_path)
    raw = wire(tmp_path, args)
    raw["evidence_files"] = {name: base64.b64encode(b'{"schema_version":"ar.falsify_warning.v1"}\n').decode()}
    req = RUN["request"](json.dumps(raw).encode(), args)
    assert set(req["evidence_files"]) == {name}


def test_request_still_rejects_unknown_evidence_filename(tmp_path):
    args = config(tmp_path)
    raw = wire(tmp_path, args)
    for name in ("04_proof/unknown.jsonl", "04_proof/falsify_warnings.jsonl.bak", "04_proof/../falsify_warnings.jsonl"):
        raw["evidence_files"] = {name: base64.b64encode(b"{}").decode()}
        with pytest.raises(ValueError):
            RUN["request"](json.dumps(raw).encode(), args)


def test_strategist_prompt_allows_only_controller_mediated_lookups():
    prompt = RUN["prompt"]("strategist", "nonce")
    assert "Never delegate, contact external services directly, or disclose private material" in prompt
    assert ("returning public controller-mediated midproof_queries in structured_json is allowed "
            "when can_request_lookup is true.") in prompt
    assert "Never delegate, contact external services or disclose private material." not in prompt


@pytest.mark.parametrize("role", ["formalizer", "simplify-finder", "simplify-editor", "critic"])
def test_non_strategist_prompt_forbids_external_contact(role):
    prompt = RUN["prompt"](role, "nonce")
    assert "Never delegate, contact external services or disclose private material." in prompt
    assert "midproof_queries" not in prompt


@pytest.mark.parametrize("role", sorted(RUN["RO"] | RUN["RW"]))
@pytest.mark.parametrize("family", sorted(RUN["MODELS"]))
def test_namespace_and_role_tools(tmp_path, role, family):
    args = config(tmp_path, role, family)
    req = stage(tmp_path, args)
    home, evidence, out = (tmp_path / name for name in ("owner", "evidence", "out"))
    mounts = {"solution": None} if req["rw_dir"] else {}
    if req["tool_socket"]:
        mounts["socket"] = None
    agy = family == "google" and not req["tool_socket"]
    private = tmp_path / "private"
    private.mkdir(mode=0o700)
    if agy:
        with pytest.raises(ValueError):
            RUN["sandbox"](args, home, evidence, out, [], mounts)
    config_mounts = RUN["PC"]["agy_config_mounts"](args, home, evidence, private, has_socket=bool(req["tool_socket"]))
    cmd = RUN["sandbox"](args, home, evidence, out, [], mounts, config_mounts)
    assert cmd[0] == args.bwrap_bin and "--unshare-net" not in cmd and "--unshare-all" not in cmd
    for flag in ("--unshare-pid", "--die-with-parent", "--clearenv", "--disable-userns"):
        assert flag in cmd
    mounts = [cmd[i:i+3] for i, name in enumerate(cmd) if name.startswith(("--bind", "--ro-bind"))]
    assert ["--ro-bind", str(evidence), str(evidence)] in mounts
    assert not any(m[1] in (str(home), str(tmp_path), args.trust_dir, req["rw_dir"]) for m in mounts)
    for private in (str(home), str(Path(args.trust_dir) / "keys")):
        assert any(cmd[i:i+2] == ["--tmpfs", private] for i in range(len(cmd)))
    for secret in ("credentials.env", "observer.token", "04_proof/.strategist_token"):
        assert any(m[:2] == ["--ro-bind", "/dev/null"] and m[2].endswith(secret) for m in mounts)
    if agy:
        assert cmd[cmd.index("--") + 1:] == [str(home / ".local/bin/agy"), "--no-server",
                                             "--dangerously-skip-permissions", "--model", "gemini-4-neon-high"]
        assert [m for m in mounts if m[0] == "--bind"] == [
            ["--bind", str(out / "transcript"), str(home / ".gemini/antigravity-cli/brain")]]
        assert not {"--tools", "--session-dir", "--extension", "--bind-fd", "--ro-bind-fd", "/out"}.intersection(cmd)
        assert not any(".pi/" in arg or "ar-tools" in arg for arg in cmd)
        return
    for flag in ("--no-mcp", "--no-extensions", "--no-context-files"):
        assert flag in cmd
    assert cmd[cmd.index("--model") + 1] == args.model
    assert cmd[cmd.index("--session-dir") + 1] == "/out/transcript"
    assert "--no-session" not in cmd and "--no-skills" in cmd
    providers = {"openai": "openai", "google": "google-ai-ultra", "deepseek": "opencode-go"}
    assert cmd[cmd.index("--provider") + 1] == providers[family]
    assert [m for m in mounts if m[0] == "--bind"] == [["--bind", str(out), "/out"]]
    tools = cmd[cmd.index("--tools") + 1]
    has_tools = role not in {"strategist", "critic"}
    assert ("ar_tools" in tools.split(",")) == has_tools
    assert "bash" not in tools
    if role in RUN["RO"]:
        assert "--bind-fd" not in cmd
        assert tools == ("read,grep,find,ls,ar_tools" if has_tools else "read,grep,find,ls")
    else:
        assert ["--bind-fd", "@solution", str(evidence / "Solution")] in mounts
        assert tools == "read,grep,find,ls,write,edit,ar_tools"
    assert (["--ro-bind-fd", "@socket", "/run/ar-tools.sock"] in mounts) == has_tools
    assert ("--extension" in cmd) == has_tools


@pytest.mark.parametrize("role", sorted(RUN["RW"]))
def test_native_proof_sandbox_refuses_writable_role_even_without_pins(tmp_path, role):
    args = config(tmp_path, role, "google")
    home, evidence = tmp_path / "owner", tmp_path / "evidence"
    mounts = RUN["PC"]["agy_config_mounts"](args, home, evidence, tmp_path)
    with pytest.raises(ValueError):
        RUN["sandbox"](args, home, evidence, tmp_path / "out", [], {}, mounts)


@pytest.mark.parametrize("role", ["strategist", "critic", "simplify-finder"])
@pytest.mark.parametrize("failure", ["", "empty", "fallback", "source", "old-pty", "new-pty", "old-log", "new-log",
                                     "old-json", "new-json"])
def test_google_native_proof_turn(tmp_path, monkeypatch, role, failure):
    args = config(tmp_path, role, "google")
    req = RUN["request"](json.dumps(dict(wire(tmp_path, args), tool_socket="")).encode(), args)
    home, private, out = tmp_path / "owner", tmp_path / "private", tmp_path / "out"
    agy = home / ".gemini/antigravity-cli"
    agy.mkdir(parents=True)
    token = agy / "antigravity-oauth-token"
    token.write_text('{"access_token":"old-access"}')
    token.chmod(0o600)
    events = []

    def interact(route, request, launch, nonce):
        events.append("interact")
        assert route == args and request == req
        assert launch[-5:] == [str(home / ".local/bin/agy"), "--no-server", "--dangerously-skip-permissions",
                               "--model", "gemini-4-neon-high"]
        assert "/out" not in launch and str(private) not in launch and str(out) not in launch
        assert stat.S_IMODE(private.stat().st_mode) == 0o700
        assert list(out.iterdir()) == [out / "transcript"]
        assert not (tmp_path / "settings.json").exists() and not (tmp_path / "ar-tools.mjs").exists()
        binds = [launch[i:i+3] for i, flag in enumerate(launch) if flag in ("--bind", "--ro-bind")]
        assert [m for m in binds if m[0] == "--bind"] == [
            ["--bind", str(private / token.name), str(token)],
            ["--bind", str(out / "transcript"), str(agy / "brain")]]
        assert ["--ro-bind", "/dev/null", "/04_proof/.strategist_token"] in binds
        for name in ("settings.json", "cache/onboarding.json"):
            assert ["--ro-bind", str(private / Path(name).name), str(agy / name)] in binds
        assert all(stat.S_IMODE(p.stat().st_mode) == 0o600 for p in private.iterdir())
        settings = json.loads((private / "settings.json").read_bytes())
        assert settings["useG1Credits"] is False and settings["trustedWorkspaces"] == [str(tmp_path / "evidence")]
        assert json.loads((private / token.name).read_bytes()) == {"access_token": "old-access"}
        (private / token.name).write_text('{"refresh_token":"new-access"}')
        echo = "old-access" if failure.startswith("old-") else "new-access"
        obj = {"structured_json": {"ok": True}, "summary_md": echo if failure.endswith("-json") else "checked"}
        # A JSON escape hides the echo until the inner response is decoded.
        payload = json.dumps(obj).replace("-access", r"-\u0061ccess")
        text = f"BEGIN-{nonce}\n{payload}\nEND-{nonce}"
        if failure != "empty":
            log = out / "transcript/conversation/.system_generated/logs/transcript_full.jsonl"
            log.parent.mkdir(parents=True)
            planner = dict(type="PLANNER_RESPONSE", source="MODEL", model="gemini-4-neon-high")
            tool = dict(planner, tool_calls=[{"name": "read"}])
            if failure == "fallback":
                tool["model"] = "gemini-4-neon"
            if failure == "source":
                tool["source"] = "USER"
            records = [tool, dict(planner, content=text)]
            if failure.endswith("-log"):
                records.append(dict(type="GENERIC", content=echo))
            log.write_text("".join(json.dumps(r) + "\n" for r in records))
        return {"complete": True, "text": echo if failure.endswith("-pty") else text if failure else "rotated"}

    monkeypatch.setitem(GLOBALS, "interact", interact)
    if failure:
        with pytest.raises(ValueError):
            RUN["run_turn"](args, req, home, tmp_path)
    else:
        result = RUN["run_turn"](args, req, home, tmp_path)
        assert result == ({"ok": True}, "checked", [])
        assert json.loads(RUN["response"](args, req, 0, "ok", result))["model"] == "gemini-4-neon"
    assert events == ["interact"] and json.loads(token.read_bytes()) == {"access_token": "old-access"}


@pytest.mark.parametrize("role", ["formalizer", "simplify-editor", "simplify-finder"])
@pytest.mark.parametrize("transcript", [True, False])
def test_socketed_google_keeps_pi_tools_and_provider(turn, tmp_path, monkeypatch, role, transcript):
    args = config(tmp_path, role, "google")
    req = stage(tmp_path, args)
    if role == "simplify-editor":
        Path(req["rw_dir"]).mkdir(mode=0o700, parents=True)
    home = tmp_path / "owner"
    auth = home / ".pi/agent/auth.json"
    auth.parent.mkdir(parents=True)
    auth.write_text('{"google-ai-ultra":{"access":"fixture-only"},"other":{"access":"excluded"}}')
    auth.chmod(0o600)

    def interact(route, request, launch, nonce):
        assert launch[launch.index("--provider")+1] == "google-ai-ultra"
        assert launch[launch.index("--model")+1] == "gemini-4-neon"
        assert launch[launch.index("--extension")+1] == "/run/ar-tools.mjs"
        assert launch[launch.index("--session-dir")+1] == "/out/transcript"
        assert (tmp_path / "ar-tools.mjs").read_text() == RUN["TOOL_ADAPTER"]
        assert not (tmp_path / "private").exists() and not any("antigravity" in arg for arg in launch)
        out = tmp_path / "out"
        assert json.loads((out / "auth.json").read_bytes()) == {"google-ai-ultra": {"access": "fixture-only"}}
        text = 'BEGIN-' + nonce + '\n{"structured_json":{},"summary_md":"checked"}\nEND-' + nonce
        if transcript:
            msg = dict(role="assistant", provider="google-ai-ultra", model="gemini-4-neon",
                       content=[dict(type="text", text=text)])
            (out / "transcript/session.jsonl").write_text(json.dumps(dict(type="message", message=msg)) + "\n")
        return {"complete": True, "text": "rotated" if transcript else text}

    monkeypatch.setitem(GLOBALS, "interact", interact)
    assert RUN["run_turn"](args, req, home, tmp_path) == ({}, "checked", [])


def test_tool_adapter_contract_and_zero_dependencies():
    source = RUN["TOOL_ADAPTER"]
    assert source.startswith('import {createConnection} from "node:net";')
    assert re.findall(r'\bfrom\s+["\']([^"\']+)["\']', source) == ["node:net"]
    assert "require(" not in source.replace(" ", "")
    assert "import(" not in source
    for token in (
        "function isStructuredObject(v)",
        "!Array.isArray(v)",
        "function canonicalJson(v)",
        "function isDuplicateJsonText(text, sc)",
        "export function formatReply(reply)",
        "isStructuredObject(sc) && reply?.isError !== true",
        "export function renderResult(result, options, theme, context)",
        "render(width)",
        "invalidate()",
        "function charWidth(cp)",
        "export function truncateToWidth(str, maxWidth)",
        "export function visibleWidth(str)",
        "renderResult,",
        "pi.registerTool({",
        "resolve(formatReply(reply))",
    ):
        assert token in source, token
    assert "fullText" not in source
    assert "structured: isStructuredObject(sc) ? sc : null" in source
    assert "isError: Boolean(reply?.isError)" in source
    assert "mathlib-semantic" in source
    assert "query <= 1024 bytes" in source
    assert "hybrid bool default true" in source


@pytest.mark.parametrize("role", ["strategist", "formalizer"])
def test_dark_settings_json_readonly_mount(tmp_path, role):
    args = config(tmp_path, role)
    req = stage(tmp_path, args)
    home, evidence, out = (tmp_path / name for name in ("owner", "evidence", "out"))
    mounts = {"solution": None} if req["rw_dir"] else {}
    if req["tool_socket"]:
        mounts["socket"] = None
    cmd = RUN["sandbox"](args, home, evidence, out, [], mounts)
    settings = evidence.parent / "settings.json"
    assert settings.is_file() and stat.S_IMODE(settings.stat().st_mode) == 0o600
    assert settings.read_bytes() == b'{"theme":"dark"}'
    target = str(home / ".pi/agent/settings.json")
    triples = [cmd[i:i + 3] for i, name in enumerate(cmd) if name.startswith(("--bind", "--ro-bind"))]
    assert ["--ro-bind", str(settings), target] in triples
    assert not any(item[2] == target and item[0] != "--ro-bind" for item in triples)
    host_settings = str(Path.home() / ".pi/agent/settings.json")
    assert str(settings) != host_settings
    assert all(item[1] != host_settings for item in triples)
    assert settings.parent == evidence.parent
    assert not str(settings).startswith(str(home))
    assert cmd[0] == args.bwrap_bin
    assert any(cmd[i:i + 2] == ["--tmpfs", str(home)] for i in range(len(cmd) - 1))
    mount_at = next(i for i in range(len(cmd) - 2) if cmd[i:i + 3] == ["--ro-bind", str(settings), target])
    chdir_at = cmd.index("--chdir")
    assert mount_at < chdir_at
    assert cmd[chdir_at + 1] == str(evidence)
    sep = cmd.index("--", chdir_at)
    assert cmd[sep + 1] == "/usr/local/bin/pi"


@pytest.mark.parametrize("key,value", [
    ("extra", 1), ("schema_version", "ar.proof_runner_req.v2"), ("controller_tab_id", "--help"),
    ("controller_tab_id", "simplify-ABC"), ("controller_tab_id", "a" * 33),
    ("controller_tab_id", "x/y"), ("controller_tab_id", ""), ("run_id", "x\n"), ("family", "google"),
    ("role", "strategist"), ("model", "unknown"), ("timeout_sec", 0), ("timeout_sec", True),
    ("rw_dir", ""), ("rw_dir", "/tmp/04_proof/Solution"), ("rw_dir", "/tmp/04_proof/.branches/b00/Solution"),
    ("rw_dir", "/tmp/../04_proof/.branches/b01/Solution"), ("tool_socket", ""), ("tool_socket", "/tmp/other.sock"),
    ("evidence_files", {"Challenge.lean": "bad"}), ("evidence_files", {"04_proof/.strategist_token": "eA=="}),
    ("evidence_files", {"Solution/Main.lean": "eA=="}), ("evidence_files", {"../Challenge.lean": "eA=="}),
    ("evidence_files", {"credentials.env": "eA=="}), ("evidence_files", {"keys/owner.ed25519": "eA=="}),
])
def test_closed_request(tmp_path, key, value):
    args = config(tmp_path)
    raw = wire(tmp_path, args)
    raw[key] = value
    with pytest.raises(ValueError):
        RUN["request"](json.dumps(raw).encode(), args)


@pytest.mark.parametrize("role", ["strategist", "simplify-finder"])
def test_no_readonly_write_request(tmp_path, role):
    args = config(tmp_path, role)
    req = wire(tmp_path, args)
    req["rw_dir"] = str(tmp_path / "04_proof/.simplify_work/Solution")
    with pytest.raises(ValueError):
        RUN["request"](json.dumps(req).encode(), args)


@pytest.mark.parametrize("role", sorted(RUN["RO"] | RUN["RW"]))
def test_stage_writes_multiline_private_input_json(tmp_path, role):
    args = config(tmp_path, role)
    req = RUN["request"](json.dumps(wire(tmp_path, args)).encode(), args)
    evidence = tmp_path / "evidence"
    evidence.mkdir(mode=0o700)
    RUN["stage"](req, evidence)
    src = evidence / "input.json"
    text = src.read_text(encoding="utf-8")
    assert json.loads(text) == {k: req[k] for k in ("role", "task", "run_id")}
    lines = text.splitlines()
    assert len(lines) > 3 and text.endswith("\n")
    assert max(len(line.encode("utf-8")) for line in lines) < 8192
    assert src.stat().st_mode & 0o777 == 0o600


def test_stage_refuses_existing_input_json(tmp_path):
    args = config(tmp_path)
    req = RUN["request"](json.dumps(wire(tmp_path, args)).encode(), args)
    evidence = tmp_path / "evidence"
    evidence.mkdir(mode=0o700)
    (evidence / "input.json").write_bytes(b"{}")
    with pytest.raises(FileExistsError):
        RUN["stage"](req, evidence)


def test_pc_citation_trace_requires_exact_binding():
    pc = RUN["PC"]
    files = {pc["TRACE"]: b"trace"}
    bindings = {"citations_trace_sha256": pc["digest"](b"trace")}
    pc["check_evidence"]("drafter", bindings, files)
    for role in ("formalist", "editor", "a_star", "drafter"):
        for pin, evidence in (({}, files), (bindings, {}), (bindings, {pc["TRACE"]: b"different"})):
            with pytest.raises(ValueError):
                pc["check_evidence"](role, pin, evidence)


def test_duplicate_and_limits(tmp_path, monkeypatch):
    args = config(tmp_path)
    req = wire(tmp_path, args)
    raw = json.dumps(req).encode()
    with pytest.raises(ValueError):
        RUN["request"](b'{"role":"formalizer",' + raw[1:], args)
    for malformed in (b"{", b'{"x":NaN}'):
        with pytest.raises(ValueError):
            RUN["request"](malformed, args)
    assert RUN["INPUT_LIMIT"] == 64 << 20 and RUN["OUTPUT_LIMIT"] == 16 << 20
    monkeypatch.setitem(GLOBALS, "INPUT_LIMIT", len(raw))
    RUN["request"](raw, args)
    with pytest.raises(ValueError):
        RUN["request"](raw+b" ", args)
    monkeypatch.setitem(GLOBALS, "OUTPUT_LIMIT", 1024)
    with pytest.raises(ValueError):
        RUN["response"](args, req, 0, "ok", ({}, "x"*1024, []))


@pytest.mark.parametrize("damage", ["ancestor", "solution", "file", "hardlink", "socket", "socket-parent", "socket-link", "fifo", "extra"])
def test_aliases_denied_at_bind_and_harvest(turn, tmp_path, damage):
    _, req, rw, sock = turn
    with RUN["pins"](str(rw), str(sock)) as pins:
        RUN["verify_pins"](req, pins)
        before = RUN["snapshot"](pins)
        assert set(before) == {"Solution/Main.lean"}
        if damage == "ancestor":
            rw.parent.rename(tmp_path / "old")
            rw.parent.symlink_to(tmp_path / "old")
        elif damage == "solution":
            rw.rename(tmp_path / "old")
            rw.mkdir(mode=0o700)
        elif damage == "file":
            (rw / "Alias.lean").symlink_to("Main.lean")
        elif damage == "hardlink":
            os.link(rw / "Main.lean", tmp_path / "outside")
        elif damage == "socket":
            sock.unlink()
            sock.write_bytes(b"not a socket")
        elif damage == "socket-parent":
            sock.parent.rename(tmp_path / "old")
            sock.parent.mkdir(mode=0o700)
            (tmp_path / "old" / sock.name).rename(sock)
        elif damage == "socket-link":
            os.link(sock, tmp_path / "outside")
        elif damage == "fifo":
            os.mkfifo(rw / "Bad.lean")
        else:
            (rw / "file.txt").write_text("not Lean")
        with pytest.raises((ValueError, OSError)):
            RUN["verify_pins"](req, pins)
            RUN["snapshot"](pins)
        with pytest.raises((ValueError, OSError)):
            # The tab-side re-open must reject even an otherwise identical
            # replacement, independently of the parent-side identity check.
            with RUN["pins"](str(rw), str(sock)) as current:
                RUN["verify_pins"](req, pins)
                RUN["snapshot"](current)


def test_tab_reopens_pinned_fds_and_rejects_swap(turn, tmp_path, monkeypatch):
    _, _, rw, sock = turn
    seen = []
    def execv(program, argv):
        seen.append(program)
        for flag, path in (("--bind-fd", rw), ("--ro-bind-fd", sock)):
            fd = int(argv[argv.index(flag)+1])
            assert os.get_inheritable(fd) and os.path.samestat(os.fstat(fd), path.stat())
    monkeypatch.setattr(os, "execv", execv)
    with RUN["pins"](str(rw), str(sock)) as mounts:
        ids = RUN["canonical"](RUN["identities"](mounts)).decode()
        inventory = RUN["PC"]["digest"](RUN["canonical"](RUN["snapshot"](mounts)))
        monkeypatch.setattr(sys, "argv", ["-c", "script", str(rw), str(sock), ids, inventory, "/bin/bwrap",
                                          "--bind-fd", "@solution", "Solution", "--ro-bind-fd", "@socket", "/run/ar-tools.sock"])
        RUN["exec_pinned"]()
        rw.rename(tmp_path / "old")
        rw.mkdir(mode=0o700)
        (rw / "Main.lean").write_bytes((tmp_path / "old/Main.lean").read_bytes())
        with pytest.raises(ValueError):
            RUN["exec_pinned"]()
    assert seen == ["/bin/bwrap"]


def test_harvest_rejects_owner_change(turn, monkeypatch):
    _, req, rw, sock = turn
    with RUN["pins"](str(rw), str(sock)) as mounts:
        uid = os.geteuid()
        monkeypatch.setattr(os, "geteuid", lambda: uid+1)
        with pytest.raises(ValueError):
            RUN["verify_pins"](req, mounts)
        with pytest.raises(ValueError):
            RUN["snapshot"](mounts)


@pytest.mark.parametrize("failure,code", [("", 0), ("launch", 2), ("timeout", 3), ("incomplete", 2),
                                           ("bad-json", 2), ("swap", 2), ("alias", 2), ("echo", 2),
                                           ("transcript", 0), ("provider", 2), ("model", 2), ("refreshed", 2),
                                           ("fresh-pty", 2), ("fresh-log", 2), ("old-log", 2)])
def test_closed_response_cleanup_and_no_echo(turn, tmp_path, monkeypatch, failure, code):
    args, req, rw, sock = turn
    home = tmp_path / "owner"
    home.mkdir(mode=0o700)
    auth = home / ".pi/agent/auth.json"
    auth.parent.mkdir(parents=True)
    auth.write_text(json.dumps({"openai":{"access":"fixture-access-value"}, "other":{"access":"excluded"}}))
    auth.chmod(0o600)
    trace = []
    nonce = ""
    out = None
    def fake_call(argv):
        nonlocal nonce, out
        if argv[0] == args.hc_space_bin:
            trace.append("launch")
            assert argv[1] == "Autoresearcher" and argv[argv.index("--name")+1] == req["controller_tab_id"]
            assert "--raw" in argv and "--bind-fd" in argv and "--ro-bind-fd" in argv
            assert any("exec_pinned" in word for word in argv[:argv.index(args.bwrap_bin)])
            assert str(auth) not in [argv[i+1] for i, v in enumerate(argv) if v in ("--bind", "--ro-bind")]
            out = Path(argv[argv.index("--bind")+1])
            assert stat.S_IMODE((out / "auth.json").stat().st_mode) == 0o600
            assert set(json.loads((out / "auth.json").read_text())) == {"openai"}
            if failure == "launch":
                raise ValueError
            return b""
        action = argv[1]
        trace.append(action)
        assert req["controller_tab_id"] in argv
        if action == "keep":
            return b'{"keep":false}'
        if action == "wait":
            if failure == "timeout":
                return b'{"reason":"timeout"}'
            return b'{"ended":true,"status":"idle","reason":"status"}'
        if action == "send":
            nonce = re.search(r"nonce=([a-f0-9]{32})", argv[-1]).group(1)
            return b'{"started":true,"wait":{"status":"done","ended":true,"reason":"status"}}'
        assert action == "read"
        obj = {"structured_json":{"done":True},"summary_md":"checked"}
        if failure == "bad-json":
            obj["controller_tab_id"] = "forged"
        text = f"BEGIN-{nonce}\n{json.dumps(obj)}\nEND-{nonce}"
        if failure in ("transcript", "provider", "model", "fresh-pty", "fresh-log", "old-log"):
            tool = dict(role="assistant", model=args.model, provider="openai", content=[{"type": "toolCall"}])
            if failure in ("provider", "model"):
                tool[failure] = "unexpected"
            answer = dict(role="assistant", model=args.model, provider="openai", content=[dict(type="text", text=text)])
            records = [dict(type="message", message=tool), dict(type="message", message=answer)]
            if failure in ("fresh-log", "old-log"):
                records.append(dict(type="custom", detail="fixture-access-value" if failure == "old-log" else "new-access"))
            (out / "transcript/session.jsonl").write_text("".join(json.dumps(record) + "\n" for record in records))
            if failure == "fresh-pty":
                text += "\nnew-access"
            elif failure == "transcript":
                text = "rotated"
        return json.dumps({"complete": failure != "incomplete", "text": text}).encode()
    def cleanup(hc, tab):
        assert hc == args.hc_bin and tab == req["controller_tab_id"]
        trace.append("cleanup")
        # Writer settlement may still change a file. Only the retired
        # generation may be inspected or reported to the controller.
        (out / "auth.json").write_text(json.dumps({"openai": {"access": "new-access"}}))
        if failure == "swap":
            rw.rename(tmp_path / "old")
            rw.mkdir(mode=0o700)
        elif failure == "alias":
            os.link(rw / "Main.lean", tmp_path / "outside")
        else:
            content = {"echo": "fixture-access-value", "refreshed": "new-access"}.get(failure, "theorem x : True := trivial\n")
            (rw / "Main.lean").write_text(content)
    monkeypatch.setitem(GLOBALS, "call", fake_call)
    monkeypatch.setitem(GLOBALS, "configuration", lambda: args)
    monkeypatch.setitem(RUN["TRANSPORT"], "cleanup", cleanup)
    monkeypatch.setattr(RUN["pwd"], "getpwuid", lambda _: SimpleNamespace(pw_dir=str(home)))
    monkeypatch.setattr(RUN["signal"], "signal", lambda *_: None)
    monkeypatch.setattr(RUN["signal"], "setitimer", lambda *_: None)
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.setattr(sys, "stdin", SimpleNamespace(buffer=io.BytesIO(json.dumps(wire(tmp_path,args)).encode())))
    stdout = io.BytesIO()
    monkeypatch.setattr(sys, "stdout", SimpleNamespace(buffer=stdout))
    old = os.umask(0o077)
    try:
        result = RUN["main"]()
    finally:
        os.umask(old)
    assert result == code and trace[-1] == "cleanup" and trace.count("cleanup") == 1
    data = stdout.getvalue()
    assert b"fixture-access-value" not in data and b"excluded" not in data and b"new-access" not in data
    assert json.loads(auth.read_bytes())["openai"]["access"] == "fixture-access-value"
    reply = json.loads(data)
    assert set(reply) == {"schema_version", "controller_tab_id", "role", "family", "model", "session_id", "status",
                          "structured_json", "summary_md", "changed_files", "elapsed_ms"}
    assert reply["schema_version"] == "ar.proof_runner_resp.v1"
    assert reply["session_id"] == reply["controller_tab_id"] == req["controller_tab_id"]
    assert reply["status"] == {0:"ok", 2:"error", 3:"timeout"}[code]
    assert reply["changed_files"] == ([] if code else ["Solution/Main.lean"])
    assert reply["structured_json"] == ({} if code else {"done":True})
