"""F8-contract: real runner code, ephemeral synthetic authority, no providers."""

import base64
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
from types import SimpleNamespace

import pytest


RUNNER = Path(__file__).resolve().parents[2] / "scripts/ar-pc-runner.py"
PC = runpy.run_path(str(RUNNER))
ROLES = ("router", "formalist", "a_star", "editor", "drafter")
PROVIDERS = {"google": "google-ai-ultra", "openai": "openai", "deepseek": "opencode-go"}
FAMILIES = (*PROVIDERS, "anthropic")
AGY_DIR = Path(".gemini/antigravity-cli")
AGY_MODELS = {"google": "gemini-4-neon-high", "anthropic": "claude-opus-5-5-high"}
AGY_PLANNER = {"type": "PLANNER_RESPONSE", "source": "MODEL", "model": "claude-opus-5-5-high"}


def config(trust, family="google", role="formalist"):
    return SimpleNamespace(role=role, family=family, model=PC["MODELS"][family], hc_bin="/test/hc",
                           hc_space_bin="/test/hc-space", bwrap_bin="/test/bwrap", trust_dir=str(trust))


def has(argv, *words):
    return any(argv[i:i+len(words)] == list(map(str, words)) for i in range(len(argv)))


@pytest.mark.parametrize("role", ROLES)
@pytest.mark.parametrize("family", FAMILIES)
def test_bwrap_role_mounts_and_tools(tmp_path, role, family):
    home, trust, evidence = tmp_path / "home", tmp_path / "trust", tmp_path / "evidence"
    staging = tmp_path / "staging" if role == "drafter" else None
    args = config(trust, family, role)
    private = tmp_path / "private"
    private.mkdir(mode=0o700)
    mounts = PC["agy_config_mounts"](args, home, evidence, private, staging)
    transcript = tmp_path / "transcript"
    transcript.mkdir(mode=0o700)
    cmd = PC["sandbox"](args, home, evidence, [], staging, transcript, mounts)
    assert cmd[0] == args.bwrap_bin
    for flag in ("--die-with-parent", "--unshare-pid", "--unshare-ipc", "--unshare-uts", "--unshare-cgroup-try",
                 "--clearenv", "--unshare-user", "--disable-userns"):
        assert flag in cmd
    assert has(cmd, "--cap-drop", "ALL") and has(cmd, "--setenv", "HOME", home)
    assert has(cmd, "--tmpfs", home) and has(cmd, "--tmpfs", trust / "keys")
    for path in (trust / "credentials.env", home / ".local/state/ar-observer/observer.token"):
        assert has(cmd, "--ro-bind", "/dev/null", path)
    assert has(cmd, "--ro-bind", evidence, evidence) and has(cmd, "--chdir", evidence, "--")
    assert cmd.count("--bind") == 1 + int(role == "drafter")
    if staging:
        assert has(cmd, "--bind", staging, "/out")
    for path in (home, trust, tmp_path, "/tmp", "/proc", "/"):
        assert not any(has(cmd, flag, path, path) for flag in ("--ro-bind", "--ro-bind-try", "--bind"))
    assert not any("07_referee/rounds/" in arg or ".ed25519" in arg for arg in cmd)
    with pytest.raises(ValueError):
        PC["sandbox"](args, home, evidence, [], None if staging else tmp_path / "unsafe", transcript, mounts)
    with pytest.raises(ValueError):
        PC["sandbox"](args, home, evidence, [], staging, config_mounts=mounts)
    with pytest.raises(ValueError):
        PC["command"](args, home, None)
    runtime = home / (".local/bin/agy" if family in AGY_MODELS else ".npm-global")
    assert has(cmd, "--ro-bind-try", runtime, runtime)
    inner = PC["command"](args, home, transcript)
    assert AGY_MODELS.get(family, args.model) in inner
    if family in AGY_MODELS:
        assert inner == [str(runtime), "--no-server", "--dangerously-skip-permissions", "--model", AGY_MODELS[family]]
        with pytest.raises(ValueError):
            PC["sandbox"](args, home, evidence, [], staging, transcript)
    else:
        assert mounts == [] and not list(private.iterdir())
        tools = "read,grep,find,ls" + (",write,edit" if staging else "")
        assert has(inner, "--provider", PROVIDERS[family], "--model", args.model, "--thinking", "high")
        assert has(inner, "--tools", tools, "--no-mcp", "--no-extensions", "--session-dir", "/run/ar-transcript",
                   "--no-context-files", "--no-skills", "--no-approve")
        assert "--no-session" not in inner


@pytest.mark.parametrize("role", ROLES)
@pytest.mark.parametrize("family", FAMILIES)
def test_ephemeral_transcript_mount_and_command(tmp_path, role, family):
    args = config(tmp_path / "trust", family, role)
    home, evidence = tmp_path / "home", tmp_path / "evidence"
    staging = tmp_path / "staging" if role == "drafter" else None
    private = tmp_path / "private"
    transcript = private / "transcript"
    transcript.mkdir(mode=0o700, parents=True)
    mounts = PC["agy_config_mounts"](args, home, evidence, private, staging)
    cmd = PC["sandbox"](args, home, evidence, [], staging, transcript, mounts)
    target = home / AGY_DIR / "brain" if family in AGY_MODELS else "/run/ar-transcript"
    assert has(cmd, "--bind", transcript, target)
    assert str(transcript.parent) not in cmd and has(cmd, "--ro-bind", evidence, evidence)
    assert cmd.count("--bind") == 1 + int(staging is not None)
    assert ("/out" in cmd) == (role == "drafter")
    inner = PC["command"](args, home, transcript)
    if family in AGY_MODELS:
        assert inner == [str(home / ".local/bin/agy"), "--no-server", "--dangerously-skip-permissions",
                         "--model", AGY_MODELS[family]]
        assert "/run/ar-transcript" not in cmd
        settings, onboarding = private / "settings.json", private / "onboarding.json"
        assert mounts == ["--ro-bind", str(settings), str(home / AGY_DIR / "settings.json"),
                          "--ro-bind", str(onboarding), str(home / AGY_DIR / "cache/onboarding.json")]
        assert has(cmd, *mounts)
        assert settings.stat().st_mode & 0o777 == onboarding.stat().st_mode & 0o777 == 0o600
        assert settings.read_bytes() == PC["canonical"]({
            "altScreenMode": "never", "toolPermission": "always-proceed", "useG1Credits": False,
            "trustedWorkspaces": [str(evidence)] + (["/out"] if staging else [])})
        assert onboarding.read_bytes() == PC["canonical"]({
            "consumerOnboardingComplete": True, "enterpriseOnboardingComplete": False, "onboardingComplete": True})
        with pytest.raises(FileExistsError):
            PC["agy_config_mounts"](args, home, evidence, private, staging)
    else:
        tools = "read,grep,find,ls" + (",write,edit" if staging else "")
        assert has(inner, "--tools", tools, "--no-mcp", "--no-extensions", "--session-dir", "/run/ar-transcript",
                   "--no-context-files", "--no-skills", "--no-approve")
        assert "--no-session" not in inner


def test_six_existing_keys_only(tmp_path):
    trust = tmp_path / "trust"
    trust.mkdir(mode=0o700)
    keys = trust / "keys"
    keys.mkdir(mode=0o700)
    roles = ("owner", "sweep", "redteam-google", "redteam-openai", "redteam-anthropic", "redteam-deepseek")
    assert PC["MODELS"]["deepseek"] == "deepseek-v4.1-flash" and set(PC["MODELS"]) == set(FAMILIES)
    expected = {keys / (name + ".ed25519") for name in roles}
    for path in expected:
        path.write_bytes(base64.b64encode(os.urandom(64)) + b"\n")
        path.chmod(0o600)
    before = {path: path.read_bytes() for path in expected}
    assert PC["key_paths"](trust) == expected
    assert before == {path: path.read_bytes() for path in keys.iterdir()}
    new = keys / "redteam-deepseek.ed25519"
    new.rename(tmp_path / "missing")
    with pytest.raises(ValueError):
        PC["key_paths"](trust)
    (tmp_path / "missing").rename(new)
    (keys / "extra").touch()
    with pytest.raises(ValueError):
        PC["key_paths"](trust)
    (keys / "extra").unlink()
    path = keys / "redteam-openai.ed25519"
    path.chmod(0o644)
    with pytest.raises(ValueError):
        PC["key_paths"](trust)
    path.chmod(0o600)
    os.link(path, tmp_path / "link")
    with pytest.raises(ValueError):
        PC["key_paths"](trust)
    (tmp_path / "link").unlink()
    path.rename(keys / "openai.key")
    with pytest.raises(ValueError):
        PC["key_paths"](trust)


@pytest.mark.parametrize("role", ROLES)
def test_scientific_framing_and_no_template_payload(role):
    nonce = "a" * 32
    text = PC["prompt"](role, nonce)
    assert "scientific" in text and "evidence" in text
    assert text.count(nonce) == 1 and "BEGIN-" + nonce not in text and "END-" + nonce not in text
    assert not re.search(r"APPROVE|REQUEST_CHANGES|code review|git|\.agents|spec-review", text)
    assert ("/out" in text) == (role == "drafter")


def answer(report="The proof is complete."):
    return {"report": report, "structured": {"schema_version": "ar.statement_audit.v1", "entries": [],
            "citation_semantics": [], "verdict": "APPROVE", "prior_finding_resolutions": []}}


def frame(obj):
    return {"complete": True, "text": "header\nBEGIN-id\n" + json.dumps(obj, indent=2) + "\nEND-id\n"}


@pytest.mark.parametrize("damage", ["partial", "truthy", "truncated", "missing-end", "missing-start", "ambiguous",
                                    "bad-object", "duplicate", "oversize", "broken-wrap"])
def test_truncated_or_ambiguous_channel_rejected(damage):
    result = frame(answer())
    if damage == "partial":
        result["complete"] = False
    elif damage == "truthy":
        result["complete"] = 1
    elif damage == "truncated":
        result["truncated"] = True
    elif damage == "missing-end":
        result["text"] = result["text"][:-6]
    elif damage == "missing-start":
        result["text"] = result["text"].replace("BEGIN-id", "")
    elif damage == "ambiguous":
        result["text"] += "END-id"
    elif damage == "bad-object":
        result["text"] = result["text"].replace("{", "[")
    elif damage == "duplicate":
        result["text"] = result["text"].replace('"report":', '"report":"changed","report":')
    elif damage == "oversize":
        result = frame(answer("x" * PC["LIMIT"]))
    else:
        result["text"] = result["text"].replace("proof", "pr\noof")
    with pytest.raises(ValueError):
        PC["response"](result, "id", ())


def oauth_fixture(home, family, value):
    if family in AGY_MODELS:
        return home / AGY_DIR / "antigravity-oauth-token", {"access_token": value, "refresh_token": "offline-refresh"}
    return home / ".pi/agent/auth.json", {PROVIDERS[family]: {"key" if family == "deepseek" else "access": value}}


@pytest.mark.parametrize("family", FAMILIES)
def test_oauth_copy_filtered_and_echo_rejected_in_either_output(tmp_path, family):
    private = tmp_path / "private"
    private.mkdir(mode=0o700)
    args = config(tmp_path, family)
    assert PC["oauth_mount"](args, tmp_path, private) == ([], ())
    auth, provider = oauth_fixture(tmp_path, family, "offline-only")
    raw = json.dumps(provider if family in AGY_MODELS else dict(provider, other={"access": "sibling"}), indent=2)
    auth.parent.mkdir(parents=True)
    auth.write_text(raw)
    auth.chmod(0o600)
    mount, sensitive = PC["oauth_mount"](args, tmp_path, private)
    copy = private / auth.name
    assert mount == ["--bind", str(copy), str(auth)]
    assert copy.stat().st_mode & 0o777 == 0o600 and copy.read_bytes() == PC["canonical"](provider)
    assert set(sensitive) == ({"offline-only", "offline-refresh"} if family in AGY_MODELS else {"offline-only"})
    with pytest.raises(FileExistsError):
        PC["oauth_mount"](args, tmp_path, private)
    copy.write_bytes(PC["canonical"](oauth_fixture(tmp_path, family, "refreshed")[1]))
    assert auth.read_text() == raw
    for echo in ("offline-only", "offline-%6fnly", "offline-%256fnly", base64.b64encode(b"offline-only").decode()):
        obj = answer()
        obj["structured"]["entries"].append({"detail": echo})
        for sample in (obj, answer(echo)):
            with pytest.raises(ValueError):
                PC["response"](frame(sample), "id", sensitive)
    auth.chmod(0o644)
    with pytest.raises(ValueError):
        PC["oauth_mount"](args, tmp_path, private)


@pytest.mark.parametrize("raw", [b"{}", b"[]", b"null", b'"token"', b'{', b'{"a":0,"a":1}', b'{"a":NaN}'])
@pytest.mark.parametrize("family", AGY_MODELS)
def test_agy_rejects_invalid_oauth(tmp_path, raw, family):
    auth = tmp_path / AGY_DIR / "antigravity-oauth-token"
    auth.parent.mkdir(parents=True)
    auth.write_bytes(raw)
    auth.chmod(0o600)
    with pytest.raises(ValueError):
        PC["oauth_mount"](config(tmp_path, family), tmp_path, tmp_path)
    assert not (tmp_path / auth.name).exists()


@pytest.mark.parametrize("path", ["/etc/passwd", "../keys/owner.ed25519", "04_proof/Solution/../../secret.lean",
                                  "07_referee/rounds/r1/c1_review.json", "prior/editor_audit.json", "credentials.env",
                                  "observer.token", "06_paper/figure_inputs/../x.pdf", "06_paper/explorer/index.html",
                                  "04_proof/Solution/α.lean", "06_paper/pages/page-１.png"])
def test_no_sibling_or_escape_paths(path):
    assert not PC["allowed_input"](path, "formalist")


@pytest.mark.parametrize("name", [".hidden.pdf", "dir/.hidden.svg", "dir.v1/x.eps", "α.pdf", "nested/α.svg",
                                   "fig.tex", "fig.tikz", "fig.pgf", "fig.png", "fig.PDF"])
def test_vector_paths_match_the_sealed_inventory(tmp_path, name):
    for valid in ("x.pdf", "-_1/v2/fig.1.eps", "dir/_f.svg"):
        assert PC["allowed_input"]("06_paper/figure_inputs/" + valid, "formalist")
    assert not PC["allowed_input"]("06_paper/figure_inputs/" + name, "formalist")
    staging = draft_tree(tmp_path)
    path = staging / "figure_inputs" / name
    path.parent.mkdir(parents=True)
    path.write_bytes(b"figure")
    path.chmod(0o600)
    with pytest.raises(ValueError):
        PC["drafts"](staging, ())


def draft_tree(tmp_path):
    staging = tmp_path / "out"
    staging.mkdir()
    for filename in PC["DRAFT"]:
        (staging / filename).write_bytes(b"{}" if filename.endswith(".json") else b"safe")
        (staging / filename).chmod(0o600)
    assert set(PC["drafts"](staging, ())["files"]) == PC["DRAFT"]
    return staging


def test_drafts_keep_smaller_limit(tmp_path):
    assert PC["LIMIT"] == 2 << 20
    staging = draft_tree(tmp_path)
    path = staging / "paper.tex"
    path.write_bytes(b"x" * (PC["LIMIT"] + 1))
    with pytest.raises(ValueError):
        PC["read_ephemeral"](path)
    with pytest.raises(ValueError):
        PC["drafts"](staging, ())
    # Each file fits, but the full staged bundle does not.
    path.write_bytes(b"x" * PC["LIMIT"])
    with pytest.raises(ValueError):
        PC["drafts"](staging, ())


def test_staging_root_symlink_rejected(tmp_path):
    alias = tmp_path / "alias"
    alias.symlink_to(draft_tree(tmp_path), target_is_directory=True)
    with pytest.raises(ValueError):
        PC["drafts"](alias, ())


def test_hardlinked_draft_output_rejected(tmp_path):
    staging = draft_tree(tmp_path)
    (staging / "figure_inputs").mkdir()
    figure = staging / "figure_inputs/diagram.pdf"
    figure.write_bytes(b"vector")
    figure.chmod(0o600)
    assert "figure_inputs/diagram.pdf" in PC["drafts"](staging, ())["files"]
    os.link(figure, staging / "figure_inputs/copy.pdf")
    with pytest.raises(ValueError):
        PC["drafts"](staging, ())


def test_staging_and_rebutter_return_only_whitelisted_files(tmp_path):
    evidence, staging = tmp_path / "evidence", draft_tree(tmp_path)
    evidence.mkdir()
    name = "04_proof/Solution/Main.lean"
    request = {"task": "Write the proof", "bindings": {}, "evidence": {name: base64.b64encode(b"theorem").decode()}}
    assert PC["stage"](json.dumps(request).encode(), "drafter", evidence) == {}
    assert (evidence / name).read_bytes() == b"theorem"
    (staging / "figure_inputs").mkdir()
    leaked = staging / "figure_inputs/secret-echo.pdf"
    leaked.write_text("safe")
    leaked.chmod(0o664)
    # The same file must pass until its name matches a sensitive value.
    files = PC["drafts"](staging, ())["files"]
    assert base64.b64decode(files["figure_inputs/secret-echo.pdf"]) == b"safe"
    with pytest.raises(ValueError):
        PC["drafts"](staging, ("secret-echo",))
    leaked.unlink()
    (staging / "claim_map.json").write_bytes(br'{"detail":"secret-\u0065cho"}')
    with pytest.raises(ValueError):
        PC["drafts"](staging, ("secret-echo",))
    (staging / "claim_map.json").write_bytes(b"{}")
    unexpected = staging / "build_tables.py"
    unexpected.write_text("invalid")
    with pytest.raises(ValueError):
        PC["drafts"](staging, ())
    unexpected.unlink()
    (staging / "paper.tex").write_bytes(b"secret-echo")
    with pytest.raises(ValueError):
        PC["drafts"](staging, ("secret-echo",))
    (staging / "paper.tex").unlink()
    (staging / "paper.tex").symlink_to(evidence / name)
    with pytest.raises(ValueError):
        PC["drafts"](staging, ())


@pytest.mark.parametrize("folder,relative", [("04_proof/Solution/", True), ("06_paper/pages/", False),
                                               ("06_paper/figure_inputs/", False)])
def test_read_only_inventory_is_exact(folder, relative):
    path = folder + "sample"
    record = {"path": path.split("/", 1)[1] if relative else path, "sha256": PC["digest"](b"original")}
    files = {path: b"original", "source": PC["canonical"]({"refs": [record]})}
    PC["check_inventory"](files, "source", "refs", folder)
    for altered in ({**files, path: b"changed"}, {**files, folder + "extra": b"unexpected"},
                    {"source": files["source"]}, {**files, "source": PC["canonical"]({"refs": [record, record]})}):
        with pytest.raises(ValueError):
            PC["check_inventory"](altered, "source", "refs", folder)


def test_pc_run_identity_and_prior_report_binding():
    files = dict.fromkeys(PC["BINDINGS"], b"evidence")
    files.update({"06_paper/build_meta.json": b'{"figure_inputs":[]}',
                  "06_paper/pdf_visual_lint.json": b'{"pages":[]}',
                  "05_verify/audit-receipt.json": b'{"solution_files":[]}',
                  "prior/round_receipt.json": b"{}",
                  "prior/rebuttal_delta.json": PC["canonical"]({"report_sha256": PC["digest"](b"revision")})})
    bindings = {field + "_sha256": PC["digest"](files[path]) for path, field in PC["BINDINGS"].items()}
    bindings.update(run_id="round-trip", round=2, venue_profile="formal-math",
                    prior_round_receipt_sha256=PC["digest"](files["prior/round_receipt.json"]),
                    prior_rebuttal_delta_sha256=PC["digest"](files["prior/rebuttal_delta.json"]))
    PC["check_evidence"]("formalist", bindings, files)
    files["prior/rebuttal_delta.md"] = b"revision"
    PC["check_evidence"]("formalist", bindings, files)
    PC["check_evidence"]("formalist", dict(bindings, run_id="round 2!"), files)
    for invalid in (None, 1, [], "", " \t\n", " abc", "abc ", "a\tb", "a\nb", "a\x00b", "a\x7fb", "café"):
        with pytest.raises(ValueError):
            PC["check_evidence"]("formalist", dict(bindings, run_id=invalid), files)
    files["prior/rebuttal_delta.md"] += b"!"
    with pytest.raises(ValueError):
        PC["check_evidence"]("formalist", bindings, files)


def test_prior_report_requires_delta_json():
    with pytest.raises(ValueError):
        PC["check_evidence"]("drafter", {}, {"prior/rebuttal_delta.md": b"revision"})


def test_stage_writes_multiline_readable_private_json(tmp_path):
    evidence = tmp_path / "evidence"
    evidence.mkdir(mode=0o700)
    name = "04_proof/Solution/Main.lean"
    bindings = {f"binding-{i:04d}": f"value-{i}" for i in range(4000)}
    request = {"task": "Write the proof", "bindings": bindings,
               "evidence": {name: base64.b64encode(b"theorem").decode()}}
    raw = json.dumps(request, separators=(",", ":")).encode()
    assert len(raw) > (64 << 10) and b"\n" not in raw
    assert PC["stage"](raw, "drafter", evidence) == bindings
    src = evidence / "input.json"
    text = src.read_text(encoding="utf-8")
    assert json.loads(text) == {"task": "Write the proof", "bindings": bindings}
    lines = text.splitlines()
    assert len(lines) > 10 and text.endswith("\n")
    assert max(len(line.encode("utf-8")) for line in lines) < 8192
    assert src.stat().st_mode & 0o777 == 0o600


def test_stage_refuses_existing_input_json(tmp_path):
    evidence = tmp_path / "evidence"
    evidence.mkdir(mode=0o700)
    (evidence / "input.json").write_bytes(b"{}")
    raw = json.dumps({"task": "Write the proof", "bindings": {},
                      "evidence": {"04_proof/Solution/Main.lean": base64.b64encode(b"theorem").decode()}}).encode()
    with pytest.raises(FileExistsError):
        PC["stage"](raw, "drafter", evidence)


@pytest.mark.parametrize("raw", [b"{", b'{"task":"a","task":"b","bindings":{},"evidence":{}}',
                                  b'{"task":NaN,"bindings":{},"evidence":{}}'])
def test_stage_fails_closed_on_invalid_json(tmp_path, raw):
    evidence = tmp_path / "evidence"
    evidence.mkdir(mode=0o700)
    with pytest.raises(ValueError):
        PC["stage"](raw, "drafter", evidence)
    assert not (evidence / "input.json").exists()


def test_read_ephemeral_accepts_private_tree_group_writable_file(tmp_path):
    path = tmp_path / "output"
    path.write_bytes(b"safe")
    path.chmod(0o664)
    assert PC["read_ephemeral"](path) == b"safe"


@pytest.mark.parametrize("kind", ["symlink", "fifo", "directory", "empty", "hardlink"])
def test_read_ephemeral_rejects_unsafe_files(tmp_path, kind):
    path = tmp_path / "output"
    target = tmp_path / "target"
    target.write_bytes(b"safe")
    if kind == "symlink":
        path.symlink_to(target)
    elif kind == "fifo":
        os.mkfifo(path)
    elif kind == "directory":
        path.mkdir()
    elif kind == "empty":
        path.touch()
    else:
        os.link(target, path)
    with pytest.raises(ValueError):
        PC["read_ephemeral"](path)


def write_transcript(directory, family, text, ignored="BEGIN-id", *, has_socket=False):
    if family in AGY_MODELS and not has_socket:
        path = directory / "conversation/.system_generated/logs/transcript_full.jsonl"
        path.parent.mkdir(parents=True)
        planner = dict(AGY_PLANNER, model=AGY_MODELS[family])
        records = [{"type": "USER_INPUT", "content": ignored}, dict(planner, content="analysis"),
                   dict(planner, tool_calls=[{"name": "read"}]), {"type": "GENERIC", "content": ignored},
                   dict(planner, content=None), dict(planner, content=""), dict(planner, content=text)]
    else:
        path = directory / "session.jsonl"
        records = [{"type": "session"}, {"type": "message", "message": {"role": "user", "content": ignored}},
                   {"type": "message", "message": {"role": "assistant", "content": [
                       {"type": "text", "text": "analysis"}, {"type": "toolCall", "text": ignored}]}},
                   {"type": "message", "message": {"role": "toolResult", "content": [{"type": "text", "text": ignored}]}},
                   {"type": "message", "message": {"role": "assistant", "content": [
                       {"type": "thinking", "text": ignored}, {"type": "text", "text": text},
                       {"type": "text", "text": "footer"}]}}]
        for item in records:
            if item.get("message", {}).get("role") == "assistant":
                item["message"].update(provider=PROVIDERS[family], model=PC["MODELS"][family])
    path.write_bytes(b"".join(PC["canonical"](record) + b"\n" for record in records))
    return path


@pytest.mark.parametrize("family", FAMILIES)
def test_exact_unwrapped_transcript(tmp_path, family):
    quote = "  **Lemma**   $a \\le b$ → `x  y`  " * 24
    assert len(quote) > 400
    obj = answer("## Report  \n\n" + quote + "\n    indented  \n")
    obj["structured"]["entries"] = [{"evidence_quote": quote}]
    text = frame(obj)["text"]
    write_transcript(tmp_path, family, text)
    actual = PC["transcript_text"](config(tmp_path, family), tmp_path)
    assert actual == "analysis\n" + text + ("" if family in AGY_MODELS else "\nfooter")
    assert PC["response"]({"complete": True, "text": actual}, "id", ()) == obj


@pytest.mark.parametrize("record", [
    [], {}, {"type": None}, {"type": "PLANNER_RESPONSE", "source": "MODEL"},
    {"type": "PLANNER_RESPONSE", "model": "claude-opus-5-5-high"},
    dict(AGY_PLANNER, source="USER"), dict(AGY_PLANNER, model="gemini-4-neon"),
    dict(AGY_PLANNER, model="gemini-4-neon", content="unexpected fallback"),
    *(dict(AGY_PLANNER, content=value) for value in (False, 0, [], {}, ["answer"])),
])
def test_agy_checks_every_turn_even_before_valid_answer(tmp_path, record):
    path = write_transcript(tmp_path, "anthropic", frame(answer())["text"])
    path.write_bytes(PC["canonical"](record) + b"\n" + path.read_bytes())
    with pytest.raises(ValueError):
        PC["transcript_text"](config(tmp_path, "anthropic"), tmp_path)


@pytest.mark.parametrize("family", AGY_MODELS)
def test_agy_rejects_empty_transcript(tmp_path, family):
    with pytest.raises(PC["TransportFailure"], match="transcript-empty"):
        PC["transcript_text"](config(tmp_path, family), tmp_path)
    write_transcript(tmp_path, family, "answer").write_bytes(b"")
    with pytest.raises(PC["TransportFailure"], match="transcript-empty"):
        PC["transcript_text"](config(tmp_path, family), tmp_path)


@pytest.mark.parametrize("missing", [".system_generated", ".system_generated/logs", ".system_generated/logs/transcript_full.jsonl"])
def test_agy_rejects_missing_transcript_component(tmp_path, missing):
    (tmp_path / "conversation" / missing).parent.mkdir(parents=True)
    with pytest.raises(ValueError):
        PC["transcript_text"](config(tmp_path, "anthropic"), tmp_path)


def test_agy_rejects_multiple_conversations(tmp_path):
    path = write_transcript(tmp_path, "anthropic", "answer")
    second = tmp_path / "delegate/.system_generated/logs/transcript_full.jsonl"
    second.parent.mkdir(parents=True)
    second.write_bytes(path.read_bytes())
    with pytest.raises(ValueError):
        PC["transcript_text"](config(tmp_path, "anthropic"), tmp_path)


def test_agy_distinguishes_missing_planner_from_tool_only(tmp_path):
    args = config(tmp_path, "anthropic")
    path = write_transcript(tmp_path, "anthropic", "answer")
    path.write_bytes(b'{"type":"USER_INPUT"}\n{"type":"GENERIC"}\n')
    with pytest.raises(ValueError):
        PC["transcript_text"](args, tmp_path)
    path.write_bytes(PC["canonical"](AGY_PLANNER) + b"\n")
    assert PC["transcript_text"](args, tmp_path) == ""  # No PTY fallback for tool-only logs.


@pytest.mark.parametrize("level", [".", "conversation", "conversation/.system_generated", "conversation/.system_generated/logs"])
def test_agy_rejects_symlinked_directories(tmp_path, level):
    directory = tmp_path / "transcript"
    write_transcript(directory, "anthropic", "answer")
    link = directory / level
    link.symlink_to(link.rename(tmp_path / "outside"), target_is_directory=True)
    with pytest.raises(ValueError):
        PC["transcript_text"](config(tmp_path, "anthropic"), directory)


@pytest.mark.parametrize("family", ["google", "deepseek", "anthropic"])
def test_transcript_pins_directory_before_leaf_open(tmp_path, monkeypatch, family):
    directory = tmp_path / "transcript"
    outside = tmp_path / "outside"
    directory.mkdir()
    outside.mkdir()
    path = write_transcript(directory, family, "inside")
    other = write_transcript(outside, family, "outside")
    read_leaf = PC["read_ephemeral"]

    def swap_parent(*args, **kwargs):
        path.parent.rename(tmp_path / "pinned")
        path.parent.symlink_to(other.parent, target_is_directory=True)
        return read_leaf(*args, **kwargs)

    monkeypatch.setitem(PC["transcript_text"].__globals__, "read_ephemeral", swap_parent)
    text = PC["transcript_text"](config(tmp_path, family), directory)
    assert path.parent.is_symlink()
    assert text == "analysis\ninside" + ("" if family in AGY_MODELS else "\nfooter")


@pytest.mark.parametrize("kind", ["USER_INPUT", "GENERIC", "PLANNER_RESPONSE"])
@pytest.mark.parametrize("escaped", [False, True])
def test_agy_rejects_echo_in_any_record(tmp_path, kind, escaped):
    path = write_transcript(tmp_path, "anthropic", "answer")
    record = AGY_PLANNER if kind == "PLANNER_RESPONSE" else {"type": kind}
    raw = PC["canonical"](dict(record, content="offline-only"))
    if escaped:
        raw = raw.replace(b"offline-only", br"offline-\u006fnly")
    path.write_bytes(path.read_bytes() + raw + b"\n")
    with pytest.raises(ValueError):
        PC["transcript_text"](config(tmp_path, "anthropic"), tmp_path, ("offline-only",))


@pytest.mark.parametrize("record", [
    [], {"type": "message"}, {"type": "message", "message": []},
    {"type": "message", "message": {"role": "assistant"}},
    *({"type": "message", "message": {"role": "assistant", "content": content}}
      for content in ({}, [None], [{"type": "text"}], [{"type": "text", "text": 1}])),
])
def test_pi_rejects_malformed_messages(tmp_path, record):
    if isinstance(record, dict) and isinstance(record.get("message"), dict):
        record["message"].update(provider=PROVIDERS["google"], model=PC["MODELS"]["google"])
    (tmp_path / "session.jsonl").write_bytes(PC["canonical"](record) + b"\n")
    with pytest.raises(ValueError):
        PC["transcript_text"](config(tmp_path), tmp_path, has_socket=True)


@pytest.mark.parametrize("family", PROVIDERS)
@pytest.mark.parametrize("field", ["model", "provider"])
@pytest.mark.parametrize("value", [None, "unexpected"])
def test_pi_verifies_tool_only_turn_before_valid_answer(tmp_path, family, field, value):
    path = write_transcript(tmp_path, family, frame(answer())["text"], has_socket=True)
    turn = dict(role="assistant", provider=PROVIDERS[family], model=PC["MODELS"][family], content=[{"type": "toolCall"}])
    if value is None:
        del turn[field]
    else:
        turn[field] = value
    path.write_bytes(PC["canonical"](dict(type="message", message=turn)) + b"\n" + path.read_bytes())
    with pytest.raises(PC["TransportFailure"], match="transcript-model"):
        PC["transcript_text"](config(tmp_path, family), tmp_path, has_socket=True)


@pytest.mark.parametrize("record", [{"type": "custom", "role": "assistant"},
                                    {"type": "custom", "message": {"role": "assistant"}}])
def test_pi_cannot_bypass_identity_with_alternate_event_shape(tmp_path, record):
    path = write_transcript(tmp_path, "deepseek", frame(answer())["text"])
    path.write_bytes(PC["canonical"](record) + b"\n" + path.read_bytes())
    with pytest.raises(ValueError):
        PC["transcript_text"](config(tmp_path, "deepseek"), tmp_path)


@pytest.mark.parametrize("family", ["google", "deepseek", "anthropic"])
@pytest.mark.parametrize("damage", ["symlink", "hardlink", "directory", "fifo", "owner", "extra", "unexpected",
                                    "oversize", "malformed", "duplicate", "NaN", "Infinity", "echo", "escaped-echo"])
def test_transcript_rejects_unsafe_channel(tmp_path, monkeypatch, family, damage):
    directory = tmp_path / "transcript"
    directory.mkdir()
    path = write_transcript(directory, family, frame(answer())["text"], "offline-only" if "echo" in damage else "ignored")
    if damage == "symlink":
        path.symlink_to(path.rename(tmp_path / "outside"))
    elif damage == "hardlink":
        os.link(path, tmp_path / "outside")
    elif damage == "directory":
        path.unlink()
        path.mkdir()
    elif damage == "fifo":
        path.unlink()
        os.mkfifo(path)
    elif damage == "owner":
        other_uid = path.stat().st_uid + 1
        monkeypatch.setattr(os, "getuid", lambda: other_uid)
    elif damage == "extra":
        (directory / "second.jsonl").write_bytes(path.read_bytes())
    elif damage == "unexpected":
        raw = path.read_bytes()
        if family in AGY_MODELS:
            (directory / "conversation").rename(tmp_path / "outside")
        else:
            path.unlink()
        (directory / "wrong.txt").write_bytes(raw)
    elif damage == "oversize":
        # Valid JSONL up to the file cap, each record below the wire limit.
        assert PC["TRANSCRIPT_LIMIT"] == 16 << 20
        record = b'{"type":"GENERIC"}'.ljust((1 << 20) - 1) + b"\n"
        count, tail = divmod(PC["TRANSCRIPT_LIMIT"] - path.stat().st_size, len(record))
        path.write_bytes(record * count + b" " * tail + path.read_bytes())
        assert path.stat().st_size == PC["TRANSCRIPT_LIMIT"]
        assert frame(answer())["text"] in PC["transcript_text"](config(tmp_path, family), directory)
        with path.open("r+b") as out:
            out.seek(-1, os.SEEK_END)
            out.write(b" \n")
    elif damage == "malformed":
        path.write_bytes(path.read_bytes() + b"{")
    elif damage == "duplicate":
        path.write_bytes(path.read_bytes().replace(b"{", b'{"x":1,"x":2,', 1))
    elif damage in ("NaN", "Infinity"):
        path.write_bytes(path.read_bytes().replace(b"{", b'{"x":' + damage.encode() + b',', 1))
    elif damage == "escaped-echo":
        path.write_bytes(path.read_bytes().replace(b"offline-only", br"offline-\u006fnly"))
    with pytest.raises(ValueError):
        PC["transcript_text"](config(tmp_path, family), directory, ("offline-only",))


@pytest.mark.parametrize("family", FAMILIES)
@pytest.mark.parametrize("channel", ["empty", "transcript", "partial", "truncated", "partial-pty", "truncated-pty",
                                     "no-assistant", "duplicate", "original", "refreshed", "refreshed-pty",
                                     "pty-echo", "pty-echo-refreshed", "invalid-refresh"])
def test_whole_turn_and_parent_owned_identity(monkeypatch, tmp_path, channel, family):
    args = config(tmp_path, family)
    private = tmp_path / "private"
    auth, original = oauth_fixture(tmp_path, family, "old-access")
    auth.parent.mkdir(parents=True)
    auth.write_bytes(PC["canonical"](original))
    auth.chmod(0o600)
    obj = answer("new-access" if channel == "refreshed-pty" else "Complete report.  " * 1000)
    obj["structured"]["entries"] = [{"finding_id": str(i)} for i in range(500)]
    events = []
    nonce = None

    def fake_call(cmd):
        nonlocal nonce
        events.append(cmd)
        if cmd[1] == "keep":
            return b'{"keep":false}'
        if cmd[1] == "wait":
            return b'{"ended":true,"status":"idle","reason":"status"}'
        if cmd[1] == "send":
            nonce = re.search(r"nonce=([0-9a-f]{32})", cmd[-1]).group(1)
            return b'{"started":true,"wait":{"ended":true,"status":"done","reason":"status"}}'
        if cmd[1] == "read":
            result = frame(obj)
            result["text"] = result["text"].replace("-id\n", "-" + nonce + "\n")
            # A real in-place refresh must neither invalidate clean answers nor
            # make either version of the credentials safe to echo.
            _, refreshed = oauth_fixture(tmp_path, family, "new-access")
            (private / auth.name).write_bytes(PC["canonical"](None if channel == "invalid-refresh" else refreshed))
            if channel in ("partial", "partial-pty"):
                result["complete"] = False
            elif channel in ("truncated", "truncated-pty"):
                result["truncated"] = True
            if channel not in ("empty", "refreshed-pty", "partial-pty", "truncated-pty"):
                text = result["text"]
                if channel == "transcript":
                    result["text"] = text[:183] + "\n" + text[183:]
                elif channel in ("partial", "truncated"):
                    result["text"] = text[-100:]  # Rotated scrollback lost the start of the frame.
                elif channel in ("pty-echo", "pty-echo-refreshed"):
                    result["text"] += "old-access" if channel == "pty-echo" else "new-access"
                elif channel == "duplicate":
                    text = text.replace('"report":', '"report":"changed","report":')
                elif channel in ("original", "refreshed"):
                    # Outside the response frame, still forbidden.
                    text += "old-access" if channel == "original" else "new-access"
                path = write_transcript(private / "transcript", family, text)
                if channel == "no-assistant":
                    path.write_bytes(b'{"type":"GENERIC"}\n' if family in AGY_MODELS else b'{"type":"session"}\n')
            return json.dumps(result).encode()
        return b""

    def track_read_owned(path, *args, **kwargs):
        if path == private / auth.name:
            events.append(["oauth-copy"])
        return PC["read_owned"](path, *args, **kwargs)

    def track_transcript(*args, **kwargs):
        events.append(["transcript"])
        return PC["transcript_text"](*args, **kwargs)

    def mock_sign(route, domain, payload):
        assert route == args and domain == "pc-review" and events[-1][0] == "transcript"
        assert payload["report_sha256"] == hashlib.sha256(obj["report"].encode()).hexdigest()
        assert payload["structured_output_sha256"] == hashlib.sha256(PC["canonical"](obj["structured"])).hexdigest()
        return "signed"

    scope = PC["review"].__globals__
    monkeypatch.setitem(scope, "call", fake_call)
    monkeypatch.setitem(scope, "read_owned", track_read_owned)
    monkeypatch.setitem(scope, "transcript_text", track_transcript)
    monkeypatch.setitem(scope, "sign", mock_sign)
    monkeypatch.setitem(PC["TRANSPORT"], "cleanup", lambda hc, name: events.append(["cleanup", hc, name]))
    review_args = (args, tmp_path, tmp_path / "evidence", private, None, {"round": 1})
    success = channel in ("transcript", "partial", "truncated") or (channel == "empty" and family == "openai")
    expected = ["cleanup", "oauth-copy", "transcript"]
    if success:
        result = PC["review"](*review_args)
    else:
        with pytest.raises(PC["TransportFailure"]) as failure:
            PC["review"](*review_args)
        if channel == "invalid-refresh":
            assert failure.value.code == "oauth-reread"
            expected.pop()
        elif channel in ("pty-echo", "pty-echo-refreshed", "refreshed-pty"):
            assert failure.value.code == "pty-echo"
            expected.pop()  # Reject the PTY before consulting even a clean transcript.
        elif channel in ("empty", "partial-pty", "truncated-pty"):
            assert failure.value.code == ("response-incomplete" if family == "openai" else "transcript-empty")
        elif channel == "no-assistant":
            assert failure.value.code == ("response-frame" if family == "openai" else "transcript-empty")
        elif channel == "duplicate":
            assert failure.value.code == "response-json"
        else:
            assert failure.value.code == "transcript-echo"
    assert [event[0] for event in events[5:]] == expected
    assert auth.read_bytes() == PC["canonical"](original)
    if not success:
        return
    assert events[0][1:4] == ["Autoresearcher", "--bg", "--raw"]
    assert has(events[0], "--bind", private / auth.name, auth)
    if family in AGY_MODELS:
        assert has(events[0], "--bind", private / "transcript", tmp_path / AGY_DIR / "brain")
        assert has(events[0], "--ro-bind", private / "settings.json", tmp_path / AGY_DIR / "settings.json")
        assert has(events[0], "--ro-bind", private / "onboarding.json", tmp_path / AGY_DIR / "cache/onboarding.json")
        assert has(events[0], tmp_path / ".local/bin/agy", "--no-server", "--dangerously-skip-permissions", "--model", AGY_MODELS[family])
    else:
        assert has(events[0], "--bind", private / "transcript", "/run/ar-transcript")
        assert "--session-dir" in events[0]
    assert has(events[4], "read", "--json", "--lines", "100000")
    assert result["envelope"]["session_id"] == events[5][2]
    assert result["envelope"]["signature"] == "signed"
    assert result["report"] == obj["report"] and json.loads(result["structured"]) == obj["structured"]


@pytest.mark.parametrize("role, echo", [(role, None) for role in ROLES] + [
    ("drafter", "old-access"), ("drafter", "new-access"),
])
def test_google_native_review_signs_policy_identity_or_checks_drafts(tmp_path, monkeypatch, role, echo):
    args = config(tmp_path, "google", role)
    home, private = tmp_path / "home", tmp_path / "private"
    auth, original = oauth_fixture(home, "google", "old-access")
    auth.parent.mkdir(parents=True)
    PC["write_private_json"](auth, original)
    staging = draft_tree(tmp_path) if role == "drafter" else None
    if staging:
        obj = {"complete": True}
        if echo:
            (staging / "paper.tex").write_text(echo)
    else:
        # Only this disposable Google key is available to the real signer.
        seed = os.urandom(32)
        public = subprocess.run(["/usr/bin/openssl", "pkey", "-inform", "DER", "-pubout", "-outform", "DER"],
                                input=bytes.fromhex("302e020100300506032b657004220420") + seed,
                                capture_output=True, check=True).stdout
        key = tmp_path / "keys/redteam-google.ed25519"
        key.parent.mkdir(mode=0o700)
        key.write_bytes(base64.b64encode(seed + public[-32:]) + b"\n")
        key.chmod(0o600)
        pubs = dict.fromkeys(FAMILIES, "unused")
        pubs["google"] = base64.b64encode(public[-32:]).decode()
        PC["write_private_json"](tmp_path / "clearance-policy.json", {
            "schema_version": 3, "redteam_pubs": pubs, "model_family_map": {"gemini-4-neon": "google"}})
        if role == "router":
            structured = dict(mode="full_proof", proof_allocation=[])
        else:
            schema, verdicts, fields = PC["AUDITS"][role]
            structured = dict(schema_version=schema, verdict=sorted(verdicts)[0], prior_finding_resolutions=[],
                              **{field: [] for field in fields})
        obj = dict(report="Checked.", structured=structured)

    def fake_call(cmd):
        if cmd[1] == "Autoresearcher":
            assert has(cmd, "--bind", private / auth.name, auth)
            assert has(cmd, home / ".local/bin/agy", "--no-server", "--dangerously-skip-permissions",
                       "--model", "gemini-4-neon-high")
            assert json.loads((private / "settings.json").read_bytes())["useG1Credits"] is False
            return b""
        if cmd[1] == "keep":
            return b'{"keep":false}'
        if cmd[1] == "wait":
            return b'{"ended":true,"status":"idle","reason":"status"}'
        if cmd[1] == "send":
            nonce = re.search(r"nonce=([0-9a-f]{32})", cmd[-1]).group(1)
            write_transcript(private / "transcript", "google", frame(obj)["text"].replace("-id\n", "-" + nonce + "\n"))
            return b'{"started":true,"wait":{"ended":true,"status":"done","reason":"status"}}'
        assert cmd[1] == "read"
        return b'{"text":"rotated"}'

    def cleanup(hc, name):
        (private / auth.name).write_text('{"access_token":"new-access"}')

    monkeypatch.setitem(PC["review"].__globals__, "call", fake_call)
    monkeypatch.setitem(PC["TRANSPORT"], "cleanup", cleanup)
    review_args = (args, home, tmp_path / "evidence", private, staging, {} if role == "router" else {"round": 1})
    if echo:
        with pytest.raises(PC["TransportFailure"], match="drafts"):
            PC["review"](*review_args)
        return
    result = PC["review"](*review_args)
    assert auth.read_bytes() == PC["canonical"](original)
    if staging:
        assert set(result["files"]) == PC["DRAFT"]
        return
    env = result["envelope"]
    identity = env["decision"] if role == "router" else env
    assert (identity["family"], identity["model"]) == ("google", "gemini-4-neon")
    assert len(base64.b64decode(env["signature"], validate=True)) == 64


def test_main_only_prints_static_failure_code(tmp_path):
    # The failing stat carries the private path in its exception text.
    missing = tmp_path / "private-fixture-value"
    python = [sys.executable, "-I", "-B"] + (["-O"] if sys.flags.optimize else [])
    result = subprocess.run([*python, RUNNER, "--hc-space-bin", missing, "--hc-bin", "/bin/false",
                             "--bwrap-bin", "/bin/false", "--trust-dir", tmp_path, "--role", "formalist",
                             "--family", "google", "--model", PC["MODELS"]["google"]],
                            input=b"private-input", capture_output=True, timeout=10)
    assert result.returncode == 2 and not result.stdout
    assert re.fullmatch(rb"paper transport failed: [a-z0-9-]+\n", result.stderr)
    assert result.stderr == b"paper transport failed: config\n"
