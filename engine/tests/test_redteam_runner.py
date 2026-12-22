"""Offline Herdr protocol and opt-in host mount-namespace proof."""

import base64
import io
import json
import os
from pathlib import Path
import pwd
import re
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace

import pytest


RUNNER = Path(__file__).resolve().parents[2] / "scripts/ar-redteam-runner.py"
TRANSPORT = runpy.run_path(str(RUNNER))
HOME = Path(pwd.getpwuid(os.getuid()).pw_dir)
# internal/novelty/runner.go: RunCommand(..., verifyArgs=nil), no HOME or user PATH.
ENV = {
    "PATH": "/usr/local/bin:/usr/bin:/bin", "LC_ALL": "C.UTF-8", "LAKE_NO_CACHE": "true",
    "PYTHONNOUSERSITE": "1", "OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1",
    "ELAN_HOME": str(HOME / ".elan"),
}
INPUT = json.dumps({"public_search_terms": ["selection"], "evidence": [], "statement": "private-statement"})
ANSWER = {"verdict": "NO_PRIOR_ART_FOUND", "summary": "checked", "killed_by_urls": []}
MODELS = {"google": "gemini-4-neon", "openai": "gpt-6.3-astra", "anthropic": "claude-opus-5-5-high",
          "deepseek": "deepseek-v4.1-flash"}
PI = {"deepseek": "opencode-go"}
AGY_MODELS = {"google": "gemini-4-neon-high", "anthropic": "claude-opus-5-5-high"}
PI_AUTH = {"google-ai-ultra": {"access": "private-ultra"}, "opencode-go": {"key": "private-deep"},
           "openai": {"access": "private-other"}, "google": {}}
AGY = ".gemini/antigravity-cli"
AGY_AUTH = (AGY + "/antigravity-oauth-token", {"access_token": "private-agy", "refresh_token": "private-ultra"})
AUTH = {
    "google": AGY_AUTH,
    "deepseek": (".pi/agent/auth.json", PI_AUTH),
    "openai": (".codex/auth.json", {"tokens": {"access_token": "private-codex"}}),
    "anthropic": AGY_AUTH,
}

# The protocol tests exercise real subprocesses. Keep simple acknowledgement
# calls in sh so the matrix does not start hundreds of Python interpreters.
# Log arguments separated by NULs; even an echoed prompt is a single argument.
FAKE_HC = r'''#!/bin/sh
set -eu
cd "${0%/*}"
test "$HOME" = "$PWD/owner"
if [ "$1" = read ]; then exec "$PWD/hc-space" "$@"; fi
{ printf '%s\0' "$@"; printf '\n'; } >> events
case "$1" in
    keep)
        if [ "$3" != --json ]; then test ! -f keep_error; exit; fi
        test ! -f early_keep_error
        reply=keep.reply ;;
    wait)
        if [ -f hang ]; then : > waiting; exec /bin/sleep 30; fi
        echo '{"ended":true,"reason":"status","status":"idle"}'
        exit ;;
    send) reply=send.reply ;;
    kill|rm) exit 0 ;;
    *) exit 6 ;;
esac
IFS= read -r line < "$reply"
printf '%s\n' "$line"
'''

# The fake core does not run models. In the host case it executes exactly the
# submitted sandbox argv, replacing only the interactive program with a probe.
FAKE_CORE = r'''#!/usr/bin/python3 -BS
import json, os, sys
base = os.path.dirname(__file__)
os.chdir(base)
case = json.load(open('case'))
args = sys.argv[1:]
with open('events', 'a') as log:
    print('\0'.join(args) + '\0', file=log)
print('private-diagnostic', file=sys.stderr)
if os.environ['HOME'] != os.path.join(base, 'owner'):
    sys.exit(9)
if args[0] == 'Autoresearcher':
    from pathlib import Path
    stage = Path(args[args.index('--cwd') + 1])
    src = stage / 'input.json'
    if stage.stat().st_mode & 0o777 != 0o700 or src.stat().st_mode & 0o777 != 0o600:
        sys.exit(8)
    text = src.read_text()
    if list(stage.iterdir()) != [src] or json.loads(text) != json.loads(case['request']) or '\n' not in text:
        sys.exit(7)
    for i, word in enumerate(args):
        if word != '--bind':
            continue
        src = Path(args[i+1])
        if src.parent == stage or src.parent.stat().st_mode & 0o777 != 0o700:
            sys.exit(10)
        if src.name == 'transcript':
            private = src.parent
            if src.stat().st_mode & 0o777 != 0o700 or list(src.iterdir()):
                sys.exit(11)
            continue
        auth = src
        if auth.stat().st_mode & 0o777 != 0o600 or json.loads(auth.read_bytes()) != case['auth']:
            sys.exit(12)
    if case['family'] in ('google', 'anthropic'):
        settings = private / 'settings.json'
        onboarding = private / 'onboarding.json'
        if json.loads(settings.read_bytes()) != {'useG1Credits': False, 'altScreenMode': 'never',
                'toolPermission': 'always-proceed', 'trustedWorkspaces': [str(stage)]}:
            sys.exit(14)
        if json.loads(onboarding.read_bytes()) != {'consumerOnboardingComplete': True,
                'enterpriseOnboardingComplete': False, 'onboardingComplete': True}:
            sys.exit(15)
        if any(p.stat().st_mode & 0o777 != 0o600 for p in (settings, onboarding)):
            sys.exit(16)
    if case.get('probe'):
        import subprocess
        command = args[args.index('--') + 1:]
        command = command[:command.index('--') + 1] + ['/usr/bin/python3', '-I', '-B', '-c', case['probe'], base, case['family']]
        Path('probe-result').write_bytes(subprocess.check_output(command))
        if json.loads(auth.read_bytes()) != {'access_token': 'refreshed'}:
            sys.exit(13)
    print('private-launcher-output')
elif args[0] == 'read':
    import re
    events = open('events').read().split('\0\n')
    task = next(e.split('\0')[-1] for e in events if e.startswith('send\0'))
    nonce = re.search(r'nonce=([a-f0-9]{32})', task).group(1)
    def wrap(text):
        return '\n'.join('  ' + line[i:i+98] for line in text.splitlines() for i in range(0, len(line), 98))
    from pathlib import Path
    family = case['family']
    launch = events[0].split('\0')
    mounts = {Path(launch[i+1]).name: Path(launch[i+1]) for i, word in enumerate(launch) if word == '--bind'}
    if case.get('refresh'):
        copy = mounts['antigravity-oauth-token' if family in ('google', 'anthropic') else 'auth.json']
        copy.write_text(json.dumps({'credentials': [{'refresh_token': 'private-refreshed'}]}))
    frame = 'BEGIN-' + nonce + '\n' + case['answer'] + '\nEND-' + nonce
    screen = wrap(task + '\nprivate-diagnostic\n' + frame)
    channel = case.get('channel', 'missing' if family == 'openai' else 'valid')
    if channel != 'missing':
        directory = mounts['transcript']
        if channel == 'unframed':
            frame = case['answer']
        if family in ('google', 'anthropic'):
            path = directory / 'session/.system_generated/logs/transcript_full.jsonl'
            path.parent.mkdir(parents=True)
            turn = dict(type='PLANNER_RESPONSE', source='MODEL', model=case['native_model'])
            records = [dict(turn, tool_calls=[{'name':'read'}]), dict(turn, content=frame)]
            if channel == 'wrong-provider':
                records[0]['source'] = 'USER'
        else:
            path = directory / 'session.jsonl'
            turn = dict(role='assistant', model=case['model'], provider=case['provider'])
            records = [dict(type='message', message=dict(turn, content=[{'type':'toolCall'}])),
                       dict(type='message', message=dict(turn, content=[{'type':'text','text':frame}]))]
            if channel == 'wrong-provider':
                records[0]['message']['provider'] = 'other'
        if channel == 'wrong-model':
            records[0].get('message', records[0])['model'] = case.get('fallback', 'other')
        if channel == 'no-assistant':
            records = [{'type':'session'}]
        if channel == 'echo':
            records.append(dict(type='GENERIC', text='private-refreshed'))
        data = ''.join(json.dumps(item) + '\n' for item in records)
        path.write_text('' if channel == 'empty' else data)
        if channel == 'extra':
            (directory/'extra.jsonl').write_text(data)
        if channel == 'symlink':
            path.symlink_to(path.rename(Path(base) / 'outside'))
    if case.get('bad_utf8'):
        sys.stdout.buffer.write(b'\xff')
    if case.get('overflow'):
        os.write(case['overflow'], b' ' * ((2 << 20) + 1))
    print(json.dumps(dict(complete=case.get('complete', True), text=case.get('text', screen))))
else:
    sys.exit(6)
'''


@pytest.fixture
def root():
    # /tmp is noexec in the rootless gate. Only the fake CLI needs exec.
    with tempfile.TemporaryDirectory(dir=os.environ.get("GOTMPDIR")) as tmp:
        base = Path(tmp)
        (base / "keys").mkdir(mode=0o700)
        for role in ("owner", "sweep", *("redteam-" + f for f in MODELS)):
            key = base / "keys" / (role + ".ed25519")
            key.write_bytes(base64.b64encode(os.urandom(64)) + b"\n")
            key.chmod(0o600)
        (base / "credentials.env").write_text("private-credential")
        home = base / "owner"
        for path, data in [*AUTH.values(), (".local/state/ar-observer/observer.token", "private-observer")]:
            target = home / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(json.dumps(data))
            target.chmod(0o600)
        for name, script in (("hc-space", FAKE_CORE), ("hc", FAKE_HC)):
            (base / name).write_text(script)
            (base / name).chmod(0o700)
        yield base


def launch(root, *, family="google", timeout=480, bwrap="/bin/false", extra=(), model=None, **case):
    model = model or MODELS[family]
    case.setdefault("request", INPUT)
    case.setdefault("answer", json.dumps(ANSWER))
    auth = AUTH[family][1]
    if family in PI:
        auth = {PI[family]: auth[PI[family]]}
    (root / "case").write_text(json.dumps(dict(case, family=family, model=model, native_model=AGY_MODELS.get(family),
                                               provider=PI.get(family), auth=auth)))
    done = {"ended": case.get("ended", True), "reason": case.get("reason", "status"), "status": case.get("status", "done")}
    (root / "send.reply").write_text(json.dumps({"started": case.get("started", True), "wait": done}) + "\n")
    (root / "keep.reply").write_text(json.dumps({"keep": case.get("keep", False)}) + "\n")
    for name in ("early_keep_error", "hang", "keep_error"):
        if case.get(name):
            (root / name).touch()
    # Supply a fake passwd record inside this test process, never a production
    # env/CLI override. Never read, copy or modify a real OAuth credential.
    python = [sys.executable, "-I", "-B"] + (["-O"] if sys.flags.optimize else [])
    python += ["-c", "import pwd,runpy,sys,types; "
               f"pwd.getpwuid=lambda uid:types.SimpleNamespace(pw_dir={str(root / 'owner')!r}); "
               "sys.addaudithook(lambda event, args: sys.exit(99) if event=='open' and '/herdr-core/templates' in str(args[0]) else None); "
               f"sys.exit(runpy.run_path({str(RUNNER)!r})['main']({timeout}))"]
    return subprocess.Popen([
        *python, "--hc-space-bin", root / "hc-space", "--hc-bin", root / "hc", "--bwrap-bin", bwrap,
        "--trust-dir", root, "--family", family, "--model", model, *extra,
    ], env=ENV, cwd=root, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


def collect(process, request=INPUT, ok=False):
    stdout, stderr = process.communicate(request, timeout=12)
    assert "private-" not in stdout + stderr
    if ok:
        assert process.returncode == 0 and not stderr
        return json.loads(stdout)
    assert process.returncode == 2 and not stdout
    assert stderr == "novelty review transport failed\n"


def cleaned(root):
    events = [line.split("\0") for line in (root / "events").read_text().split("\0\n") if line]
    launch_args = events[0]
    name = launch_args[launch_args.index("--name") + 1]
    stage = Path(launch_args[launch_args.index("--cwd") + 1])
    assert stage.parent == Path("/tmp") and stage.name.startswith("ar-l3-") and not stage.exists()
    assert events[1] == ["keep", "--off", "--json", name]
    assert events[-3:] == [["keep", "--off", name], ["kill", name], ["rm", name]]
    for i, word in enumerate(launch_args):
        if word == "--bind":
            copy = Path(launch_args[i+1])
            assert copy.parent != stage and copy.parent.name.startswith("ar-l3-auth-") and not copy.parent.exists()
    assert "private-" not in json.dumps(events)
    return events


@pytest.mark.parametrize("family, codex, has_socket, bound", [
    ("google", False, True, True), ("google", False, False, False), ("deepseek", False, False, True),
    ("openai", False, False, True), ("openai", True, False, False), ("anthropic", False, False, False),
])
def test_sandbox_binds_only_static_pi_fd_file(tmp_path, family, codex, has_socket, bound):
    home, work, trust = tmp_path / "owner", tmp_path / "work", tmp_path / "trust"
    (work).mkdir(parents=True)
    (trust / "keys").mkdir(parents=True)
    (home / ".pi/agent/bin").mkdir(parents=True)
    (home / ".pi/agent/bin/fd").write_bytes(b"fd")
    transcript = tmp_path / "transcript"
    transcript.mkdir(mode=0o700)
    args = SimpleNamespace(family=family, bwrap_bin="/bin/true", trust_dir=str(trust))
    config = TRANSPORT["agy_config_mounts"](args, home, work, tmp_path, has_socket=has_socket)
    assert bool(config) == (family in AGY_MODELS and not has_socket)
    if config:
        with pytest.raises(ValueError):
            TRANSPORT["sandbox"](args, home, work, [], transcript, has_socket=has_socket)
    cmd = TRANSPORT["sandbox"](args, home, work, [], None if codex else transcript, config, codex=codex,
                               has_socket=has_socket)
    fd_pair = ["--ro-bind-try", str(home / ".pi/agent/bin/fd"), str(home / ".pi/agent/bin/fd")]
    matches = [i for i in range(len(cmd) - 2) if cmd[i:i+3] == fd_pair]
    assert len(matches) == int(bound)
    if bound:
        assert matches[0] < cmd.index("--chdir")
        assert matches[0] < cmd.index("/dev/null")
    for directory in (home / ".pi", home / ".pi/agent", home / ".pi/agent/bin"):
        assert str(directory) not in cmd


@pytest.mark.parametrize("family", MODELS)
def test_scrubbed_env_uses_authoritative_model_and_sandbox_inside_herdr(root, family):
    result = collect(launch(root, family=family), ok=True)
    assert result == {**ANSWER, "served_model": MODELS[family]}
    events = cleaned(root)
    assert [e[0] for e in events] == ["Autoresearcher", "keep", "wait", "send", "read", "keep", "kill", "rm"]
    task, name = events[3][-1], events[3][-2]
    assert re.fullmatch(r"ar-l3-[a-f0-9]{20}", name)
    nonce, = re.findall(r"nonce=([a-f0-9]{32})", task)
    assert name[6:] not in nonce and task.count(nonce) == 1
    assert "BEGIN-" + nonce not in task and "END-" + nonce not in task
    assert events[4] == ["read", "--json", "--lines", "150", name]
    args = events[0]
    assert "--bg" in args and "--raw" in args
    sandbox = args[args.index("--") + 1:]
    assert sandbox[0] == "/bin/false" and "--unshare-pid" in sandbox and "--clearenv" in sandbox
    assert sandbox[sandbox.index(str(root / "keys")) - 1] == "--tmpfs"
    assert "--unshare-uts" in sandbox and "--unshare-cgroup-try" in sandbox
    if family in AUTH:
        path = str(root / "owner" / AUTH[family][0])
        assert sandbox.count(path) == 1 and sandbox[sandbox.index("--bind") + 2] == path
    for path in (root / "credentials.env", root / "owner/.local/state/ar-observer/observer.token"):
        i = sandbox.index(str(path))
        assert sandbox[i - 2:i] == ["--ro-bind", "/dev/null"]
    inner = sandbox[sandbox.index("--") + 1:]
    assert AGY_MODELS.get(family, result["served_model"]) in inner
    assert all("template" not in word for word in args)
    home = root / "owner"
    if family != "openai":
        assert "--disable-userns" in sandbox and "--unshare-user" in sandbox
        target = str(home / AGY / "brain") if family in AGY_MODELS else "/run/ar-transcript"
        i = sandbox.index(target)
        assert sandbox[i-2] == "--bind" and Path(sandbox[i-1]).name == "transcript"
    if family in PI:
        assert inner == ["/usr/local/bin/pi", "--provider", PI[family], "--model", MODELS[family], "--thinking", "high",
                         "--tools", "read,grep,find,ls", "--no-mcp", "--no-extensions", "--session-dir", "/run/ar-transcript",
                         "--no-context-files", "--no-skills", "--no-approve"]
        assert "--no-session" not in inner
    elif family == "openai":
        assert inner == [str(home / ".local/bin/codex"), "-m", "gpt-6.3-astra", "-c", "model_reasoning_effort=high",
                         "-s", "read-only", "-a", "never", "--no-daemon"]
        assert "exec" not in inner and sandbox.count("--bind") == 1
        i = sandbox.index("--symlink")
        assert sandbox[i+1:i+3] == [str(home / ".npm-global/bin/codex"), inner[0]]
    else:
        assert inner == [str(home / ".local/bin/agy"), "--no-server", "--dangerously-skip-permissions",
                         "--model", AGY_MODELS[family]]
        assert not any("devin" in arg for arg in sandbox)
        for name in ("settings.json", "cache/onboarding.json"):
            i = sandbox.index(str(home / AGY / name))
            assert sandbox[i-2] == "--ro-bind" and Path(sandbox[i-1]).name == Path(name).name


@pytest.mark.parametrize("answer", [
    "private-invalid", "{}", "[]", json.dumps(ANSWER) + "{}",
    json.dumps(ANSWER).replace('"checked"', '"checked","summary":"spoof"'),
    json.dumps({**ANSWER, "verdict": "PASS"}), json.dumps({**ANSWER, "summary": "  "}),
    json.dumps({**ANSWER, "extra": 0}), json.dumps({**ANSWER, "served_model": "self-asserted"}),
    json.dumps({**ANSWER, "killed_by_urls": None}), json.dumps({**ANSWER, "killed_by_urls": [1]}),
    json.dumps({**ANSWER, "killed_by_urls": ["https://example.org/hit"]}),
    json.dumps({**ANSWER, "verdict": "PRIOR_ART_FOUND", "killed_by_urls": ["not a URL"]}),
])
def test_invalid_or_self_attested_model_output_fails_closed(root, answer):
    collect(launch(root, answer=answer))
    cleaned(root)


@pytest.mark.parametrize("request_body", ["private-malformed", "null", '{"evidence":[],"evidence":[]}'])
def test_bad_request_never_launches(root, request_body):
    collect(launch(root, request=request_body), request=request_body)
    assert not (root / "events").exists()


def test_stage_writes_multiline_readable_private_json(tmp_path, monkeypatch):
    work = tmp_path / "work"
    work.mkdir(mode=0o700)
    request = {
        "public_search_terms": ["selection", "optimization"],
        "statement": "claim",
        "challenge_lean": "theorem goal : True := trivial",
        "evidence": [
            {"title": f"paper-{i}", "url": f"https://example.org/paper/{i}",
             "excerpt": "literature excerpt " * 4}
            for i in range(1000)
        ],
    }
    raw = json.dumps(request, separators=(",", ":")).encode()
    assert len(raw) > (64 << 10) and b"\n" not in raw
    monkeypatch.setattr(sys, "stdin", SimpleNamespace(buffer=io.BytesIO(raw)))
    TRANSPORT["stage"](str(work))
    src = work / "input.json"
    text = src.read_text(encoding="utf-8")
    assert json.loads(text) == request
    lines = text.splitlines()
    assert len(lines) > 10 and text.endswith("\n")
    assert max(len(line.encode("utf-8")) for line in lines) < 8192
    assert src.stat().st_mode & 0o777 == 0o600


def test_stage_refuses_existing_input_json(tmp_path, monkeypatch):
    work = tmp_path / "work"
    work.mkdir(mode=0o700)
    (work / "input.json").write_bytes(b"{}")
    request = {"public_search_terms": [], "evidence": [], "statement": "claim", "challenge_lean": ""}
    monkeypatch.setattr(sys, "stdin", SimpleNamespace(buffer=io.BytesIO(json.dumps(request).encode())))
    with pytest.raises(FileExistsError):
        TRANSPORT["stage"](str(work))


@pytest.mark.parametrize("value", [float("nan"), float("inf"), float("-inf")])
def test_pretty_json_rejects_non_finite(value):
    with pytest.raises(ValueError):
        TRANSPORT["pretty_json"]({"value": value})


@pytest.mark.parametrize("raw", [b"{", b'{"evidence":[],"evidence":[]}', b'{"x":NaN}'])
def test_stage_fails_closed_on_invalid_json(tmp_path, monkeypatch, raw):
    work = tmp_path / "work"
    work.mkdir(mode=0o700)
    monkeypatch.setattr(sys, "stdin", SimpleNamespace(buffer=io.BytesIO(raw)))
    with pytest.raises(ValueError):
        TRANSPORT["stage"](str(work))
    assert not (work / "input.json").exists()


@pytest.mark.parametrize("family", ["google", "deepseek"])
def test_template_cannot_enable_extra_tools(root, family):
    path = root / "owner/.config/herdr-core/templates/pi-neon-ro.md"
    path.parent.mkdir(parents=True)
    path.write_text("---\nname: pi-neon-ro\ncommand: /usr/local/bin/pi --tools read,grep,find,ls,bash\n---\n")
    collect(launch(root, family=family, extra=("--template", "pi-neon-ro")))
    assert not (root / "events").exists()
    collect(launch(root, family=family), ok=True)
    args = cleaned(root)[0]
    if family == "google":
        assert "--tools" not in args and "--template" not in args and "gemini-4-neon-high" in args
    else:
        assert args[args.index("--tools") + 1] == "read,grep,find,ls"


@pytest.mark.parametrize("damage", ["mode", "symlink", "oversize", "fifo"])
@pytest.mark.parametrize("family", MODELS)
def test_unsafe_auth_never_launches(root, family, damage):
    path = root / "owner" / AUTH[family][0]
    if damage == "mode":
        path.chmod(0o644)
    elif damage == "oversize":
        path.write_bytes(b" " * ((2 << 20) + 1))
    else:
        original = path.rename(path.with_suffix(".real"))
        if damage == "symlink":
            path.symlink_to(original.name)
        else:
            os.mkfifo(path, 0o600)
    collect(launch(root, family=family))
    assert not (root / "events").exists()


def test_reject_directory_binary_and_symlinked_template_parent(root):
    collect(launch(root, bwrap=root))
    alias = root / "alias"
    alias.symlink_to(root)
    collect(launch(root, extra=("--templates-dir", alias)))
    collect(launch(root, family="deepseek", model="gemini-helium"))
    collect(launch(root, family="google", model="gemini-4-neon-high"))
    assert not (root / "events").exists()


@pytest.mark.parametrize("family, fields", [
    ("google", {"summary": "echo private-ultra"}),
    ("google", {"summary": "echo private-agy"}),
    ("deepseek", {"summary": "echo private-deep"}),
    ("anthropic", {"summary": "echo private-agy"}),
    ("openai", {"verdict": "PRIOR_ART_FOUND", "killed_by_urls": ["https://example.org/private-%63odex"]}),
])
def test_reject_oauth_echo(root, family, fields):
    collect(launch(root, family=family, refresh=True, answer=json.dumps({**ANSWER, **fields})))
    assert any(event[0] == "read" for event in cleaned(root))


@pytest.mark.parametrize("family", ["google", "deepseek"])
def test_no_host_oauth_file_is_optional(root, family):
    (root / "owner" / AUTH[family][0]).unlink()
    collect(launch(root, family=family), ok=True)
    launch_args = cleaned(root)[0]
    target = str(root / "owner" / AGY / "brain") if family == "google" else "/run/ar-transcript"
    assert launch_args.count("--bind") == 1 and launch_args[launch_args.index("--bind") + 2] == target
    assert str(root / "owner/.pi/agent/auth.json") not in launch_args
    assert str(root / "owner" / AUTH[family][0]) not in launch_args


@pytest.mark.parametrize("family", MODELS)
@pytest.mark.parametrize("damaged", [False, True])
def test_reread_disposable_auth_after_cleanup(root, family, damaged):
    auth = root / "owner" / AUTH[family][0]
    original = auth.read_bytes()
    answer = {**ANSWER, "summary": "private-%72efreshed" if damaged else "checked"}
    collect(launch(root, family=family, refresh=True, answer=json.dumps(answer)), ok=not damaged)
    assert auth.read_bytes() == original
    cleaned(root)


@pytest.mark.parametrize("family", ["google", "deepseek", "anthropic"])
@pytest.mark.parametrize("channel", ["valid", "missing", "wrong-provider", "wrong-model", "symlink", "extra", "echo",
                                     "empty", "unframed", "no-assistant"])
def test_transcript_identity_and_no_unverified_fallback(root, family, channel):
    # A *valid* PTY answer may never rescue a corrupt or mandatory transcript.
    options = {"text": "rotated scrollback"} if channel == "valid" else {}
    ok = channel == "valid"
    result = collect(launch(root, family=family, refresh=True, channel=channel, **options), ok=ok)
    if ok:
        assert result == {**ANSWER, "served_model": MODELS[family]}
    cleaned(root)


@pytest.mark.parametrize("family, fallback", [
    ("google", "gemini-helium-high"), ("google", "gemini-helium"), ("google", "gemini-4-neon"),
    ("google", "gemini-4-neon-low"), ("google", "claude-opus-5-5-high"), ("anthropic", "gemini-4-neon-high"),
])
def test_wrong_native_model_on_tool_only_turn_rejected(root, family, fallback):
    collect(launch(root, family=family, channel="wrong-model", fallback=fallback))
    assert any(event[0] == "read" for event in cleaned(root))


@pytest.mark.parametrize("family", ["google", "deepseek", "anthropic"])
def test_clean_transcript_cannot_mask_refreshed_pty_echo(root, family):
    collect(launch(root, family=family, channel="valid", refresh=True, text="private-refreshed"))
    cleaned(root)


@pytest.mark.parametrize("damage", ["extra", "missing", "symlink", "mode", "hardlink", "truncated"])
def test_six_key_inventory_checked_before_launch(root, damage):
    keys = root / "keys"
    path = keys / "redteam-deepseek.ed25519"
    assert TRANSPORT["key_paths"](root) == set(keys.iterdir()) and len(list(keys.iterdir())) == 6
    if damage == "extra":
        (keys / "extra.ed25519").write_bytes(path.read_bytes())
    elif damage == "missing":
        path.unlink()
    elif damage == "symlink":
        path.symlink_to(path.rename(root / "alias"))
    elif damage == "hardlink":
        os.link(path, root / "alias")
    elif damage == "mode":
        path.chmod(0o644)
    else:
        path.write_bytes(path.read_bytes()[:-1])
    collect(launch(root))
    assert not (root / "events").exists()


@pytest.mark.parametrize("case", [{"early_keep_error": True}, {"keep": True}, {"keep": 0}])
def test_no_prompt_until_recovery_disabled(root, case):
    collect(launch(root, **case))
    assert [e[0] for e in cleaned(root)] == ["Autoresearcher", "keep", "keep", "kill", "rm"]


@pytest.mark.parametrize("case", [
    {"status": "blocked"}, {"status": "error"}, {"status": "working"}, {"status": None},
    {"reason": "exit"}, {"reason": "timeout"}, {"reason": "not_started"},
    {"status": "idle", "started": False}, {"ended": False}, {"ended": 1},
])
def test_incomplete_turn_never_yields_a_verdict(root, case):
    collect(launch(root, family="openai", **case))
    assert not any(event[0] == "read" for event in cleaned(root))


def test_idle_codex_with_echoed_prompt_and_100_column_wrapping(root):
    answer = {"verdict": "PRIOR_ART_FOUND", "summary": "Reviewed: " + "x" * 120,
              "killed_by_urls": ["https://example.org:443/" + "paper" * 36]}
    result = collect(launch(root, family="openai", status="idle", answer=json.dumps(answer, indent=2)), ok=True)
    assert result == {**answer, "served_model": "gpt-6.3-astra"}
    cleaned(root)


@pytest.mark.parametrize("case", [
    {"complete": False}, {"complete": 1}, {"text": []}, {"bad_utf8": True}, {"overflow": 1}, {"overflow": 2},
])
@pytest.mark.parametrize("family", ["openai", "google"])
def test_reject_incomplete_or_unbounded_read_result(root, case, family):
    collect(launch(root, family=family, channel="missing", **case))
    assert any(event[0] == "read" for event in cleaned(root))


@pytest.mark.parametrize("frame", ["B\nB\nJ\nE", "B\nJ\nE\nE", "E\nJ\nB", "B\nJ", "J\nE", "xB\nJ\nE", "B\nJ\nEx"])
def test_reject_ambiguous_or_missing_markers(frame):
    nonce = "a" * 32
    screen = frame.translate(str.maketrans({"B": "BEGIN-" + nonce, "E": "END-" + nonce, "J": json.dumps(ANSWER)}))
    with pytest.raises(ValueError):
        TRANSPORT["response"](screen, nonce, "gemini-4-neon")


@pytest.mark.parametrize("update", [
    {"killed_by_urls": ["http://example.org"]}, {"killed_by_urls": ["https://example.org:99999/path"]},
    {"killed_by_urls": ["https://example.org:abc/path"]}, {"summary": "x" * 141}, {"summary": "two\nlines"},
])
def test_invalid_port_scheme_and_summary(update):
    data = json.dumps({**ANSWER, "verdict": "PRIOR_ART_FOUND", **update})
    with pytest.raises(ValueError):
        TRANSPORT["response"](f"BEGIN-test\n{data}\nEND-test", "test", "gemini-4-neon")


def test_timeout_kills_even_if_keep_fails(root):
    collect(launch(root, timeout=1.5, hang=True, keep_error=True))
    assert (root / "waiting").exists()
    cleaned(root)


@pytest.mark.parametrize("sig", [signal.SIGTERM, signal.SIGINT])
def test_signal_cleanup(root, sig):
    with launch(root, hang=True) as process:
        process.stdin.write(INPUT)
        process.stdin.close()
        process.stdin = None
        deadline = time.monotonic() + 8
        while not (root / "waiting").exists():
            if time.monotonic() >= deadline or process.poll() is not None:
                process.kill()
                pytest.fail("runner did not reach hc wait")
            time.sleep(0.01)
        process.send_signal(sig)
        collect(process, request=None)
    cleaned(root)


if os.environ.get("AR_RUN_HOST_BWRAP_TEST") == "1":
    @pytest.mark.parametrize("family", MODELS)
    def test_real_bwrap_sentinel_enoent(root, family):
        bwrap = shutil.which("bwrap")
        assert bwrap is not None
        sentinel = root / "keys/redteam-deepseek.ed25519"
        sentinel_bytes = sentinel.read_bytes()
        probe = r'''
import errno, json, os, pathlib, sys
root, family = pathlib.Path(sys.argv[1]), sys.argv[2]
if not pathlib.Path("input.json").is_file() or not (root / "keys").is_dir():
    sys.exit(1)
try:
    (root / "keys/redteam-deepseek.ed25519").read_bytes()
except OSError as exc:
    if exc.errno != errno.ENOENT:
        sys.exit(2)
else:
    sys.exit(3)
for path in [root / "credentials.env", pathlib.Path.home() / ".local/state/ar-observer/observer.token"]:
    if not path.is_char_device() or path.stat().st_rdev != os.stat("/dev/null").st_rdev:
        sys.exit(4)
rel = {"openai": ".codex/auth.json", "deepseek": ".pi/agent/auth.json"}.get(family, ".gemini/antigravity-cli/antigravity-oauth-token")
auth = pathlib.Path.home() / rel
agy = {"access_token": "private-agy", "refresh_token": "private-ultra"}
expected = {"google": agy, "openai": {"tokens": {"access_token": "private-codex"}},
            "deepseek": {"opencode-go": {"key": "private-deep"}}, "anthropic": agy}[family]
if auth.stat().st_mode & 0o777 != 0o600 or json.loads(auth.read_bytes()) != expected:
    sys.exit(5)
auth.write_text(json.dumps({"access_token": "refreshed"}))
print("ENOENT")
'''
        path = root / "owner" / AUTH[family][0]
        before = path.read_bytes()
        collect(launch(root, family=family, bwrap=bwrap, probe=probe), ok=True)
        assert path.read_bytes() == before
        assert (root / "probe-result").read_text() == "ENOENT\n"
        assert sentinel.read_bytes() == sentinel_bytes
        cleaned(root)
