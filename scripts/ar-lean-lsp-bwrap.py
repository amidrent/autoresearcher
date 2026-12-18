#!/usr/bin/python3
"""In-namespace entrypoint for the descriptor-only bwrap launcher in lsp_sandbox.go.

--screen runs in a separate stdlib-only sandbox *on each request*. --serve
receives neither worker paths nor arbitrary flags. Both use the exact same
read-only snapshots as Domain 0. Nothing here invokes a shell or Lake update.
"""

from __future__ import annotations

import asyncio
import json
import os
import re
import sys
import tomllib
from pathlib import Path

from sandbox import assert_static_safe, strip_lean_comments_and_strings

ALLOWED = frozenset(
    {
        "lean_goal",
        "lean_term_goal",
        "lean_diagnostic_messages",
        "lean_hover_info",
        "lean_file_outline",
        "lean_completions",
    }
)
IDENT = r"(?:[^\W\d]|_)[\w'!?]*"
NAME = rf"{IDENT}(?:\.{IDENT})*"
# Do not anchor declaration keywords: attributes, private/protected modifiers,
# line breaks and `... in theorem` must not let a helper escape the gate.
COMMAND = re.compile(
    rf"(?<![\w'!?.])(?:(?P<decl>theorem|lemma)|"
    rf"def|abbrev|structure|inductive|class|instance|example|opaque|axiom)(?![\w'!?])|"
    rf"^[ \t]*(?:(?:public|noncomputable)[ \t]+)*(?P<scope>namespace|section|end)"
    rf"(?:[ \t]+(?P<name>{NAME}))?[ \t]*$",
    re.MULTILINE,
)
DECL_NAME = re.compile(rf"\s*(?P<name>{NAME}|«[^»]+»)")
LOCAL_BINDING = re.compile(r"(?:letI?|haveI?|set|obtain)\b")
PROOF_START = re.compile(r"where\b|\|(?=(?:[^|:]|:(?!=))*?=>)")
CLOSERS = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄"}


def _header(mask: str, start: int, limit: int) -> tuple[int, int]:
    """Find the *outer* type colon and proof delimiter, not a binder/default."""
    stack = []
    colon = None
    assignments = 0
    for pos in range(start, limit):
        char = mask[pos]
        if char in CLOSERS:
            stack.append(CLOSERS[char])
        elif char in CLOSERS.values():
            if not stack or char != stack.pop():
                raise ValueError("unbalanced declaration")
        elif stack:
            continue
        elif char == ":":
            if mask.startswith(":=", pos):
                if colon is None:
                    break
                if assignments:
                    assignments -= 1
                    continue
                return colon, pos
            if colon is None:
                colon = pos
        elif colon is not None and mask[pos - 1].isspace():
            if PROOF_START.match(mask, pos, limit):
                return colon, pos
            if LOCAL_BINDING.match(mask, pos, limit):
                assignments += 1
    # A malformed/ambiguous header is not evidence that the file has no helpers.
    raise ValueError("expected explicit declaration type and proof")


def _binder_groups(text: str):
    """Split only outer binders; _header already checked delimiter balance."""
    depth = 0
    for pos, char in enumerate(text):
        if not depth:
            if char.isspace():
                continue
            if char not in "({":
                yield ""  # Preserve the entire unsupported telescope verbatim.
                return
            start = pos + 1
        if char in CLOSERS:
            depth += 1
        elif char in CLOSERS.values():
            depth -= 1
            if not depth:
                yield text[start:pos]


def _statement(mask: str, start: int, limit: int) -> str:
    colon, end = _header(mask, start, limit)
    body = mask[colon + 1 : end].strip()
    if not body:
        raise ValueError("empty theorem type")
    binders = mask[start:colon].strip()
    if not binders:
        return body
    # Canonicalize explicit arithmetic parameters and named premises into the
    # same forall/arrow form as blueprint statements. Keep other binders intact
    # so the translator can explicitly record inconclusive_unsupported.
    params, premises = [], []
    for group in _binder_groups(binders):
        key, sep, value = group.partition(":")
        if not sep or not key.strip() or not value.strip():
            return f"∀ {binders}, {body}"
        if value.strip() in ("ℕ", "ℤ", "ℝ", "Nat", "Int", "Real"):
            params.append(f"({group})")
        else:
            premises.append(value.strip())
    for hypothesis in reversed(premises):
        body = f"({hypothesis}) → {body}"
    return (f"∀ {' '.join(params)}, " if params else "") + body


def screen_files(files: dict[str, str]) -> list[dict[str, str]]:
    result = []
    for path, source in sorted(files.items()):
        assert_static_safe(source, allow_sorry=True, label=path)
        mask = strip_lean_comments_and_strings(source, preserve_offsets=True)
        # Keep separators where the non-offset pass removes a block comment.
        assert_static_safe(mask, allow_sorry=True, label=path)
        scopes = []
        commands = list(COMMAND.finditer(mask))
        for i, cmd in enumerate(commands):
            scope = cmd["scope"]
            if scope == "end":
                del scopes[-len((cmd["name"] or "").split(".")) :]
                continue
            if scope:
                scopes.extend(cmd["name"].split(".") if scope == "namespace" else [""])
                continue
            if not cmd["decl"]:
                continue
            match = DECL_NAME.match(mask, cmd.end())
            if not match:
                if source[cmd.end() :].lstrip().startswith(":"):  # structure field `lemma : T`
                    continue
                raise ValueError("unsupported declaration name")
            name = source[match.start("name") : match.end("name")]
            if name.startswith("_root_."):
                name = name.removeprefix("_root_.")
            else:
                name = ".".join([s for s in scopes if s] + [name])
            limit = commands[i + 1].start() if i + 1 < len(commands) else len(mask)
            statement = _statement(mask, match.end(), limit)
            result.append({"file": path, "name": name, "lean_statement": statement})
    return result


async def serve(role: str) -> int:
    if (
        role not in {"simplify-finder", "simplify-editor", "formalizer"}
        or Path("/proc/1/comm").read_text().strip() != "bwrap"
        or Path.cwd() != Path("/workspace")
    ):
        raise ValueError("expected Domain B")
    allowed = ALLOWED - {"lean_completions"} if role == "simplify-finder" else ALLOWED
    os.environ.update(
        LEAN_LSP_MAX_OPEN_FILES="1",
        LEAN_MCP_SCRATCH_SLOTS="0",
        LEAN_REPL="false",
        LEAN_PROJECT_PATH="/workspace",
    )
    from lean_lsp_mcp import client_utils, server
    from leanclient.aio import AsyncLeanLSPClient

    # The installed version clamps zero scratch slots to one *on first use*.
    # Do not register any tool that could create a scratch pool in the first place.
    # Compute the complement of the actual registry, including future tools.
    registered = {
        meta.name
        for mod in server._TOOL_MODULES
        for fn in vars(mod).values()
        if (meta := getattr(fn, "__lean_lsp_mcp_tool__", None)) is not None
    }
    if not allowed <= registered:
        raise ValueError("incompatible lean-lsp-mcp catalog")
    baseline = set(os.environ["LEAN_MCP_DISABLED_TOOLS"].split(","))
    disabled = ",".join(sorted((registered | baseline) - allowed))
    os.environ["LEAN_MCP_DISABLED_TOOLS"] = disabled
    # Lake's automatic setup-file forks from a running file worker and can
    # start a rebuild. The batch lease already produced every local import.
    # Use leanclient's explicit server command and public shared-client API,
    # so there is no build subprocess or fallback to a second server.
    project = tomllib.loads(Path("lakefile.toml").read_text())
    args = project["moreServerArgs"]
    if args != ["-M", "4096", "-j", "2"]:
        raise ValueError("unexpected server arguments")
    os.environ.update(LAKE="/opt/no-dependency-builds", PATH="/usr/bin:/bin")
    client = AsyncLeanLSPClient(
        "/workspace",
        max_workers=1,
        server_command=["/opt/lean/bin/lean", "--server", *args, "-Dserver.reportDelayMs=0"],
    )
    await client.start()
    try:
        client_utils.attach_shared_client("/workspace", client)
        await server.create_server().run_stdio_async()
    finally:
        await client_utils.detach_shared_client("/workspace")
        await client.close()
    return 0


def main() -> int:
    if sys.argv[1:] == ["--screen"]:
        files = json.load(sys.stdin)
        json.dump(screen_files(files), sys.stdout, ensure_ascii=False, separators=(",", ":"))
        return 0
    if len(sys.argv) == 3 and sys.argv[1] == "--serve":
        return asyncio.run(serve(sys.argv[2]))
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
