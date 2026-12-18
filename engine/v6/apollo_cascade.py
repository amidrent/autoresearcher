"""APOLLO-style Cheap-First Tactic Repair Cascade for Lean 4.

Attempts deterministic tactics in strictly escalating cost order:
    rfl -> simp -> omega -> ring -> norm_num -> positivity -> linarith -> nlinarith
    -> grind -> decide -> aesop
before escalating any remaining sorry holes to an optional LLM repair callback.
Every candidate Lean execution is screened by the pre-compile forbidden-meta checker
and executed strictly inside the minimal-root `bwrap` sandbox (`engine/v6/sandbox.py`).
Records attempts, hits, hit rate, REPL latency, and sorry burn directly to SQLite + JSONL telemetry.
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import stat
import sys
import tempfile
import time
from collections.abc import Callable
from typing import Any

from engine.v6.lean_lsp import (
    check_lean_file,
    extract_sorry_holes,
    find_lean_root,
    strip_comments_preserve_offsets,
)
from engine.v6.path_guard import reject_symlink_chain
from engine.v6.sandbox import (
    SandboxError,
    SandboxSpec,
    SandboxTimeoutError,
    StaticForbiddenError,
    assert_static_safe,
    collect_mathlib_olean_dirs,
    resolve_lean_toolchain,
    resolve_sandboxed_lean_context,
    run_sandboxed_tool,
)

CHEAP_TACTIC_CASCADE: tuple[str, ...] = (
    "rfl",
    "simp",
    "omega",
    "ring",
    "norm_num",
    "positivity",
    "linarith",
    "nlinarith",
    "grind",
    "decide",
    "aesop",
)
_CHEAP_TACTIC_SET = frozenset(CHEAP_TACTIC_CASCADE)

# Lean 4 macro inserted ONLY in a temporary scratch copy AFTER pre-compile screening
# to probe all sorry holes in a single Mathlib-warm sandboxed Lean process while
# preserving strict escalating cost order.
PROBE_MACRO_PREAMBLE = """
open Lean Elab Tactic in
elab "apollo_probe_" idx:num : tactic => do
  let tactics : List (String × TSyntax `tactic) := [
    ("rfl",       ← `(tactic| rfl)),
    ("simp",      ← `(tactic| simp)),
    ("omega",     ← `(tactic| omega)),
    ("ring",      ← `(tactic| ring)),
    ("norm_num",  ← `(tactic| norm_num)),
    ("positivity", ← `(tactic| positivity)),
    ("linarith",  ← `(tactic| linarith)),
    ("nlinarith", ← `(tactic| nlinarith)),
    ("grind",     ← `(tactic| grind)),
    ("decide",    ← `(tactic| decide)),
    ("aesop",     ← `(tactic| aesop))
  ]
  let mut attempts : Nat := 0
  let mut solved := false
  for (name, stx) in tactics do
    attempts := attempts + 1
    let saved ← saveState
    try
      evalTactic stx
      if (← getUnsolvedGoals).isEmpty then
        logInfo m!"APOLLO_HIT:{idx.getNat}:{name}:{attempts}"
        solved := true
        break
      else
        restoreState saved
    catch _ =>
      restoreState saved
  unless solved do
    logInfo m!"APOLLO_MISS:{idx.getNat}:{attempts}"
    evalTactic (← `(tactic| sorry))
"""


_POSITIVITY = "Mathlib.Tactic.Positivity"
_LINE_END = re.compile(r"[ \t]*\r?\n")
_HEADER = re.compile(
    r"\s*(module\b|prelude\b|(?:(?:public|private)\s+)?(?:meta\s+)?import\s+"
    r"(?:all\s+)?([\w'.]+))"
)


def _with_imports(source: str, required: tuple[str, ...], macro: str = "") -> str:
    """Move only real header commands ahead of module docs, never text inside docs."""
    masked = strip_comments_preserve_offsets(source)
    commands, rest, modules = [], [], set()
    pos = 0
    while match := _HEADER.match(masked, pos):
        rest.append(source[pos : match.start(1)])
        commands.append(source[match.start(1) : match.end(1)] + "\n")
        modules.add(match[2])
        pos = match.end()
        if end := _LINE_END.match(source, pos):
            pos = end.end()
    commands.extend(f"import {name}\n" for name in required if name not in modules)
    return "".join(commands) + macro + "".join(rest) + source[pos:]


def _insert_probe_preamble(source: str) -> str:
    imports = (
        "Lean",
        "Mathlib.Tactic.Ring",
        "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.NormNum",
        _POSITIVITY,
        "Aesop",
    )
    return _with_imports(source, imports, PROBE_MACRO_PREAMBLE + "\n")


def _repaired(source: str, winners: dict[int, str]) -> str:
    repaired_src = _replace_holes(source, winners)
    if "positivity" in winners.values():
        repaired_src = _with_imports(repaired_src, (_POSITIVITY,))
    return repaired_src


def _replace_holes(source: str, replacements: dict[int, str]) -> str:
    holes = extract_sorry_holes(source)
    masked = strip_comments_preserve_offsets(source)
    out = source
    for hole in reversed(holes):
        rep = replacements.get(hole.index)
        if rep is not None:
            # A proof term `:= sorry` needs a tactic block; `:= by sorry` does not.
            if (rep in _CHEAP_TACTIC_SET or rep.startswith("apollo_probe_ ")) and masked[
                : hole.start_offset
            ].rstrip().endswith(":="):
                rep = "by " + rep
            out = out[: hole.start_offset] + rep + out[hole.end_offset :]
    return out


def _run_batched_probe(
    source: str,
    *,
    lean_root: pathlib.Path | None = None,
    timeout: float = 120.0,
    bwrap_override: str | pathlib.Path | None = None,
) -> tuple[dict[int, str], int, int, float]:
    """Screen `source` and try the cascade in one sandboxed Lean invocation."""
    assert_static_safe(source, allow_sorry=True, label="apollo_probe_input")
    holes = extract_sorry_holes(source)
    if not holes:
        return {}, 0, 0, 0.0
    valid_hole_indices = {h.index for h in holes}
    probe_map = {h.index: f"apollo_probe_ {h.index}" for h in holes}
    probed_body = _replace_holes(source, probe_map)
    probed_src = _insert_probe_preamble(probed_body)

    root = find_lean_root(lean_root)
    ctx = resolve_sandboxed_lean_context(root, bwrap_override=bwrap_override)

    with tempfile.TemporaryDirectory(prefix="ar-v6-apollo-") as stage_root_str:
        stage_root = pathlib.Path(stage_root_str)
        src_dir = stage_root / "src"
        tmp_dir = stage_root / "tmp"
        src_dir.mkdir(parents=True, exist_ok=True)
        tmp_dir.mkdir(parents=True, exist_ok=True)
        probe_file = src_dir / "ApolloProbe.lean"
        probe_file.write_text(probed_src, encoding="utf-8")

        spec = SandboxSpec(
            work_dir=str(tmp_dir),
            tmp_dir=str(tmp_dir),
            lean_path=ctx.lean_path,
            sysroot=ctx.sysroot,
            lean_root=str(root),
            ro_binds=(*ctx.ro_binds, str(src_dir)),
            rw_binds=(str(tmp_dir),),
        )
        t0 = time.perf_counter()
        try:
            res = run_sandboxed_tool(
                spec,
                ctx.lean_bin,
                [str(probe_file)],
                timeout=timeout,
                bwrap_override=bwrap_override,
            )
        except SandboxTimeoutError:
            latency_ms = round((time.perf_counter() - t0) * 1000.0, 2)
            return {}, 0, 0, latency_ms
        latency_ms = res.elapsed_ms

    if res.output_truncated:
        return {}, 0, 0, latency_ms

    return _probe_hits(res.stdout + "\n" + res.stderr, valid_hole_indices, latency_ms)


def _probe_hits(
    combined: str, valid_hole_indices: set[int], latency_ms: float
) -> tuple[dict[int, str], int, int, float]:
    winners: dict[int, str] = {}
    attempts = 0
    hits = 0
    for m in re.finditer(r"APOLLO_HIT:(\d+):([a-z_]+):(\d+)", combined):
        h_idx = int(m.group(1))
        tac = m.group(2)
        att = int(m.group(3))
        if h_idx not in valid_hole_indices or tac not in _CHEAP_TACTIC_SET:
            continue
        if h_idx not in winners:
            winners[h_idx] = tac
            attempts += att
            hits += 1
    for m in re.finditer(r"APOLLO_MISS:(\d+):(\d+)", combined):
        h_idx = int(m.group(1))
        if h_idx in valid_hole_indices:
            attempts += int(m.group(2))
    return winners, hits, attempts, latency_ms


def _run_sequential_fallback(
    source: str,
    hole_indices: list[int],
    *,
    lean_root: pathlib.Path | None = None,
    timeout: float = 120.0,
    bwrap_override: str | pathlib.Path | None = None,
) -> tuple[dict[int, str], int, int, float]:
    """Deterministic fallback trying each tactic individually inside bwrap (SEC-18).

    Iteratively updates `current` after each accepted hole AND requires a strict
    decrease in remaining sorry count before accepting any fallback step.
    """
    assert_static_safe(source, allow_sorry=True, label="apollo_fallback_input")
    winners: dict[int, str] = {}
    attempts = 0
    hits = 0
    total_ms = 0.0
    current = source
    remaining_orig = [h.index for h in extract_sorry_holes(current)]

    for h_idx in hole_indices:
        if h_idx not in remaining_orig:
            continue
        pos_in_current = remaining_orig.index(h_idx)
        before_sorry = len(remaining_orig)
        for tac in CHEAP_TACTIC_CASCADE:
            attempts += 1
            cand = _repaired(current, {pos_in_current: tac})
            after_sorry = len(extract_sorry_holes(cand))
            if after_sorry >= before_sorry:
                continue
            with tempfile.TemporaryDirectory(prefix="ar-v6-apollo-seq-") as tmp:
                f = pathlib.Path(tmp) / "Candidate.lean"
                f.write_text(cand, encoding="utf-8")
                res = check_lean_file(
                    f,
                    lean_root=lean_root,
                    timeout=timeout,
                    allow_sorry=True,
                    bwrap_override=bwrap_override,
                )
            total_ms += float(res["elapsed_ms"])
            has_err = any(d.get("severity") == "error" for d in res["diagnostics"])
            if res["ok"] and not has_err and after_sorry < before_sorry:
                winners[h_idx] = tac
                hits += 1
                current = cand
                remaining_orig.pop(pos_in_current)
                break
    return winners, hits, attempts, round(total_ms, 2)


def repair_file(
    input_path: pathlib.Path,
    output_path: pathlib.Path,
    *,
    lean_root: pathlib.Path | None = None,
    telemetry_db: pathlib.Path | None = None,
    run_id: str = "apollo-repair",
    track: str = "track0",
    problem_id: str = "",
    wave: int = 1,
    stage: str = "apollo_repair",
    timeout: float = 120.0,
    bwrap_override: str | pathlib.Path | None = None,
    llm_callback: Callable[[str, int, str], str | None] | None = None,
) -> dict[str, Any]:
    """Repair sorry holes using sandboxed APOLLO cheap-first tactic cascade."""
    reject_symlink_chain(input_path, "input_file")
    reject_symlink_chain(output_path, "output_file")
    if telemetry_db is not None:
        reject_symlink_chain(telemetry_db, "telemetry_db")
    source = input_path.read_text(encoding="utf-8")
    # Screen untrusted input BEFORE invoking any Lean subprocess or writing output.
    assert_static_safe(source, allow_sorry=True, label=str(input_path))

    initial_holes = extract_sorry_holes(source)
    sorry_before = len(initial_holes)
    loc_before = len(source.splitlines())
    repair_rounds = 0

    winners, hits, attempts, probe_ms = _run_batched_probe(
        source,
        lean_root=lean_root,
        timeout=timeout,
        bwrap_override=bwrap_override,
    )
    if sorry_before > 0:
        repair_rounds += 1

    # Fallback sequential cascade ONLY if batched probe failed to run (attempts == 0).
    unresolved = [h.index for h in initial_holes if h.index not in winners]
    fallback_ms = 0.0
    if unresolved and not winners and attempts == 0:
        seq_w, seq_h, seq_a, fallback_ms = _run_sequential_fallback(
            source,
            unresolved,
            lean_root=lean_root,
            timeout=timeout,
            bwrap_override=bwrap_override,
        )
        winners.update(seq_w)
        hits += seq_h
        attempts += seq_a
        unresolved = [h.index for h in initial_holes if h.index not in winners]
        repair_rounds += 1

    # Optional LLM escalation strictly after cheap deterministic tactics are exhausted.
    llm_escalations = 0
    if unresolved and llm_callback is not None:
        repair_rounds += 1
        for h_idx in list(unresolved):
            hole = initial_holes[h_idx]
            suggestion = llm_callback(source, hole.line, hole.context_line)
            if suggestion:
                assert_static_safe(suggestion, allow_sorry=True, label="apollo_llm_suggestion")
                llm_escalations += 1
                winners[h_idx] = suggestion
        unresolved = [h.index for h in initial_holes if h.index not in winners]

    repaired_src = _repaired(source, winners)
    assert_static_safe(repaired_src, allow_sorry=True, label=str(output_path))
    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(repaired_src, encoding="utf-8")

    verify_res = check_lean_file(
        output_path,
        lean_root=lean_root,
        timeout=timeout,
        allow_sorry=True,
        bwrap_override=bwrap_override,
    )
    sorry_after = len(extract_sorry_holes(repaired_src))
    loc_after = len(repaired_src.splitlines())
    total_latency_ms = round(probe_ms + fallback_ms + float(verify_res["elapsed_ms"]), 2)
    hit_rate = round(hits / attempts, 6) if attempts > 0 else 0.0
    compiled_ok = bool(verify_res["ok"]) and sorry_after == 0

    result = {
        "input_file": str(input_path),
        "output_file": str(output_path),
        "sorry_before": sorry_before,
        "sorry_after": sorry_after,
        "sorry_velocity": float(sorry_before - sorry_after),
        "tactic_cascade_hits": hits,
        "tactic_cascade_attempts": attempts,
        "tactic_cascade_hit_rate": hit_rate,
        "llm_escalations": llm_escalations,
        "repair_rounds": repair_rounds,
        "repl_latency_ms": total_latency_ms,
        "compiled_ok": compiled_ok,
        "partial_progress": bool(verify_res["ok"]) and 0 < sorry_after < sorry_before,
        "sandbox_enforced": bool(verify_res.get("sandbox_enforced", False)),
        "replacements": {str(k): v for k, v in sorted(winners.items())},
        "loc_before": loc_before,
        "loc_after": loc_after,
    }

    if telemetry_db is not None:
        from engine.v6.telemetry_db import log_event

        log_event(
            telemetry_db,
            {
                "run_id": run_id,
                "track": track,
                "problem_id": problem_id or input_path.stem,
                "wave": wave,
                "stage": stage or "apollo_repair",
                "lemma_name": problem_id or input_path.stem,
                "sorry_before": sorry_before,
                "sorry_after": sorry_after,
                "pass_at_k": 1.0 if compiled_ok else 0.0,
                "tactic_cascade_hits": hits,
                "tactic_cascade_attempts": attempts,
                "tactic_cascade_hit_rate": hit_rate,
                "repl_latency_ms": total_latency_ms,
                "repair_rounds": repair_rounds,
                # P1-10: APOLLO compilation is NOT full zero-drift `ar-v6 verify` confirmation!
                "comparator_pass": False,
                "loc_before": loc_before,
                "loc_after": loc_after,
                "notes": f"cascade_replacements={json.dumps(result['replacements'])}",
            },
        )
    return result


_MODULE_PART = re.compile(r"[A-Za-z_][A-Za-z0-9_']*\Z")


def _branch_read(path: pathlib.Path) -> tuple[str, tuple[int, int, int]]:
    """Read one owned single-link file using a non-following descriptor walk."""
    path = path.absolute()
    if ".." in path.parts:
        raise ValueError("relative traversal in branch")
    flags = os.O_NOFOLLOW | os.O_NONBLOCK | os.O_RDONLY
    parent = os.open("/", flags | os.O_DIRECTORY)
    try:
        for part in path.parts[1:-1]:
            child = os.open(part, flags | os.O_DIRECTORY, dir_fd=parent)
            os.close(parent)
            parent = child
            st = os.fstat(parent)
            if (
                st.st_uid not in (0, os.geteuid())
                or st.st_mode & 2
                and not st.st_mode & stat.S_ISVTX
            ):
                raise ValueError("unsafe branch ancestor")
        fd = os.open(path.name, flags, dir_fd=parent)
        with os.fdopen(fd, "rb") as stream:
            st = os.fstat(fd)
            if (
                not stat.S_ISREG(st.st_mode)
                or st.st_nlink != 1
                or st.st_uid != os.geteuid()
                or st.st_size > 32 << 20
            ):
                raise ValueError("unsafe branch source")
            data = stream.read(st.st_size + 1)
            if (
                len(data) != st.st_size
                or os.fstat(fd).st_ctime_ns != st.st_ctime_ns
                or not os.path.samestat(st, path.lstat())
            ):
                raise ValueError("replaced branch source")
            return data.decode(), (st.st_dev, st.st_ino, st.st_ctime_ns)
    finally:
        os.close(parent)


def _branch_snapshot(challenge: pathlib.Path, solution: pathlib.Path) -> dict:
    reject_symlink_chain(solution, "solution_root")
    if not solution.is_dir() or solution.stat().st_uid != os.geteuid():
        raise ValueError("invalid Solution root")
    files = {"Challenge.lean": _branch_read(challenge)}
    for path in sorted(solution.rglob("*")):
        if path.is_symlink():
            raise ValueError("symlink in Solution")
        if path.is_dir():
            continue
        rel = path.relative_to(solution)
        if (
            path.suffix != ".lean"
            or path.name.lower() == "challenge.lean"
            or not all(_MODULE_PART.fullmatch(p) for p in rel.with_suffix("").parts)
        ):
            raise ValueError("invalid Solution module")
        files["Solution/" + rel.as_posix()] = _branch_read(path)
    for name, (text, _) in files.items():
        assert_static_safe(text, allow_sorry=name != "Challenge.lean", label=name)
        assert_static_safe(
            strip_comments_preserve_offsets(text), allow_sorry=name != "Challenge.lean", label=name
        )
    return files


def _branch_order(files: dict) -> tuple[list[str], bool]:
    pending = {}
    nested_solution = False
    for name, (text, _) in files.items():
        masked = strip_comments_preserve_offsets(text)
        deps = set()
        pos = 0
        while match := _HEADER.match(masked, pos):
            mod = match[2] or ""
            if mod == "Solution" or mod.startswith("Solution."):
                nested_solution |= mod == "Solution.Solution"
                dep = (
                    "Solution/Solution.lean"
                    if mod == "Solution"
                    else mod.replace(".", "/") + ".lean"
                )
                if dep not in files or name == "Challenge.lean":
                    raise ValueError("missing or invalid local import")
                deps.add(dep)
            pos = match.end()
        if name != "Challenge.lean":
            pending[name] = deps
    order = ["Challenge.lean"]
    while pending:
        ready = sorted(name for name, deps in pending.items() if deps.issubset(order))
        if not ready:
            raise ValueError("cyclic Solution imports")
        for name in ready:
            order.append(name)
            del pending[name]
    return order, nested_solution


class _BranchBuild:
    """One private build tree; Challenge is writable only during its own compilation."""

    def __init__(self, stage: pathlib.Path, root: pathlib.Path, deadline: float) -> None:
        self.deadline = deadline
        self.src = stage / "src"
        self.challenge = stage / "challenge"
        self.modules = stage / "modules"
        self.tmp = stage / "tmp"
        for directory in (self.src, self.challenge, self.modules, self.tmp):
            directory.mkdir()
        self.root = root
        self.bin, tc = resolve_lean_toolchain(root)
        pin = (root / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
        if not tc or pathlib.Path(tc).name != pin or pathlib.Path(tc).parent.name != "toolchains":
            raise SandboxError("untrusted Lean toolchain")
        self.sysroot = tc
        libs = collect_mathlib_olean_dirs(root)
        lake = root / ".lake"
        for path in [pathlib.Path(tc), lake, *map(pathlib.Path, libs)]:
            if path != pathlib.Path(tc) and not path.is_relative_to(lake):
                raise SandboxError("untrusted Lean library")
            st = path.stat()
            if path.resolve() != path or st.st_mode & 2 or st.st_uid not in (0, os.geteuid()):
                raise SandboxError("unsafe Lean runtime")
        self.binds = (tc, *libs, str(self.src))
        self.lean_path = os.pathsep.join(
            [str(self.challenge), str(self.modules), *libs, tc + "/lib/lean"]
        )

    def run(self, name: str, text: str, *, probe: bool = False):
        src = self.src / name
        src.parent.mkdir(exist_ok=True, parents=True)
        src.write_text(text, encoding="utf-8")
        base = self.challenge if name == "Challenge.lean" else self.modules
        olean = (base / name).with_suffix(".olean")
        olean.parent.mkdir(exist_ok=True, parents=True)
        ro = list(self.binds)
        if base != self.challenge:
            ro.append(str(self.challenge))
        rw = [str(self.tmp)]
        args = ["--root=" + str(self.src), "-j", "2"]
        if probe:
            ro.append(str(self.modules))
        else:
            rw.append(str(base))
            args.extend(["-o", str(olean)])
        spec = SandboxSpec(
            work_dir=str(self.src),
            tmp_dir=str(self.tmp),
            lean_path=self.lean_path,
            sysroot=self.sysroot,
            lean_root=str(self.root),
            ro_binds=tuple(ro),
            rw_binds=tuple(rw),
            lean_num_threads="2",
        )
        remaining = self.deadline - time.monotonic()
        if remaining <= 0:
            raise SandboxTimeoutError("branch repair deadline expired")
        result = run_sandboxed_tool(spec, self.bin, [*args, str(src)], timeout=remaining)
        if not result.sandbox_enforced or result.output_truncated:
            raise SandboxError("missing or incomplete sandbox result")
        if not probe and not result.returncode:
            st = olean.lstat()
            if not stat.S_ISREG(st.st_mode) or st.st_nlink != 1 or not 0 < st.st_size <= 128 << 20:
                raise SandboxError("missing or invalid compiled module")
        return result


def _publish_branch(path: pathlib.Path, repaired: str) -> None:
    reject_symlink_chain(path, "output_file")
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        _branch_read(path)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        tmp = pathlib.Path(f.name)
        f.write(repaired.encode())
    try:
        tmp.replace(path)
    finally:
        tmp.unlink(missing_ok=True)


def repair_branch_file(
    input_path: pathlib.Path,
    output_path: pathlib.Path,
    *,
    challenge_path: pathlib.Path,
    solution_root: pathlib.Path,
    lean_root: pathlib.Path | None = None,
    timeout: float = 90.0,
) -> dict[str, Any]:
    """Repair a controller-screened snapshot under the caller's batch lease.

    Only the clean recompilation (never the probe) may publish source. A branch
    with holes in *any* module is not compiled_ok, even when this file is fixed.
    """
    if not 0 < timeout <= 90:
        raise ValueError("branch timeout outside (0,90]")
    started = time.monotonic()
    solution = solution_root.absolute()
    target = "Solution/" + input_path.absolute().relative_to(solution).as_posix()
    out = output_path.absolute()
    reject_symlink_chain(out, "output_file")
    if (
        ".." in out.parts
        or out == challenge_path.absolute()
        or out.is_relative_to(solution)
        and out != input_path.absolute()
    ):
        raise ValueError("output overlaps immutable branch input")
    files = _branch_snapshot(challenge_path, solution)
    if target not in files:
        raise ValueError("input is not a Solution module")
    order, nested_solution = _branch_order(files)
    source = files[target][0]
    holes = extract_sorry_holes(source)
    total = sum(len(extract_sorry_holes(text)) for text, _ in files.values())
    winners, attempts, hits = {}, 0, 0
    repaired_src = source
    result = {
        "compiled_ok": False,
        "partial_progress": False,
        "sandbox_enforced": False,
        "input_file": str(input_path),
        "output_file": str(output_path),
        "sorry_before": total,
        "sorry_after": total,
        "replacements": {},
    }
    with tempfile.TemporaryDirectory(prefix="ar-apollo-branch-") as tmp:
        build = _BranchBuild(pathlib.Path(tmp), find_lean_root(lean_root), started + timeout)
        for name in order:
            text = files[name][0]
            # Match verifier.buildSolutionEntries without changing evidence paths.
            staged = (
                "Solution.lean" if name == "Solution/Solution.lean" and not nested_solution else name
            )
            if name == target and holes:
                probes = {h.index: f"apollo_probe_ {h.index}" for h in holes}
                probe_src = _insert_probe_preamble(_replace_holes(source, probes))
                probe = build.run(staged, probe_src, probe=True)
                winners, hits, attempts, _ = _probe_hits(
                    probe.stdout + "\n" + probe.stderr, set(probes), probe.elapsed_ms
                )
                repaired_src = text = _repaired(source, winners)
                assert_static_safe(text, allow_sorry=True, label=target)
            check = build.run(staged, text)
            result["sandbox_enforced"] = check.sandbox_enforced
            if check.returncode != 0:
                result.update(failed_module=name, diagnostics=(check.stdout + check.stderr)[:4096])
                return result
    after = total - len(holes) + len(extract_sorry_holes(repaired_src))
    if files != _branch_snapshot(challenge_path, solution):
        raise ValueError("concurrent branch edit")
    _publish_branch(out, repaired_src)
    result.update(
        compiled_ok=after == 0,
        partial_progress=0 < after < total,
        sorry_after=after,
        sorry_velocity=total - after,
        tactic_cascade_hits=hits,
        tactic_cascade_attempts=attempts,
        replacements={str(k): v for k, v in sorted(winners.items())},
        repl_latency_ms=round((time.monotonic() - started) * 1000, 2),
    )
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description="APOLLO cheap-first Lean 4 tactic repair cascade.")
    parser.add_argument("--file", required=True, type=pathlib.Path)
    parser.add_argument("--out", required=True, type=pathlib.Path)
    parser.add_argument("--lean-root", type=pathlib.Path, default=None)
    parser.add_argument("--telemetry-db", type=pathlib.Path, default=None)
    parser.add_argument("--run-id", default="apollo-repair")
    parser.add_argument("--track", default="track0")
    parser.add_argument("--problem-id", default="")
    parser.add_argument("--wave", type=int, default=1)
    parser.add_argument("--stage", default="apollo_repair")
    parser.add_argument("--challenge", type=pathlib.Path)
    parser.add_argument("--solution-root", type=pathlib.Path)
    parser.add_argument("--timeout", type=float)
    args = parser.parse_args()

    try:
        if args.challenge or args.solution_root:
            if not args.challenge or not args.solution_root:
                parser.error("--challenge and --solution-root must be supplied together")
            res = repair_branch_file(
                args.file,
                args.out,
                challenge_path=args.challenge,
                solution_root=args.solution_root,
                lean_root=args.lean_root,
                timeout=90.0 if args.timeout is None else args.timeout,
            )
        else:
            res = repair_file(
                args.file,
                args.out,
                lean_root=args.lean_root,
                telemetry_db=args.telemetry_db,
                run_id=args.run_id,
                track=args.track,
                problem_id=args.problem_id,
                wave=args.wave,
                stage=args.stage,
                timeout=120.0 if args.timeout is None else args.timeout,
            )
    except (StaticForbiddenError, SandboxError, ValueError, OSError) as exc:
        print(f"APOLLO_REJECTED: {exc}", file=sys.stderr)
        return 1

    print(json.dumps(res, indent=2))
    return 0 if res["compiled_ok"] or args.challenge and res["partial_progress"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
