"""Bounded Lean exploration followed by one combined Zero-Drift verification.

Single-file trials are hints only. Standalone compression publishes only the
verified prefix. Stage 4.5 instead hands private snapshots to the Go controller,
which owns the batch lease, verifier.Verify, anti-golf gate and publication.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable
from typing import Any

from engine.v6.path_guard import reject_symlink_chain
from engine.v6.sandbox import (
    SandboxError,
    SandboxSpec,
    SandboxTimeoutError,
    StaticForbiddenError,
    assert_static_safe,
    resolve_sandboxed_lean_context,
    run_sandboxed_tool,
    strip_lean_comments_and_strings,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]


def _stage1_prune_unused_bindings(src: str) -> str:
    """Prune local `have name ...` / `let name ...` bindings unused in the rest of their declaration."""
    lines = src.splitlines()
    decl_starts = [
        i
        for i, ln in enumerate(lines)
        if re.match(r"^(?:theorem|lemma|def|private\s+lemma|private\s+theorem)\b", ln.strip())
    ]
    if not decl_starts:
        decl_starts = [0]
    decl_ranges: list[tuple[int, int]] = []
    for idx, start in enumerate(decl_starts):
        end = decl_starts[idx + 1] if idx + 1 < len(decl_starts) else len(lines)
        decl_ranges.append((start, end))

    drop_indices: set[int] = set()
    for start, end in decl_ranges:
        for i in range(start, end):
            m = re.match(r"^\s+(?:have|let)\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::|=|:=)", lines[i])
            if not m:
                continue
            ident = m.group(1)
            if lines[i].rstrip().endswith("by") or lines[i].rstrip().endswith(":="):
                continue
            tail = "\n".join(lines[i + 1 : end])
            has_ctx_tactic = bool(
                re.search(r"\b(?:linarith|nlinarith|omega|simp|aesop|assumption|contradiction|grind)\b", tail)
            )
            if has_ctx_tactic and not ident.startswith("_"):
                continue
            if not re.search(rf"(?<![A-Za-z0-9_']){re.escape(ident)}(?![A-Za-z0-9_'])", tail):
                drop_indices.add(i)

    kept = [ln for i, ln in enumerate(lines) if i not in drop_indices]
    collapsed: list[str] = []
    for ln in kept:
        if ln.strip() == "" and collapsed and collapsed[-1].strip() == "":
            continue
        collapsed.append(ln)
    return "\n".join(collapsed).rstrip() + "\n"


def _stage2_simplify_tactics(src: str) -> str:
    """Collapse redundant simp steps and trivial two-line `:= by\\n  <single>` proofs."""
    out = re.sub(r"\bsimp\s*;\s*simp\b", "simp", src)
    out = re.sub(r"(?m)^\s*simp only \[\]\s*\n", "", out)
    def shorten(match: re.Match[str]) -> str:
        prefix, tactic = match.groups()
        if ";" in tactic or "--" in tactic:
            return match[0]
        proof = tactic[6:] if tactic.startswith("exact ") else "by " + tactic
        line = prefix + ":= " + proof
        return line + "\n" if len(line) <= 120 else match[0]

    return re.sub(
        r"(?m)^([^\n]*):=[ \t]*by\n[ \t]+(exact [^\n]+|ring|omega|linarith|nlinarith|rfl|simp|norm_num)\n"
        r"(?=\s*\n|\s*end\b|\s*/--|\s*(?:theorem|lemma|def)\b|\Z)",
        shorten,
        out,
    )


def _stage3_coalesce_rewrites(src: str) -> str:
    """Merge consecutive identical-indent `rw [a]` + `rw [b]` lines into `rw [a, b]`."""
    lines = src.splitlines()
    out: list[str] = []
    i = 0
    while i < len(lines):
        m1 = re.match(r"^([ \t]+)rw \[([^\[\]\n]+)\]\s*$", lines[i])
        if m1 and i + 1 < len(lines):
            indent = m1.group(1)
            m2 = re.match(rf"^{re.escape(indent)}rw \[([^\[\]\n]+)\]\s*$", lines[i + 1])
            if m2:
                combined = f"{indent}rw [{m1.group(2).strip()}, {m2.group(1).strip()}]"
                if len(combined) <= 120:
                    out.append(combined)
                    i += 2
                    continue
        out.append(lines[i])
        i += 1
    return "\n".join(out).rstrip() + "\n"


Trial = Callable[[str], bool]


def stage2b_tactic_chain_simplify(src: str, trial: Trial) -> str:
    """Remove intermediate tactic steps, never join tactics with semicolons."""
    lines = src.splitlines(keepends=True)
    code = strip_lean_comments_and_strings(src, preserve_offsets=True).splitlines()
    for i in reversed(range(len(lines) - 1)):
        line, following = lines[i].rstrip(), lines[i + 1].rstrip()
        if not line.strip() or code[i].rstrip() != line or code[i + 1].rstrip() != following:
            continue
        indent = line[:len(line) - len(line.lstrip())]
        alias = re.fullmatch(r"have\s+([\w']+)\s*(?::[^=]*)?:=\s*(.+)", line.strip())
        if alias and following == indent + "exact " + alias[1]:
            step = "exact " + alias[2]
        elif line.strip() in {"simp", "simp_all", "ring_nf", "norm_num", "dsimp"} and (
            following == line or following == indent + "rfl"
        ):
            step = line.strip()
        elif re.fullmatch(r"apply [\w'.]+", line.strip()) and re.fullmatch(
            re.escape(indent) + r"exact [\w'.]+", following
        ):
            step = "exact " + line.strip()[6:] + " " + following.split()[-1]
        else:
            continue
        if len(indent + step) > 120 or ";" in step:
            continue
        replacement = [indent + step + "\n"]
        if trial("".join(lines[:i] + replacement + lines[i + 2:])):
            lines[i:i + 2] = replacement
            code[i:i + 2] = [indent + step]
    return "".join(lines)


_PRIVATE = re.compile(r"^(\s*)private\s+(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+([\w']+)(?![\w'.])")


def stage4_prune_dead_private_decls(src: str, trial: Trial) -> str:
    """Consider whole private commands only; implicit uses must survive a trial."""
    lines = src.splitlines(keepends=True)
    code = strip_lean_comments_and_strings(src, preserve_offsets=True).splitlines()
    for i in reversed(range(len(code))):
        match = _PRIVATE.match(code[i])
        if not match or (i and lines[i - 1].lstrip().startswith(("@[", "/--"))):
            continue
        end = i + 1
        while end < len(code) and (not code[end].strip() or len(code[end]) - len(code[end].lstrip()) > len(match[1])):
            end += 1
        while end > i + 1 and not code[end - 1].strip():
            end -= 1
        rest = "\n".join(code[:i] + code[end:])
        if re.search(rf"(?<![\w']){re.escape(match[2])}(?![\w'])", rest):
            continue
        candidate = "".join(lines[:i] + lines[end:])
        if candidate.strip() and trial(candidate):
            del lines[i:end]
            del code[i:end]
    return "".join(lines)


def stage5_prune_unused_imports(src: str, trial: Trial) -> str:
    """Try removing one import or repeated open at a time on the last success."""
    lines = src.splitlines(keepends=True)
    code = strip_lean_comments_and_strings(src, preserve_offsets=True).splitlines()
    seen: set[str] = set()
    remove = []
    for i, line in enumerate(code):
        word = line.strip()
        if re.fullmatch(r"import\s+[\w.']+", word) and word.split()[1] != "Challenge":
            remove.append(i)
        if word.startswith("open ") and not word.endswith(" in"):
            if word in seen:
                remove.append(i)
            seen.add(word)
    for i in reversed(remove):
        if trial("".join(lines[:i] + lines[i + 1:])):
            del lines[i]
    return "".join(lines)


class _LeanTrials:
    """Lazy dependency compilation. Each trial sees read-only source and oleans."""

    def __init__(self, root: pathlib.Path, challenge: pathlib.Path, scratch: pathlib.Path, deadline: float):
        self.root = root
        self.challenge = challenge
        self.scratch = scratch
        self.deadline = deadline
        self.context = None
        self.cache: dict[tuple[str, bytes, tuple[pathlib.Path, ...]], pathlib.Path] = {}
        self.libs: dict[str, pathlib.Path] = {}
        self.disabled = False

    def check(self, solution: pathlib.Path, file: pathlib.Path, src: str) -> bool:
        if self.disabled or time.monotonic() >= self.deadline:
            return False
        try:
            self.libs.clear()
            files = {"Challenge": self.challenge}
            if solution.is_dir():
                files.update({"Solution." + ".".join(p.relative_to(solution).with_suffix("").parts): p
                              for p in solution.rglob("*.lean")})
                name = "Solution." + ".".join(file.relative_to(solution).with_suffix("").parts)
            else:
                name = "Solution"
            return self._compile(name, src, files, (), False) is not None
        except (SandboxTimeoutError, StaticForbiddenError):
            return False
        except (OSError, SandboxError):
            self.disabled = True
        return False

    def _compile(self, name: str, src: str, files: dict[str, pathlib.Path],
                 stack: tuple[str, ...], dependency: bool) -> pathlib.Path | None:
        if name in stack or len(stack) >= 256 or not re.fullmatch(r"[\w']+(?:\.[\w']+)*", name):
            return None
        if name in self.libs:
            return self.libs[name]
        assert_static_safe(src, label=name, allow_sorry=False)
        imports = re.findall(r"(?m)^\s*(?:public\s+)?import\s+([^\n]+)", strip_lean_comments_and_strings(src))
        dependencies = []
        for mod in (m for line in imports for m in line.split() if m in files):
            lib = self._compile(mod, files[mod].read_text(encoding="utf-8"), files, (*stack, name), True)
            if lib is None:
                return None
            dependencies.append(lib)
        # A source-identical sibling must be recompiled when an import changes.
        key = (name, hashlib.sha256(src.encode()).digest(), tuple(dependencies))
        if dependency and key in self.cache:
            self.libs[name] = self.cache[key]
            return self.cache[key]
        out = self._run(name, src, dependency)
        if dependency and out is not None:
            self.cache[key] = self.libs[name] = out
        return out

    def _run(self, name: str, src: str, dependency: bool) -> pathlib.Path | None:
        if self.context is None:
            self.context = resolve_sandboxed_lean_context(self.root)
        ctx = self.context
        remaining = self.deadline - time.monotonic()
        if remaining <= 0:
            return None
        tmp = pathlib.Path(tempfile.mkdtemp(dir=self.scratch))
        source, out = tmp / "src", tmp / "out"
        out.mkdir()
        rel = pathlib.Path(*name.split("."))
        path = source / rel.with_suffix(".lean")
        path.parent.mkdir(parents=True)
        path.write_text(src, encoding="utf-8")
        libs = tuple(str(p) for p in self.libs.values())
        spec = SandboxSpec(work_dir=str(source), tmp_dir=str(out), sysroot=ctx.sysroot,
                           lean_path=os.pathsep.join((*libs, ctx.lean_path)), lean_root=str(self.root),
                           ro_binds=(*ctx.ro_binds, str(source), *libs), rw_binds=(str(out),), lean_num_threads="2")
        args = ["--root=" + str(source)]
        olean = out / rel.with_suffix(".olean")
        if dependency:
            olean.parent.mkdir(parents=True, exist_ok=True)
            args.extend(["-o", str(olean)])
        res = run_sandboxed_tool(spec, ctx.lean_bin, [*args, str(path)], timeout=min(remaining, 45.0))
        if not res.sandbox_enforced or res.returncode or res.timed_out or res.output_truncated:
            return None
        if dependency and (not olean.is_file() or olean.is_symlink()):
            return None
        return out


STAGES = (
    ("stage1_prune_unused_bindings", _stage1_prune_unused_bindings),
    ("stage2_simplify_tactics", _stage2_simplify_tactics),
    ("stage2b_tactic_chain_simplify", stage2b_tactic_chain_simplify),
    ("stage3_coalesce_rewrites", _stage3_coalesce_rewrites),
    ("stage4_prune_dead_private_decls", stage4_prune_dead_private_decls),
    ("stage5_prune_unused_imports", stage5_prune_unused_imports),
)


def _validate_no_symlinks(path: pathlib.Path, label: str) -> None:
    reject_symlink_chain(path, label)
    if path.is_symlink():
        raise ValueError(f"symlink forbidden at {label}: {path}")
    if not path.exists():
        raise FileNotFoundError(f"{label} does not exist: {path}")
    root_res = path.resolve()
    if path.is_dir():
        for dirpath, dirnames, filenames in os.walk(path, followlinks=False):
            dp = pathlib.Path(dirpath)
            if dp.is_symlink():
                raise ValueError(f"symlink directory forbidden inside {label}: {dp}")
            for name in list(dirnames) + list(filenames):
                child = dp / name
                if child.is_symlink():
                    raise ValueError(f"symlink forbidden inside {label}: {child}")
                if not child.is_dir() and (not child.is_file() or child.stat().st_nlink != 1):
                    raise ValueError(f"unsafe source in {label}: {child}")
                if not child.resolve().is_relative_to(root_res):
                    raise ValueError(f"path escape outside {label}: {child}")
    elif not path.is_file() or path.stat().st_nlink != 1:
        raise ValueError(f"{label} must be a single-link regular file or directory: {path}")


def _validate_out_path(challenge_path: pathlib.Path, solution_path: pathlib.Path, out_path: pathlib.Path) -> None:
    reject_symlink_chain(challenge_path, "challenge")
    reject_symlink_chain(solution_path, "solution")
    reject_symlink_chain(out_path, "output")
    if out_path.is_symlink():
        raise ValueError(f"output path must not be a symlink: {out_path}")
    sol_res = solution_path.resolve()
    chal_res = challenge_path.resolve()
    out_res = out_path.resolve()

    for label, ref in (("solution", sol_res), ("challenge", chal_res)):
        if out_res == ref or ref in out_res.parents or out_res in ref.parents:
            raise ValueError(f"output path {out_path} overlaps with {label} path {ref}")

    if out_path.exists():
        if out_path.is_file():
            raise ValueError(f"refusing to overwrite existing output file: {out_path}")
        if out_path.is_dir():
            if any(out_path.iterdir()):
                raise ValueError(f"refusing to overwrite populated output directory: {out_path}")
        else:
            raise ValueError(f"output path already exists and is not an empty directory: {out_path}")


def _count_dir_loc(sol_path: pathlib.Path) -> int:
    if sol_path.is_file():
        return len(sol_path.read_text(encoding="utf-8").splitlines())
    return sum(
        len(p.read_text(encoding="utf-8").splitlines())
        for p in sorted(sol_path.rglob("*.lean"))
    )


def _copy_to_scratch(src: pathlib.Path, dst: pathlib.Path) -> None:
    """Copy src into an internal temporary scratch location (never a user destination)."""
    if dst.exists():
        if dst.is_dir():
            shutil.rmtree(dst)
        else:
            dst.unlink()
    if src.is_dir():
        shutil.copytree(src, dst, symlinks=False)
    else:
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)


def _write_clean_output(src: pathlib.Path, dst: pathlib.Path) -> None:
    """Copy verified output into a previously validated clean/non-existent user output path."""
    reject_symlink_chain(dst, "output")
    if src.is_dir():
        if dst.exists():
            if any(dst.iterdir()):
                raise ValueError(f"refusing to write into non-empty output directory: {dst}")
            shutil.copytree(src, dst, symlinks=False, dirs_exist_ok=True)
        else:
            shutil.copytree(src, dst, symlinks=False)
    else:
        if dst.exists():
            raise ValueError(f"refusing to overwrite existing output path: {dst}")
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)


def _explore(challenge: pathlib.Path, solution: pathlib.Path, root: pathlib.Path,
             scratch: pathlib.Path, snapshots: pathlib.Path) -> list[tuple[str, pathlib.Path]]:
    """Retain cumulative stage boundaries for bisect, not per-edit verifier calls."""
    trials = _LeanTrials(root, challenge, scratch, time.monotonic() + 115)
    work = scratch / "working"
    _copy_to_scratch(solution, work)
    stages = []
    files = [work] if work.is_file() else sorted(work.rglob("*.lean"))
    for name, transform in STAGES:
        changed = False
        for file in files:
            before = file.read_text(encoding="utf-8")
            if transform in (stage2b_tactic_chain_simplify, stage4_prune_dead_private_decls, stage5_prune_unused_imports):
                after = transform(before, lambda text, f=file: trials.check(work, f, text))
            else:
                after = transform(before)
            if after != before:
                file.write_text(after, encoding="utf-8")
                changed = True
        if changed:
            path = snapshots / str(len(stages)) / ("Solution" if work.is_dir() else solution.name)
            _copy_to_scratch(work, path)
            stages.append((name, path))
    return stages


def _timeout_seconds(value: str | float) -> float:
    seconds = float(str(value).removesuffix("s"))
    if not math.isfinite(seconds) or not 0 < seconds <= 480:
        raise ValueError("verify timeout must be in (0, 480] seconds")
    return seconds


def controller_main() -> None:
    """Private Domain B entry point. No publication, trust directory, key or verifier access."""
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean-root", type=pathlib.Path, required=True)
    parser.add_argument("--challenge-decl", required=True)
    parser.add_argument("--verify-timeout", type=_timeout_seconds, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="explore-") as tmp:
        stages = _explore(pathlib.Path("/input/Challenge.lean"), pathlib.Path("/input/Solution"),
                          args.lean_root, pathlib.Path(tmp), pathlib.Path("/snapshots"))
    print(json.dumps([name for name, _ in stages]))


def _receipt_is_strictly_verified(receipt: dict[str, Any], target: str) -> bool:
    if not isinstance(receipt, dict):
        return False
    return (
        receipt.get("status") == "verified"
        and receipt.get("outcome", "") == ""
        and receipt.get("failure_code", "") == ""
        and receipt.get("comparator_pass") is True
        and receipt.get("leanchecker_pass") is True
        and receipt.get("sandbox_enforced") is True
        and type(receipt.get("sorry_count")) is int and receipt["sorry_count"] == 0
        and receipt.get("target_decl") == target
    )


def replay_args() -> list[str]:
    """Only forward authority flags; never override challenge, solution or receipt."""
    args = json.loads(os.environ.get("AR_V6_VERIFY_ARGS", "[]"))
    if not isinstance(args, list) or not all(isinstance(arg, str) for arg in args):
        raise ValueError("invalid verifier configuration")
    allowed = {
        "--domain", "--track", "--problem-id", "--prover-family",
        "--clearance-policy", "--clearance", "--archive-manifest", "--replay-archive",
    }
    it = iter(args)
    for option in it:
        if option not in allowed:
            raise ValueError("unexpected verifier configuration option")
        allowed.remove(option)
        if option != "--replay-archive" and next(it, None) is None:
            raise ValueError("missing verifier configuration value")
    return args


def replay_env() -> dict[str, str]:
    allowed = ("PATH", "HOME", "ELAN_HOME", "LANG", "LC_ALL", "LEAN_NUM_THREADS")
    return {key: os.environ[key] for key in allowed if key in os.environ}


def _verify_zero_drift(
    verifier_bin: pathlib.Path,
    challenge: pathlib.Path,
    solution: pathlib.Path,
    target: str,
    *,
    lean_root: pathlib.Path | None = None,
    challenge_decl: str = "",
    verify_timeout: float = 480,
) -> tuple[bool, dict[str, Any]]:
    reject_symlink_chain(verifier_bin, "verifier_bin")
    if not verifier_bin.is_file() or not os.access(verifier_bin, os.X_OK):
        return False, {"error": f"verifier binary missing or not executable: {verifier_bin}"}
    with tempfile.TemporaryDirectory(prefix="ar-v6-comp-ver-") as tmp:
        receipt_path = pathlib.Path(tmp) / "receipt.json"
        proc = subprocess.run(
            [
                str(verifier_bin),
                "verify",
                "--challenge",
                str(challenge),
                "--solution",
                str(solution),
                "--target",
                target,
                "--receipt",
                str(receipt_path),
                *(["--lean-root", str(lean_root)] if lean_root is not None else []),
                *(["--challenge-decl", challenge_decl] if challenge_decl else []),
                *replay_args(),
            ],
            env=replay_env(),
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=_timeout_seconds(verify_timeout),
        )
        receipt: dict[str, Any] = {}
        if receipt_path.is_file():
            try:
                parsed = json.loads(receipt_path.read_text(encoding="utf-8"))
                if isinstance(parsed, dict):
                    receipt = parsed
            except json.JSONDecodeError:
                receipt = {}
        ok = (
            proc.returncode == 0
            and _receipt_is_strictly_verified(receipt, target)
            and (not challenge_decl or receipt.get("challenge_decl") == challenge_decl)
        )
        return ok, receipt


def _verified_prefix(stages: list[tuple[str, pathlib.Path]], original: pathlib.Path,
                     verify: Callable[[pathlib.Path], tuple[bool, dict[str, Any]]]
                     ) -> tuple[int, dict[str, Any]]:
    """The happy path has one call. Bisect only after combined verification failed."""
    ok, receipt = verify(stages[-1][1] if stages else original)
    if ok or not stages:
        return (len(stages) if ok else -1), receipt
    low, high = 0, len(stages)
    while low + 1 < high:
        mid = (low + high) // 2
        ok, attempt = verify(stages[mid - 1][1])
        if ok:
            low, receipt = mid, attempt
        else:
            high = mid
    if low == 0:
        ok, receipt = verify(original)
        if not ok:
            return -1, receipt
    return low, receipt


def compress_solution(
    challenge_path: pathlib.Path,
    solution_path: pathlib.Path,
    target_decl: str,
    out_path: pathlib.Path,
    *,
    verifier_bin: pathlib.Path | None = None,
    telemetry_db: pathlib.Path | None = None,
    run_id: str = "compress-run",
    track: str = "track0",
    problem_id: str = "",
    lean_root: pathlib.Path | None = None,
    challenge_decl: str = "",
    verify_timeout: float = 480,
) -> dict[str, Any]:
    """Compress a Lean solution, fail-closed requiring zero-drift verification."""
    verify_timeout = _timeout_seconds(verify_timeout)
    if telemetry_db is not None:
        from engine.v6.telemetry_db import log_event
    if verifier_bin is None:
        preferred = REPO_ROOT / "bin/autoresearcher"
        verifier_bin = preferred if preferred.is_file() else (REPO_ROOT / "bin/ar-v6")
    t0 = time.perf_counter()

    _validate_no_symlinks(challenge_path, "challenge")
    if not challenge_path.is_file():
        raise ValueError(f"challenge must be a regular file: {challenge_path}")
    _validate_no_symlinks(solution_path, "solution")
    _validate_out_path(challenge_path, solution_path, out_path)
    reject_symlink_chain(verifier_bin, "verifier_bin")
    if telemetry_db is not None:
        reject_symlink_chain(telemetry_db, "telemetry_db")

    loc_before = _count_dir_loc(solution_path)

    # P0-3 fail-closed: verifier binary MUST exist and be executable before claiming success.
    if not verifier_bin.is_file() or not os.access(verifier_bin, os.X_OK):
        elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)
        result = {
            "challenge": str(challenge_path),
            "solution_in": str(solution_path),
            "solution_out": str(out_path),
            "target_decl": target_decl,
            "loc_before": loc_before,
            "loc_after": loc_before,
            "loc_saved": 0,
            "compression_ratio": 1.0,
            "applied_stages": [],
            "reverted_stages": [],
            "verified": False,
            "error": f"verifier binary missing or not executable: {verifier_bin}",
            "elapsed_ms": elapsed_ms,
            "receipt": {},
        }
        if telemetry_db is not None:
            log_event(
                telemetry_db,
                {
                    "run_id": run_id,
                    "track": track,
                    "problem_id": problem_id or target_decl,
                    "wave": 1,
                    "stage": "grh_compress",
                    "source": "compress",
                    "lemma_name": target_decl,
                    "sorry_before": 0,
                    "sorry_after": 0,
                    "pass_at_k": 0.0,
                    "repl_latency_ms": elapsed_ms,
                    "comparator_pass": False,
                    "loc_before": loc_before,
                    "loc_after": loc_before,
                    "compression_ratio": 1.0,
                    "notes": "verifier_bin_missing",
                },
            )
        return result

    def verify(path: pathlib.Path) -> tuple[bool, dict[str, Any]]:
        return _verify_zero_drift(verifier_bin, challenge_path, path, target_decl, lean_root=lean_root,
                                  challenge_decl=challenge_decl, verify_timeout=verify_timeout)

    with tempfile.TemporaryDirectory(prefix="ar-v6-compress-work-") as tmp:
        scratch = pathlib.Path(tmp)
        stages = _explore(challenge_path, solution_path, lean_root or REPO_ROOT / "verification/lean",
                          scratch, scratch / "stages")
        try:
            count, receipt = _verified_prefix(stages, solution_path, verify)
        except subprocess.TimeoutExpired:
            count, receipt = -1, {"error": "verification timed out"}
        verified = count >= 0
        applied_stages = [name for name, _ in stages[:max(count, 0)]]
        reverted_stages = [name for name, _ in stages[max(count, 0):]]
        loc_after = loc_before
        if verified:
            _write_clean_output(stages[count - 1][1] if count else solution_path, out_path)
            loc_after = _count_dir_loc(out_path)

    ratio = round(loc_after / loc_before, 6) if loc_before > 0 else 1.0
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)

    result = {
        "challenge": str(challenge_path),
        "solution_in": str(solution_path),
        "solution_out": str(out_path),
        "target_decl": target_decl,
        "loc_before": loc_before,
        "loc_after": loc_after,
        "loc_saved": loc_before - loc_after,
        "compression_ratio": ratio,
        "applied_stages": applied_stages,
        "reverted_stages": reverted_stages,
        "verified": verified,
        "elapsed_ms": elapsed_ms,
        "receipt": receipt,
    }

    if telemetry_db is not None:
        log_event(
            telemetry_db,
            {
                "run_id": run_id,
                "track": track,
                "problem_id": problem_id or target_decl,
                "wave": 1,
                "stage": "grh_compress",
                "source": "compress",
                "lemma_name": target_decl,
                "sorry_before": 0,
                "sorry_after": 0,
                "pass_at_k": 1.0 if verified else 0.0,
                "repl_latency_ms": elapsed_ms,
                "comparator_pass": bool(verified),
                "loc_before": loc_before,
                "loc_after": loc_after,
                "compression_ratio": ratio,
                "notes": f"applied={applied_stages} reverted={reverted_stages}",
            },
        )
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-Drift Lean proof compressor.")
    parser.add_argument("--lean-root", type=pathlib.Path)
    parser.add_argument("--challenge-decl", default="")
    parser.add_argument("--verify-timeout", type=_timeout_seconds, default=480)
    parser.add_argument("--challenge", required=True, type=pathlib.Path)
    parser.add_argument("--solution", required=True, type=pathlib.Path)
    parser.add_argument("--target", required=True)
    parser.add_argument("--out", required=True, type=pathlib.Path)
    parser.add_argument("--verifier-bin", type=pathlib.Path, default=None)
    parser.add_argument("--telemetry-db", type=pathlib.Path, default=None)
    parser.add_argument("--run-id", default="compress-run")
    parser.add_argument("--track", default="track0")
    parser.add_argument("--problem-id", default="")
    args = parser.parse_args()

    try:
        res = compress_solution(
            args.challenge,
            args.solution,
            args.target,
            args.out,
            verifier_bin=args.verifier_bin,
            telemetry_db=args.telemetry_db,
            run_id=args.run_id,
            track=args.track,
            problem_id=args.problem_id,
            lean_root=args.lean_root,
            challenge_decl=args.challenge_decl,
            verify_timeout=args.verify_timeout,
        )
    except (ValueError, FileNotFoundError) as exc:
        print(json.dumps({"verified": False, "error": str(exc)}, indent=2))
        print(f"compress rejected: {exc}", file=sys.stderr)
        return 1

    print(json.dumps(res, indent=2))
    return 0 if res["verified"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
