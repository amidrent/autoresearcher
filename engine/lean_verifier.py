"""Offline, isolated Lean 4 kernel compiler & module-local axiom auditor (AR4-02).

Compiles synthesized proof modules inside a run-local scratch directory using
the repository's hydrated Lake environment (without mutating tracked files or
polluting ``verification/lean/.lake``), then queries Lean's compiled kernel
environment via ``collectAxioms`` strictly on declarations defined inside the
synthesized module (including ``lean_target_decl`` when specified) before
verifying the baseline repository axiom invariant via ``scripts/verify_lean_axioms.sh``.
"""

from __future__ import annotations

import argparse
import json
import os
import pwd
import re
import shutil
import subprocess
import sys
from collections.abc import Mapping, Sequence
from pathlib import Path

_MODULE_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_BUILD_TARGET_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$")
_DECL_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
_IMPORT_LINE_RE = re.compile(r"(?m)^\s*import\s+([A-Za-z_][A-Za-z0-9_.]*)")

LEAN_TIMEOUT_SEC = 300
LEAN_LOCK_WAIT_SEC = 120

SYNTHESIZED_COMPILE_MARKER = "SYNTHESIZED_COMPILE_OK:"
SYNTHESIZED_AUDIT_START = "=== SYNTHESIZED_AXIOM_AUDIT_START ==="
SYNTHESIZED_AUDIT_END = "=== SYNTHESIZED_AXIOM_AUDIT_END ==="
SYNTHESIZED_THEOREMS_MARKER = "SYNTHESIZED_THEOREMS_OK:"


def _candidate_elan_homes(env: Mapping[str, str]) -> list[Path]:
    """Return ordered candidate .elan home directories, including passwd home under sandboxed HOME."""
    candidates: list[Path] = []
    seen: set[Path] = set()

    def _add(p: Path) -> None:
        try:
            resolved = p.expanduser().resolve()
        except OSError:
            return
        if resolved not in seen:
            seen.add(resolved)
            candidates.append(resolved)

    elan_env = env.get("ELAN_HOME", "").strip()
    if elan_env:
        _add(Path(elan_env))
    _add(Path.home() / ".elan")
    try:
        pw_home = Path(pwd.getpwuid(os.getuid()).pw_dir)
        _add(pw_home / ".elan")
    except (KeyError, OSError):
        pass
    return candidates


def _offline_lean_env(*, stage_dir: Path | None = None) -> dict[str, str]:
    """Construct an offline Lean/Lake environment, preserving explicit PATH and handling sandboxed HOME."""
    env = dict(os.environ)
    # The baseline shell verifier also inherits this override after a cwd change.
    if guard := env.get("AR_LEAN_GUARD_BIN"):
        env["AR_LEAN_GUARD_BIN"] = str(Path(guard).resolve())
    existing_lake = shutil.which("lake", path=env.get("PATH"))
    if existing_lake:
        # If an elan shim is already on PATH while HOME is sandboxed and ELAN_HOME is unset,
        # point ELAN_HOME at that shim's .elan directory so toolchain lookup succeeds.
        lake_path = Path(existing_lake)
        if (
            not env.get("ELAN_HOME", "").strip()
            and lake_path.parent.name == "bin"
            and lake_path.parent.parent.name == ".elan"
        ):
            env["ELAN_HOME"] = str(lake_path.parent.parent)
    else:
        for elan_home in _candidate_elan_homes(env):
            elan_bin = elan_home / "bin"
            if (elan_bin / "lake").is_file():
                cur_path = env.get("PATH", "")
                parts = cur_path.split(os.pathsep) if cur_path else []
                if str(elan_bin) not in parts:
                    env["PATH"] = str(elan_bin) + (os.pathsep + cur_path if cur_path else "")
                if not env.get("ELAN_HOME", "").strip():
                    env["ELAN_HOME"] = str(elan_home)
                break
    env["LAKE_NO_CACHE"] = "true"
    env["GIT_ALLOW_PROTOCOL"] = "file"
    if stage_dir is not None:
        tmp_dir = stage_dir / "tmp"
        tmp_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
        env["TMPDIR"] = str(tmp_dir)
        env["TEMP"] = str(tmp_dir)
        env["TMP"] = str(tmp_dir)
    return env


def _run_guarded_lean(
    lean_root: Path, env: Mapping[str, str], *command: str, stdin: str | None = None,
) -> subprocess.CompletedProcess[str]:
    lean_guard = env.get("AR_LEAN_GUARD_BIN") or str(
        Path(__file__).resolve().parents[1] / "scripts/ar-lean-guard"
    )
    return subprocess.run(
        [lean_guard, "--lock-wait", str(LEAN_LOCK_WAIT_SEC), "--timeout", f"{LEAN_TIMEOUT_SEC}s",
         "--", *command],
        cwd=str(lean_root),
        env=env,
        input=stdin,
        capture_output=True,
        text=True,
        check=False,
        # Leave room for the scope probe and timeout's 30s kill grace.
        timeout=LEAN_LOCK_WAIT_SEC + LEAN_TIMEOUT_SEC + 40,
    )


def has_lean_toolchain() -> bool:
    """Return True iff an offline Lean/Lake executable is discoverable in this environment."""
    env = _offline_lean_env()
    return shutil.which("lake", path=env.get("PATH")) is not None


def _find_lake(env: Mapping[str, str]) -> str:
    lake_bin = shutil.which("lake", path=env.get("PATH"))
    if not lake_bin:
        raise FileNotFoundError("Lean 'lake' executable not found on PATH or ~/.elan/bin")
    return lake_bin


def _parse_json_last_line(text: str) -> dict[str, str]:
    for line in reversed(text.splitlines()):
        stripped = line.strip()
        if stripped.startswith("{") and stripped.endswith("}"):
            data = json.loads(stripped)
            if isinstance(data, dict):
                return {str(k): str(v) for k, v in data.items() if v is not None}
    raise RuntimeError(f"failed to parse toolchain environment JSON from lake env output: {text!r}")


def resolve_lean_toolchain(
    lean_dir: Path,
    *,
    env: Mapping[str, str] | None = None,
) -> tuple[str, str, str]:
    """Resolve ``(lake_bin, lean_bin, lean_path)`` from the offline Lake environment."""
    proc_env = dict(env) if env is not None else _offline_lean_env()
    lake_bin = _find_lake(proc_env)
    probe = subprocess.run(
        [
            lake_bin,
            "env",
            sys.executable,
            "-B",
            "-c",
            (
                "import json, os, shutil; "
                "print(json.dumps({'lean': shutil.which('lean') or '', "
                "'lean_path': os.environ.get('LEAN_PATH', '')}))"
            ),
        ],
        cwd=str(lean_dir),
        env=proc_env,
        capture_output=True,
        text=True,
        check=False,
    )
    if probe.returncode != 0:
        raise RuntimeError(
            f"lake env toolchain discovery failed (exit={probe.returncode}): "
            f"{(probe.stderr or probe.stdout).strip()}"
        )
    info = _parse_json_last_line(probe.stdout)
    lean_bin = info.get("lean", "").strip()
    lean_path = info.get("lean_path", "")
    if not lean_bin or not Path(lean_bin).is_file():
        raise FileNotFoundError(f"Lean compiler binary not found in lake env: {lean_bin!r}")
    return lake_bin, lean_bin, lean_path


def resolve_repo_build_targets(
    lean_dir: Path,
    build_target: str,
    source_text: str,
) -> list[str]:
    """Choose existing Lake build targets required before compiling a synthesized module."""
    if not _BUILD_TARGET_RE.fullmatch(build_target):
        raise ValueError(f"unsafe Lean build target identifier: {build_target!r}")

    def _exists_in_project(mod: str) -> bool:
        rel_file = Path(*mod.split(".")).with_suffix(".lean")
        rel_dir = Path(*mod.split("."))
        return (lean_dir / rel_file).is_file() or (lean_dir / rel_dir).is_dir()

    if _exists_in_project(build_target):
        return [build_target]

    imported: list[str] = []
    for match in _IMPORT_LINE_RE.finditer(source_text):
        mod = match.group(1)
        if _BUILD_TARGET_RE.fullmatch(mod) and _exists_in_project(mod) and mod not in imported:
            imported.append(mod)
    if imported:
        return imported
    if _exists_in_project("AroProofs.Inventory"):
        return ["AroProofs.Inventory"]
    return []


def compile_synthesized_module(
    *,
    lean_dir: Path,
    stage_dir: Path,
    module_name: str,
    source_file: Path,
    build_target: str = "AroProofs.Inventory",
    skip_repo_build: bool = False,
) -> tuple[int, str, str]:
    """Run ``lake build`` for project deps and kernel-compile ``source_file`` to ``.olean``."""
    if not _MODULE_NAME_RE.fullmatch(module_name):
        raise ValueError(f"unsafe synthesized Lean module name: {module_name!r}")
    if not _BUILD_TARGET_RE.fullmatch(build_target):
        raise ValueError(f"unsafe Lean build target identifier: {build_target!r}")

    lean_root = Path(lean_dir).resolve()
    stage_root = Path(stage_dir).resolve()
    src_path = Path(source_file).resolve()
    if not lean_root.is_dir():
        raise FileNotFoundError(f"Lean project directory does not exist: {lean_root}")
    if not src_path.is_file() or not src_path.is_relative_to(stage_root):
        raise ValueError(f"synthesized Lean source must exist inside stage_dir: {src_path}")

    env = _offline_lean_env(stage_dir=stage_root)
    lake_bin = _find_lake(env)
    source_text = src_path.read_text(encoding="utf-8")

    out_parts: list[str] = []
    err_parts: list[str] = []

    if not skip_repo_build:
        targets = resolve_repo_build_targets(lean_root, build_target, source_text)
        if targets:
            build_proc = _run_guarded_lean(lean_root, env, lake_bin, "build", *targets)
            if build_proc.stdout:
                out_parts.append(build_proc.stdout)
            if build_proc.stderr:
                err_parts.append(build_proc.stderr)
            if build_proc.returncode != 0:
                return build_proc.returncode, "\n".join(out_parts), "\n".join(err_parts)

    _, lean_bin, base_lean_path = resolve_lean_toolchain(lean_root, env=env)
    olean_path = stage_root / f"{module_name}.olean"
    olean_path.unlink(missing_ok=True)

    compile_env = dict(env)
    compile_env["LEAN_PATH"] = (
        str(stage_root) + (os.pathsep + base_lean_path if base_lean_path else "")
    )
    compile_proc = _run_guarded_lean(
        lean_root, compile_env, lean_bin, f"--root={stage_root}", "-o", str(olean_path), str(src_path),
    )
    if compile_proc.stdout:
        out_parts.append(compile_proc.stdout)
    if compile_proc.stderr:
        err_parts.append(compile_proc.stderr)
    if compile_proc.returncode != 0 or not olean_path.is_file():
        code = compile_proc.returncode if compile_proc.returncode != 0 else 1
        return code, "\n".join(out_parts), "\n".join(err_parts)

    out_parts.append(f"{SYNTHESIZED_COMPILE_MARKER} {module_name}\n")
    return 0, "\n".join(out_parts), "\n".join(err_parts)


def build_kernel_axiom_audit_script(module_name: str, *, target_decl: str = "") -> str:
    """Audit module-local axioms and guard named v4 targets against substitution by True.

    This legacy diagnostic has no independently frozen proposition. Only v5
    checks full statement parity and can authorize a v5 release.
    """
    if not _MODULE_NAME_RE.fullmatch(module_name):
        raise ValueError(f"unsafe synthesized Lean module name: {module_name!r}")
    clean_target = target_decl.strip()
    if clean_target and not _DECL_NAME_RE.fullmatch(clean_target):
        raise ValueError(f"unsafe Lean target declaration identifier: {target_decl!r}")

    target_block = ""
    if clean_target:
        target_block = (
            f'  let target : Name := "{clean_target}".toName\n'
            f'  unless thms.contains target do\n'
            f'    throwError m!"missing theorem: {{target}}"\n'
            '  let some (.thmInfo proof) := env.find? target\n'
            '    | throwError m!"missing theorem: {target}"\n'
            '  if ← Elab.Command.liftTermElabM (Meta.isDefEq proof.type (mkConst ``True)) then\n'
            '    throwError m!"trivial target type: {target} : True"\n'
        )

    return (
        "import Lean.Elab.Command\n"
        f"import {module_name}\n"
        "open Lean in\n"
        "run_cmd do\n"
        "  let env ← getEnv\n"
        f'  let some idx := env.getModuleIdx? `{module_name}\n'
        f'    | throwError "missing synthesized module: {module_name}"\n'
        "  let mdata := env.header.moduleData[idx.toNat]!\n"
        "  for n in mdata.constNames do\n"
        "    if let some (.axiomInfo _) := env.find? n then\n"
        '      throwError m!"nonstandard axiom dependency: {n}: [custom_axiom]"\n'
        "  let mut thms : Array Name := #[]\n"
        "  let mut allCheckable : Array Name := #[]\n"
        "  for n in mdata.constNames do\n"
        "    match env.find? n with\n"
        "    | some (.thmInfo _) =>\n"
        "      allCheckable := allCheckable.push n\n"
        "      if !n.isInternal then\n"
        "        thms := thms.push n\n"
        "    | some (.defnInfo _) =>\n"
        "      if !n.isInternal then\n"
        "        allCheckable := allCheckable.push n\n"
        "    | _ => pure ()\n"
        "  if thms.isEmpty then\n"
        '    throwError "missing theorem: no public theorem declared in synthesized module"\n'
        f"{target_block}"
        "  for n in allCheckable do\n"
        "    let axioms ← collectAxioms n\n"
        '    logInfo m!"\'{n}\' depends on axioms: {axioms.toList}"\n'
        "    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do\n"
        '      throwError m!"nonstandard axiom dependency: {n}: {axioms.toList}"\n'
        f'  logInfo m!"{SYNTHESIZED_THEOREMS_MARKER} {{thms.size}}"\n'
    )


def audit_synthesized_axioms(
    *,
    lean_dir: Path,
    stage_dir: Path,
    module_name: str,
    target_decl: str = "",
    verify_baseline_script: Path | None = None,
    repo_root: Path | None = None,
) -> tuple[int, str, str]:
    """Run Lean kernel ``collectAxioms`` on the compiled module + baseline axiom script."""
    if not _MODULE_NAME_RE.fullmatch(module_name):
        raise ValueError(f"unsafe synthesized Lean module name: {module_name!r}")
    clean_target = target_decl.strip()
    if clean_target and not _DECL_NAME_RE.fullmatch(clean_target):
        raise ValueError(f"unsafe Lean target declaration identifier: {target_decl!r}")

    lean_root = Path(lean_dir).resolve()
    stage_root = Path(stage_dir).resolve()
    olean_path = stage_root / f"{module_name}.olean"
    if not olean_path.is_file():
        return 1, "", f"missing compiled .olean artifact for synthesized module: {olean_path}\n"

    env = _offline_lean_env(stage_dir=stage_root)
    _, lean_bin, base_lean_path = resolve_lean_toolchain(lean_root, env=env)
    audit_env = dict(env)
    audit_env["LEAN_PATH"] = (
        str(stage_root) + (os.pathsep + base_lean_path if base_lean_path else "")
    )
    audit_script = build_kernel_axiom_audit_script(module_name, target_decl=clean_target)

    out_parts: list[str] = []
    err_parts: list[str] = []

    proc = _run_guarded_lean(lean_root, audit_env, lean_bin, "--stdin", stdin=audit_script)
    out_parts.append(f"{SYNTHESIZED_AUDIT_START}\n{proc.stdout.rstrip()}\n{SYNTHESIZED_AUDIT_END}\n")
    if proc.stderr:
        err_parts.append(proc.stderr)
    if proc.returncode != 0:
        return proc.returncode, "\n".join(out_parts), "\n".join(err_parts)
    if SYNTHESIZED_THEOREMS_MARKER not in proc.stdout:
        err_parts.append("missing SYNTHESIZED_THEOREMS_OK kernel receipt from Lean audit\n")
        return 1, "\n".join(out_parts), "\n".join(err_parts)

    if verify_baseline_script is not None:
        script_path = Path(verify_baseline_script).resolve()
        if not script_path.is_file():
            err_parts.append(f"missing baseline axiom verification script: {script_path}\n")
            return 1, "\n".join(out_parts), "\n".join(err_parts)
        cwd_baseline = Path(repo_root).resolve() if repo_root is not None else lean_root.parents[1]
        base_proc = subprocess.run(
            ["bash", "-c", 'source "$1" && verify_lean_axioms', "_", str(script_path)],
            cwd=str(cwd_baseline),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if base_proc.stdout:
            out_parts.append(base_proc.stdout)
        if base_proc.stderr:
            err_parts.append(base_proc.stderr)
        if base_proc.returncode != 0 or "55/55 named theorems" not in base_proc.stdout:
            code = base_proc.returncode if base_proc.returncode != 0 else 1
            return code, "\n".join(out_parts), "\n".join(err_parts)

    return 0, "\n".join(out_parts), "\n".join(err_parts)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Isolated Lean 4 kernel compiler & axiom auditor.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_comp = sub.add_parser("compile", help="Build repo target deps and compile synthesized .lean")
    p_comp.add_argument("--lean-dir", required=True)
    p_comp.add_argument("--stage-dir", required=True)
    p_comp.add_argument("--module-name", required=True)
    p_comp.add_argument("--source-file", required=True)
    p_comp.add_argument("--build-target", default="AroProofs.Inventory")
    p_comp.add_argument("--skip-repo-build", action="store_true")

    p_aud = sub.add_parser("audit-axioms", help="Run module-local kernel collectAxioms + baseline script")
    p_aud.add_argument("--lean-dir", required=True)
    p_aud.add_argument("--stage-dir", required=True)
    p_aud.add_argument("--module-name", required=True)
    p_aud.add_argument("--target-decl", default="")
    p_aud.add_argument("--verify-baseline-script", default="")
    p_aud.add_argument("--repo-root", default="")

    args = parser.parse_args(argv)
    try:
        if args.cmd == "compile":
            code, out, err = compile_synthesized_module(
                lean_dir=Path(args.lean_dir),
                stage_dir=Path(args.stage_dir),
                module_name=args.module_name,
                source_file=Path(args.source_file),
                build_target=args.build_target,
                skip_repo_build=args.skip_repo_build,
            )
        else:
            code, out, err = audit_synthesized_axioms(
                lean_dir=Path(args.lean_dir),
                stage_dir=Path(args.stage_dir),
                module_name=args.module_name,
                target_decl=args.target_decl,
                verify_baseline_script=(
                    Path(args.verify_baseline_script) if args.verify_baseline_script else None
                ),
                repo_root=Path(args.repo_root) if args.repo_root else None,
            )
    except Exception as exc:
        print(f"lean_verifier error: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 2
    if out:
        sys.stdout.write(out)
    if err:
        sys.stderr.write(err)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
