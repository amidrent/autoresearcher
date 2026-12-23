"""Unit, offline-simulator, and real-kernel integration tests for engine.lean_verifier (AR4-02)."""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import pytest

import engine.lean_verifier as lv
from engine.lean_verifier import (
    SYNTHESIZED_AUDIT_END,
    SYNTHESIZED_AUDIT_START,
    SYNTHESIZED_COMPILE_MARKER,
    SYNTHESIZED_THEOREMS_MARKER,
    audit_synthesized_axioms,
    build_kernel_axiom_audit_script,
    compile_synthesized_module,
    resolve_repo_build_targets,
)
from engine.workflow_graph import REPO, STATE

LEAN_DIR = REPO / "verification" / "lean"


def install_inprocess_lean_simulator(monkeypatch) -> list[list[str]]:
    """Patch ``engine.lean_verifier`` subprocess calls with a deterministic in-process Lean simulator.

    Avoids executing scripts from ``/tmp`` so tests run cleanly even when ``/tmp`` is mounted
    ``noexec`` and when Lean/Lake is not installed in the sandbox image.
    """
    monkeypatch.delenv("AR_LEAN_GUARD_BIN", raising=False)
    recorded_cmds: list[list[str]] = []
    real_which = lv.shutil.which

    def fake_which(cmd: str, mode: int = os.F_OK | os.X_OK, path: str | None = None) -> str | None:
        if cmd in ("lake", "lean"):
            return sys.executable
        return real_which(cmd, mode=mode, path=path)

    def fake_run(argv, *, cwd=None, env=None, input=None, capture_output=True, text=True,
                 check=False, timeout=None):
        cmd = [str(a) for a in argv]
        recorded_cmds.append(cmd)

        # 1. Build, kernel compile and stdin audit must all use bounded guards.
        if "build" in cmd or "-o" in cmd or "--stdin" in cmd:
            assert cmd[:7] == [
                str(REPO / "scripts/ar-lean-guard"), "--lock-wait", str(lv.LEAN_LOCK_WAIT_SEC),
                "--timeout", f"{lv.LEAN_TIMEOUT_SEC}s", "--", sys.executable,
            ]
            assert timeout == lv.LEAN_LOCK_WAIT_SEC + lv.LEAN_TIMEOUT_SEC + 40
        if "build" in cmd:
            return subprocess.CompletedProcess(cmd, 0, "Build completed successfully.\n", "")

        # 2. lake env python3 -B -c ... (toolchain discovery)
        if len(cmd) >= 2 and cmd[1] == "env":
            payload = json.dumps({"lean": sys.executable, "lean_path": ""}) + "\n"
            return subprocess.CompletedProcess(cmd, 0, payload, "")

        # 3. bash -c 'source "$1" && verify_lean_axioms' _ <script>
        if cmd and cmd[0] == "bash" and any("verify_lean_axioms" in a for a in cmd):
            return subprocess.CompletedProcess(
                cmd,
                0,
                "55/55 named theorems: 15 public + 6 private envelope, 34 public P6; standard axioms only.\n",
                "",
            )

        # 4. lean --root=<stage_dir> -o <olean> <src>
        if "-o" in cmd:
            o_idx = cmd.index("-o")
            olean_path = Path(cmd[o_idx + 1])
            src_path = Path(cmd[o_idx + 2])
            src = src_path.read_text(encoding="utf-8")
            if "(1:Nat) = 2" in src or "BROKEN_PROOF" in src:
                return subprocess.CompletedProcess(
                    cmd, 1, f"{src_path}:1:42: error: unsolved goals\n⊢ False\n", ""
                )
            olean_path.parent.mkdir(parents=True, exist_ok=True)
            olean_path.write_text(src, encoding="utf-8")
            return subprocess.CompletedProcess(cmd, 0, "", "")

        # 5. lean --stdin (module-local collectAxioms audit script)
        if "--stdin" in cmd:
            script = str(input or "")
            mod_m = re.search(r"(?m)^import\s+([A-Za-z_][A-Za-z0-9_]*)\s*$", script)
            if not mod_m:
                return subprocess.CompletedProcess(cmd, 1, "error: missing module import\n", "")
            mod_name = mod_m.group(1)
            lean_path = str((env or {}).get("LEAN_PATH", "")).split(os.pathsep)
            olean: Path | None = None
            for entry in lean_path:
                if not entry:
                    continue
                cand = Path(entry) / f"{mod_name}.olean"
                if cand.is_file():
                    olean = cand
                    break
            if olean is None:
                return subprocess.CompletedProcess(cmd, 1, f"error: unknown module {mod_name}\n", "")
            src = olean.read_text(encoding="utf-8")
            ns_stack: list[str] = []
            thms: list[str] = []
            all_decls: list[tuple[str, bool, str]] = []
            for line in src.splitlines():
                stripped = line.strip()
                m_ns = re.match(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.]*)", stripped)
                if m_ns:
                    ns_stack.append(m_ns.group(1))
                    continue
                if stripped.startswith("end ") and ns_stack:
                    ns_stack.pop()
                    continue
                m_thm = re.match(
                    r"^(private\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)", stripped
                )
                if m_thm:
                    is_priv = bool(m_thm.group(1))
                    raw_name = m_thm.group(2)
                    full = (
                        ".".join([*ns_stack, raw_name])
                        if ns_stack and "." not in raw_name
                        else raw_name
                    )
                    all_decls.append((full, is_priv, stripped))
                    if not is_priv:
                        thms.append(full)
            if not thms:
                return subprocess.CompletedProcess(
                    cmd, 1, "error: missing theorem: no public theorem declared in synthesized module\n", ""
                )
            t_m = re.search(r'let target : Name := "([^"]+)"\.toName', script)
            if t_m and t_m.group(1) not in thms:
                return subprocess.CompletedProcess(
                    cmd, 1, f"error: missing theorem: {t_m.group(1)}\n", ""
                )
            lines: list[str] = []
            for full, _priv, line_txt in all_decls:
                if "native_decide" in line_txt:
                    lines.append(f"'{full}' depends on axioms: [Lean.ofReduceBool, Lean.trustCompiler]")
                    lines.append(
                        f"error: nonstandard axiom dependency: {full}: [Lean.ofReduceBool, Lean.trustCompiler]"
                    )
                    return subprocess.CompletedProcess(cmd, 1, "\n".join(lines) + "\n", "")
                if re.search(r"\bsorry\b", line_txt):
                    lines.append(f"'{full}' depends on axioms: [sorryAx]")
                    lines.append(f"error: nonstandard axiom dependency: {full}: [sorryAx]")
                    return subprocess.CompletedProcess(cmd, 1, "\n".join(lines) + "\n", "")
                lines.append(f"'{full}' depends on axioms: []")
            lines.append(f"{SYNTHESIZED_THEOREMS_MARKER} {len(thms)}")
            return subprocess.CompletedProcess(cmd, 0, "\n".join(lines) + "\n", "")

        raise AssertionError(f"unexpected subprocess invocation in Lean simulator: {cmd!r}")

    monkeypatch.setattr(lv.shutil, "which", fake_which)
    monkeypatch.setattr(lv.subprocess, "run", fake_run)
    return recorded_cmds


@pytest.fixture
def stage_dir():
    root = STATE / "tmp"
    root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="ar402-lean-stage-", dir=root) as work:
        yield Path(work)


def test_lean_verifier_rejects_unsafe_identifiers(stage_dir):
    src = stage_dir / "Good.lean"
    src.write_text("theorem ok : True := trivial\n", encoding="utf-8")

    with pytest.raises(ValueError, match="unsafe synthesized Lean module name"):
        compile_synthesized_module(
            lean_dir=LEAN_DIR,
            stage_dir=stage_dir,
            module_name="Bad;rm",
            source_file=src,
            build_target="AroProofs.Inventory",
            skip_repo_build=True,
        )
    with pytest.raises(ValueError, match="unsafe Lean build target"):
        resolve_repo_build_targets(LEAN_DIR, "AroProofs;bad", "")
    with pytest.raises(ValueError, match="unsafe Lean target declaration"):
        build_kernel_axiom_audit_script("SynthesizedRound1", target_decl="foo; bar")


def test_resolve_repo_build_targets_handles_existing_and_new_module_names():
    assert resolve_repo_build_targets(LEAN_DIR, "AroProofs.Inventory", "") == ["AroProofs.Inventory"]
    # Brand-new module name resolves to imported local repo modules (or fallback Inventory)
    assert resolve_repo_build_targets(
        LEAN_DIR,
        "AroProofs.BrandNewCandidate",
        "import AroProofs.Aroform\ntheorem t : True := trivial\n",
    ) == ["AroProofs.Aroform"]
    assert resolve_repo_build_targets(
        LEAN_DIR,
        "AroProofs.BrandNewCandidate",
        "theorem t : True := trivial\n",
    ) == ["AroProofs.Inventory"]


def test_audit_synthesized_axioms_fails_closed_when_olean_missing(stage_dir):
    code, _out, err = audit_synthesized_axioms(
        lean_dir=LEAN_DIR,
        stage_dir=stage_dir,
        module_name="MissingRound1",
        target_decl="d40_exact",
    )
    assert code != 0
    assert "missing compiled .olean" in err


def test_missing_lake_fails_closed(monkeypatch, stage_dir):
    src = stage_dir / "SynthesizedNoLake.lean"
    src.write_text("theorem d40_exact : True := trivial\n", encoding="utf-8")
    monkeypatch.setenv("PATH", "")
    monkeypatch.delenv("ELAN_HOME", raising=False)
    monkeypatch.setattr(lv, "_candidate_elan_homes", lambda _env: [])
    assert lv.has_lean_toolchain() is False
    with pytest.raises(FileNotFoundError, match="lake"):
        compile_synthesized_module(
            lean_dir=LEAN_DIR,
            stage_dir=stage_dir,
            module_name="SynthesizedNoLake",
            source_file=src,
            skip_repo_build=True,
        )


def test_compile_and_audit_end_to_end_via_offline_toolchain_shim(monkeypatch, stage_dir):
    """Deterministic noexec-safe offline test of compile + module-local axiom audit."""
    recorded = install_inprocess_lean_simulator(monkeypatch)

    # 1. Broken theorem fails compile with exit 1
    src_bad = stage_dir / "SynthesizedShimBad.lean"
    src_bad.write_text("theorem d40_exact : (1:Nat) = 2 := by simp\n", encoding="utf-8")
    c_bad, out_bad, _ = compile_synthesized_module(
        lean_dir=LEAN_DIR,
        stage_dir=stage_dir,
        module_name="SynthesizedShimBad",
        source_file=src_bad,
    )
    assert c_bad == 1
    assert "unsolved goals" in out_bad

    # 2. Wrong target declaration fails axiom audit
    src_wrong = stage_dir / "SynthesizedShimWrong.lean"
    src_wrong.write_text("theorem other_thm : True := trivial\n", encoding="utf-8")
    c_w, out_w, _ = compile_synthesized_module(
        lean_dir=LEAN_DIR,
        stage_dir=stage_dir,
        module_name="SynthesizedShimWrong",
        source_file=src_wrong,
    )
    assert c_w == 0 and SYNTHESIZED_COMPILE_MARKER in out_w
    a_w, aout_w, _ = audit_synthesized_axioms(
        lean_dir=LEAN_DIR,
        stage_dir=stage_dir,
        module_name="SynthesizedShimWrong",
        target_decl="d40_exact",
    )
    assert a_w == 1 and "missing theorem: d40_exact" in aout_w

    # 3. Private sorry fails kernel axiom audit
    src_sorry = stage_dir / "SynthesizedShimSorry.lean"
    src_sorry.write_text(
        "private theorem hidden : False := by sorry\n"
        "theorem d40_exact : True := trivial\n",
        encoding="utf-8",
    )
    assert compile_synthesized_module(
        lean_dir=LEAN_DIR,
        stage_dir=stage_dir,
        module_name="SynthesizedShimSorry",
        source_file=src_sorry,
    )[0] == 0
    a_s, aout_s, _ = audit_synthesized_axioms(
        lean_dir=LEAN_DIR,
        stage_dir=stage_dir,
        module_name="SynthesizedShimSorry",
        target_decl="d40_exact",
    )
    assert a_s == 1 and "sorryAx" in aout_s

    # 4. Valid namespaced theorem passes compile + module-local audit + baseline script
    src_ok = stage_dir / "SynthesizedShimOk.lean"
    src_ok.write_text(
        "namespace AroProofs.Discovery\n"
        "theorem d40_exact (n : Nat) : n + 0 = n := Nat.add_zero n\n"
        "end AroProofs.Discovery\n",
        encoding="utf-8",
    )
    c_ok, out_ok, _ = compile_synthesized_module(
        lean_dir=LEAN_DIR,
        stage_dir=stage_dir,
        module_name="SynthesizedShimOk",
        source_file=src_ok,
    )
    assert c_ok == 0 and SYNTHESIZED_COMPILE_MARKER in out_ok
    a_ok, aout_ok, _ = audit_synthesized_axioms(
        lean_dir=LEAN_DIR,
        stage_dir=stage_dir,
        module_name="SynthesizedShimOk",
        target_decl="AroProofs.Discovery.d40_exact",
        verify_baseline_script=REPO / "scripts" / "verify_lean_axioms.sh",
        repo_root=REPO,
    )
    assert a_ok == 0
    assert SYNTHESIZED_AUDIT_START in aout_ok
    assert SYNTHESIZED_AUDIT_END in aout_ok
    assert SYNTHESIZED_THEOREMS_MARKER in aout_ok
    assert "'AroProofs.Discovery.d40_exact' depends on axioms: []" in aout_ok
    assert any(c[5:8] == ["--", sys.executable, "build"] for c in recorded)
    assert any("-o" in c for c in recorded)
    assert any("--stdin" in c for c in recorded)


def test_offline_lean_env_discovers_elan_home_under_sandboxed_home(monkeypatch, tmp_path):
    """Under a sandboxed HOME, _offline_lean_env falls back to passwd .elan and exports ELAN_HOME."""
    fake_pw_home = tmp_path / "real-user-home"
    fake_elan_bin = fake_pw_home / ".elan" / "bin"
    fake_elan_bin.mkdir(parents=True, exist_ok=True)
    fake_lake = fake_elan_bin / "lake"
    fake_lake.write_text("#!/bin/sh\n", encoding="utf-8")

    sandbox_home = tmp_path / "sandbox-home"
    sandbox_home.mkdir(parents=True, exist_ok=True)
    monkeypatch.setenv("HOME", str(sandbox_home))
    monkeypatch.setenv("PATH", "/usr/bin:/bin")
    monkeypatch.delenv("ELAN_HOME", raising=False)
    monkeypatch.setattr(lv.pwd, "getpwuid", lambda _uid: type("Pw", (), {"pw_dir": str(fake_pw_home)})())
    monkeypatch.setattr(
        lv.shutil,
        "which",
        lambda cmd, path=None: str(fake_lake)
        if cmd == "lake" and path and str(fake_elan_bin) in path.split(os.pathsep)
        else None,
    )

    env = lv._offline_lean_env()
    assert env["ELAN_HOME"] == str((fake_pw_home / ".elan").resolve())
    assert str(fake_elan_bin.resolve()) in env["PATH"].split(os.pathsep)
    assert env["LAKE_NO_CACHE"] == "true"
    assert env["GIT_ALLOW_PROTOCOL"] == "file"
    assert lv.has_lean_toolchain() is True


def test_kernel_axiom_audit_script_enforces_module_local_const_names_and_target_decl():
    """Generated Lean audit script must inspect only synthesized module constNames, never imported globals."""
    script = build_kernel_axiom_audit_script(
        "SynthesizedRound1", target_decl="AroProofs.Discovery.d40_exact"
    )
    assert "import SynthesizedRound1" in script
    assert "env.getModuleIdx? `SynthesizedRound1" in script
    assert "env.header.moduleData[idx.toNat]!" in script
    assert 'let target : Name := "AroProofs.Discovery.d40_exact".toName' in script
    assert "unless thms.contains target do" in script
    assert "collectAxioms n" in script
    assert "SYNTHESIZED_THEOREMS_OK:" in script
