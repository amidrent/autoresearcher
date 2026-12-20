#!/usr/bin/env python3
"""Paired Wave 1 evaluation. Use a fresh output directory and a provisioned checkout.

The supplied trust and Lean roots are read-only. Installation checks use disposable
keys, never a copy of the operator's keys. Skipped suites are not release evidence.
"""

import argparse
import base64
from collections import Counter
from contextlib import closing, contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time


BASELINE = "fe4f429a8fc025f4545b367d0ce6bb10167dad10"
CORPUS_ROWS = 219712
LIMIT = 10
REV = "c58b47adb340faa641e363aef2a460dc534bf172"
MANIFEST = "5e831d550a5b00a6925e60bff564c68858a811f8a4adb7d958f462950fe240f4"
MODEL = "f0d8f6eeb64205f9a9172d817e85e86239838408047ea640a8650bf52e0fbb73"
LEXICAL = MANIFEST + ".sqlite"
SEMANTIC = MANIFEST + "-" + MODEL
PATTERN = "(?a → ?b) → List ?a → List ?b"
TRANSLATOR = "engine/v6/lean_to_falsify.py"
SOLVER = "engine/v6/sublemma_falsifier.py"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def file_hash(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def canonical(obj):
    return json.dumps(obj, ensure_ascii=False, allow_nan=False, sort_keys=True, separators=(",", ":"))


def unique_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON field")
    return obj


def invalid_constant(value):
    raise ValueError(f"non-finite JSON: {value}")


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique_object, parse_constant=invalid_constant)


# Never serialize arbitrary process output or exception text. Even a short tail
# may contain credentials. Keep only closed codes, and guard nested diagnostics
# and unexpected fields in otherwise structured JSON at the persistence boundary.
DIAGNOSTIC = re.compile(r"stderr|stdout|error|diagnostic|failure|message|traceback|detail|^output$", re.I)
PRIVATE = re.compile(
    r"(?<![\w.])(?:/[\w.~-]+/|[A-Za-z]:\\)|\b(?:bearer|authorization|password|secret|token)\b"
    r"|(?:api[_-]?key|[_-](?:secret|token)|private key|sk-[\w-]{8,}|gh[pousr]_[\w-]{8,})", re.I)
CODES = {"PROCESS_FAILED", "PROCESS_TIMEOUT", "IO_FAILED", "EVALUATION_FAILED", "INVALID_EVIDENCE",
         "DIRTY_CANDIDATE", "WRONG_BASELINE", "CANDIDATE_MOVED", "REDACTED"}


def sanitized(value, diagnostic=False):
    if isinstance(value, dict):
        result = {}
        for key, item in value.items():
            if PRIVATE.search(key):
                result["redacted_field"] = "REDACTED"
                continue
            result[key] = sanitized(item, diagnostic or bool(DIAGNOSTIC.search(key)))
        return result
    if isinstance(value, list):
        return [sanitized(x, diagnostic) for x in value]
    if isinstance(value, str) and value:
        if (diagnostic and value not in CODES) or PRIVATE.search(value):
            return "REDACTED"
    return value


def failure_code(exc):
    if isinstance(exc, subprocess.TimeoutExpired):
        return "PROCESS_TIMEOUT"
    if isinstance(exc, (OSError, sqlite3.Error)):
        return "IO_FAILED"
    if isinstance(exc, RuntimeError):
        return "PROCESS_FAILED"
    if isinstance(exc, ValueError):
        return str(exc) if str(exc) in CODES else "INVALID_EVIDENCE"
    return "EVALUATION_FAILED"


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(sanitized(data), ensure_ascii=False, allow_nan=False, indent=2) + "\n", encoding="utf-8")


def command(root, *args, stdin=None, check=True, env=None, timeout=180):
    variables = os.environ.copy()
    for name in ("PYTHONPATH", "PYTHONHOME", "VIRTUAL_ENV", "AR_V6_TEST_LEAN_ROOT", "GOWORK", "GOFLAGS"):
        variables.pop(name, None)
    variables.update(PYTHONDONTWRITEBYTECODE="1", GIT_OPTIONAL_LOCKS="0", GOWORK="off")
    variables.update(env or {})
    result = subprocess.run(args, cwd=root, env=variables, input=stdin, capture_output=True,
                            encoding="utf-8", timeout=timeout)
    if check and result.returncode:
        raise RuntimeError("PROCESS_FAILED")
    return result


def test_proof(root, package, name, **env):
    tags = ["-tags=host_lean"] if env else []
    result = command(root, "go", "test", "-v", "-json", "-count=1", *tags, "-run", f"^{name}$", package, env=env)
    events = [decode(line) for line in result.stdout.splitlines()]
    passed = [e for e in events if e.get("Test") == name and e["Action"] == "pass"]
    require(len(passed) == 1, f"missing or skipped test: {name}")
    evidence = {k: passed[0][k] for k in ("Test", "Action", "Elapsed")}
    if name == "TestV4WarningRestartParity":
        return dict(restart_parity(events, name), evidence=evidence)
    return evidence


def restart_parity(events, name):
    marker = "W1_RESTART_PARITY="
    lines = [e["Output"].split(marker, 1)[1] for e in events if e.get("Test") == name
             and e.get("Action") == "output" and marker in e.get("Output", "")]
    require(len(lines) == 1, "missing or duplicate recovery measurement")
    result = decode(lines[0])
    require(isinstance(result, dict) and set(result) == {"nodes_control", "nodes_with_warning",
            "pruned_control", "pruned_with_warning"}, "invalid recovery measurement")
    nodes = result["nodes_control"]
    require(isinstance(nodes, dict) and len(nodes) >= 3 and nodes == result["nodes_with_warning"]
            and all(status == "active" for status in nodes.values()), "recovery changed active branch")
    for key in ("pruned_control", "pruned_with_warning"):
        require(type(result[key]) is int and result[key] == 0, "unexpected pruning on restart")
    return result


def build(root, binary, sources):
    command(root, "go", "build", "-o", binary, "./cmd/autoresearcher", env={"CGO_ENABLED": "0"})
    return {"commit": command(root, "git", "rev-parse", "HEAD").stdout.strip(),
            "binary_sha256": file_hash(binary), "source_sha256": {s: file_hash(root / s) for s in sources}}


def provision(root):
    venv = root / ".venv"
    command(root, "uv", "venv", "--python", "/usr/bin/python3", venv)
    python = venv / "bin/python"
    install = ["uv", "pip", "install", "--python", python, "--link-mode", "copy", "z3-solver", "sympy"]
    if command(root, *install, "--offline", check=False).returncode:
        command(root, *install)
    require(not venv.is_symlink() and venv.resolve() == venv, "aliased baseline venv")
    probe = "import sysconfig,z3,sympy; print(sysconfig.get_path('purelib'),z3.__file__,sympy.__file__,sep='\\n')"
    site, *modules = command(root, python, "-I", "-B", "-c", probe).stdout.splitlines()
    require(Path(site).resolve() == Path(site) and Path(site).is_relative_to(venv) and Path(site).name == "site-packages"
            and len(modules) == 2 and all(Path(m).resolve().is_relative_to(Path(site)) for m in modules),
            "baseline site-packages escaped the worktree")


@contextmanager
def baseline(root, temp, ref, exploratory=False):
    wt = temp / "baseline"
    commit = command(root, "git", "rev-parse", "--verify", "--end-of-options", ref + "^{commit}").stdout.strip()
    require(exploratory or commit == BASELINE, "WRONG_BASELINE")
    try:
        command(root, "git", "worktree", "add", "--detach", wt, commit)
        require(not command(wt, "git", "status", "--porcelain").stdout, "dirty baseline checkout")
        binary = wt / "autoresearcher"
        info = build(wt, binary, [TRANSLATOR, SOLVER])
        require(info["commit"] == commit, "wrong baseline revision")
        provision(wt)
        yield wt, binary, info
    finally:
        if (wt / ".git").exists():
            command(root, "git", "worktree", "remove", "--force", wt)


def expected_module(ir, statement):
    # Mirror CanonicalReplayImports using the independent Python IR, not receipt text.
    imports = {"Init"}
    sorts = {v["sort"] for v in ir["variables"]}
    if "PiVec" in sorts:
        imports.update(["Mathlib.Analysis.Normed.Group.Constructions", "Mathlib.Analysis.Normed.Group.Real",
                        "Mathlib.Algebra.BigOperators.Fin"])
    if "EuclidVec" in sorts:
        imports.add("Mathlib.Analysis.InnerProductSpace.PiL2")
    if "Mat" in sorts:
        imports.update(["Mathlib.LinearAlgebra.Matrix.PosDef", "Mathlib.LinearAlgebra.Matrix.Trace"])
    for sort in sorts & {"Nat", "Int"}:
        imports.add(f"Mathlib.Data.{sort}.Notation")
    terms = [ir["conclusion"], *ir["assumptions"]]
    while terms:
        t = terms.pop()
        terms.extend(t.get("args", []))
        if t["sort"] == "Real":
            sorts.add("Real")
        if t["op"] == "sqrt":
            imports.update(["Mathlib.Analysis.Real.Sqrt", "Mathlib.Tactic.NormNum.RealSqrt"])
    if sorts & {"Real", "Mat", "PiVec", "EuclidVec"}:
        imports.update(["Mathlib.Basic.Real.Basic", "Mathlib.Tactic.NormNum"])
    header = "".join(f"import {module}\n" for module in sorted(imports))
    return header + f"\ndef V6Expected : Prop := ¬ ({statement})\n"


def check_ref(record, spec):
    for key in ("node_id", "node_revision", "lean_statement_sha256"):
        require(type(record[key]) is type(spec[key]) and record[key] == spec[key], f"wrong {key}")


def verify_receipt(receipt, screen, spec, lean):
    statement = spec["lean_statement"]
    sha = digest(statement)
    ir = lean["translate_lean_statement"](statement)
    check_ref(screen, spec)
    check_ref(receipt, spec)
    require(receipt["schema_version"] == "ar.kernel_replay_receipt.v1" and ir.IsHardPrunable()
            and receipt["lean_statement"] == statement and receipt["lean_statement_sha256"] == sha
            and screen["ir_sha256"] == lean["canonical_hash"](ir), "wrong replay statement")
    require(screen["verdict"] == "falsified" and screen["sandbox_enforced"] is True
            and screen["witness_replayed"] is True and screen["witness"] == receipt["witness"]
            and lean["witness_typed_v2"](ir, receipt["witness"]), "unbound witness")
    verifier = receipt["verifier_receipt"]
    expected = receipt["expected_type_source"]
    solution = receipt["solution_source"]
    challenge = receipt["challenge_source"]
    require(expected == expected_module(ir, statement) and len(expected.encode()) <= 65536
            and digest(expected) == receipt["expected_type_sha256"] == verifier["expected_type_sha256"],
            "noncanonical expected theorem")
    require(challenge == "-- ar-refutation-challenge\n" and digest(challenge) == verifier["challenge_sha256"],
            "wrong challenge")
    require(0 < len(solution.encode()) <= 65536 and len(verifier["solution_files"]) == 1
            and digest(solution) == receipt["source_sha256"] == verifier["solution_files"][0]["sha256"],
            "wrong solution digest")
    require(verifier["target_decl"] == f"Solution.Vault.ar_refute_{sha[:8]}.refutation"
            and verifier["status"] == "verified" and type(verifier["sorry_count"]) is int
            and verifier["sorry_count"] == 0 and isinstance(verifier["axioms"], list)
            and set(verifier["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
            and all(verifier[k] is True for k in ("comparator_pass", "leanchecker_pass", "sandbox_enforced")),
            "failed verifier evidence")
    # Receipt v1 has only integer counters/times and ASCII keys; no floating-point
    # fields (numeric warnings are siblings). Reject extensions outside that subset.
    pending = [receipt]
    while pending:
        obj = pending.pop()
        if isinstance(obj, dict):
            pending.extend(obj.values())
        elif isinstance(obj, list):
            pending.extend(obj)
        elif type(obj) in (int, float):
            require(type(obj) is int and abs(obj) < 2**53, "noncanonical receipt number")
    require(digest(canonical(receipt)) == screen["kernel_replay_sha256"], "receipt digest mismatch")


def request(item):
    statement = item["lean_statement"]
    return dict(schema_version="ar.sublemma_check.v1", kind="auto", node_id=item["id"], node_revision=1,
                lean_statement=statement, lean_statement_sha256=digest(statement), variables=[],
                assumptions=[], conclusion="", smt2_conclusion="")


def screen_one(root, binary, spec, lean_root=None):
    args = [binary, "sublemma-falsify", "--input", "-", "--branch-id", "fast_pass", "--timeout"]
    if lean_root is None:
        args.append("15s")
    else:
        args.extend(["30s", "--include-diagnostics"])
        # This CLI resolves verification/lean relative to cwd; it has no --lean-root flag.
        local = root / "verification/lean"
        if lean_root != local:
            for pin in ("lean-toolchain", "lake-manifest.json"):
                require(file_hash(local / pin) == file_hash(lean_root / pin), "different Lean pin")
            args = ["bwrap", "--dev-bind", "/", "/", "--ro-bind", lean_root, local, "--", *args]
    start = time.monotonic_ns()
    proc = command(root, *args, stdin=canonical(spec), timeout=45)
    elapsed = (time.monotonic_ns() - start) // 1000000
    data = decode(proc.stdout)
    if lean_root is None:
        data = {"screen": data, "warnings": []}
    screen = data["screen"]
    check_ref(screen, spec)
    require(screen["branch_id"] == "fast_pass" and isinstance(data["warnings"], list), "invalid diagnostics")
    require(screen["schema_version"] == ("ar.sublemma_screen.v1" if lean_root is None else "ar.sublemma_screen.v2"),
            "unexpected screen version")
    return dict(data, wall_ms=elapsed, stderr="REDACTED" if proc.stderr else "")


def validate_screen(item, spec, result, lean, dest):
    key, group = item["id"], item["group"]
    screen, warnings = result["screen"], result["warnings"]
    verdict = screen["verdict"]
    replay = result.get("kernel_replay_receipt")
    if replay is not None:
        path = dest / "receipts" / f"{key}.json"
        save(path, replay)
        verify_receipt(decode(path.read_bytes()), screen, spec, lean)
    else:
        require(verdict != "falsified" and not screen.get("kernel_replay_sha256") and not screen["witness"]
                and screen["witness_replayed"] is False, f"{key}: missing replay")
    if group == "U":
        try:
            lean["translate_lean_statement"](spec["lean_statement"])
        except lean["Unsupported"]:
            require(verdict == "inconclusive_unsupported" and not warnings and not screen["ir_sha256"], key)
            return
        raise ValueError(f"{key}: unexpectedly supported")
    ir = lean["translate_lean_statement"](spec["lean_statement"])
    require(screen["ir_sha256"] == lean["canonical_hash"](ir) and verdict in {
        "falsified", "survived", "inconclusive_unknown", "inconclusive_unreplayed",
        "inconclusive_empty_domain", "inconclusive_timeout"}, f"{key}: translation or solver failure")
    if group == "F":
        require(item["hard_prunable"] is True and ir.IsHardPrunable() and "∃" not in spec["lean_statement"], key)
    for w in warnings:
        check_ref(w, spec)
        require(w["schema_version"] == "ar.falsify_warning.v1" and w["branch_id"] == screen["branch_id"]
                and w["ir_sha256"] == screen["ir_sha256"] and w["solver_backend"] == screen["solver_backend"]
                and screen["sandbox_enforced"] is True and replay is None, "unbound warning")
    if group == "D":
        if key == "D5":
            require(not warnings and verdict == "inconclusive_unknown" and screen["evaluated_feasible_points"] >= 32,
                    "D5: expected a completed negative control")
        else:
            require(len(warnings) == 1 and warnings[0]["defect_class"] == item["defect_class"]
                    and warnings[0]["evidence_kind"] == item["evidence_kind"]
                    and verdict == ("inconclusive_empty_domain" if key == "D1" else "inconclusive_unreplayed"),
                    f"{key}: missing or incorrect advisory")
            w = warnings[0]
            margin, residual = w["normalized_margin"], w["normalized_hypothesis_residual"]
            if key == "D1":
                require(w["solver_backend"] == "z3" and margin == residual == 0 and w["point_scale"] == 1, key)
            else:
                require(w["solver_backend"] == "numeric" and margin > 1e-3 and 0 <= residual < 1e-9
                        and w["point_scale"] >= 1, f"{key}: insufficient numerical evidence")


def falsifier(args, temp, binary, fixture, summary):
    root = args.repo_root
    dest = args.out_dir / "falsifier_eval"
    items = fixture["items"]
    ids = {f"{g}{i}" for g, n in zip("TFDU", [6, 5, 5, 4]) for i in range(1, n + 1)}
    require(len(items) == 20 and {x["id"] for x in items} == ids
            and all(x["group"] == x["id"][0] for x in items), "bad falsifier inventory")
    lean = runpy.run_path(str(root / TRANSLATOR))
    counts = {"baseline": Counter(), "candidate": Counter()}
    hard, soft = [], []
    report = summary["falsifier"] = dict(verdicts=counts, verified_hard_prunes=hard, soft_warnings=soft)
    with baseline(root, temp, args.baseline_ref, args.allow_exploratory) as (wt, old, info):
        summary["baseline"] = info
        for item in items:
            spec, key = request(item), item["id"]
            before = screen_one(wt, old, spec)
            save(dest / "baseline" / f"{key}.json", before)
            counts["baseline"][before["screen"]["verdict"]] += 1
            after = screen_one(root, binary, spec, args.lean_root)
            save(dest / "candidate" / f"{key}.json", after)
            verdict = after["screen"]["verdict"]
            counts["candidate"][verdict] += 1
            validate_screen(item, spec, after, lean, dest)
            if verdict == "falsified":
                hard.append(key)
            if after["warnings"]:
                soft.append(key)
    report["unsupported_rate"] = counts["candidate"]["inconclusive_unsupported"] / 20
    report["restart_parity"] = test_proof(root, "./internal/pipeline", "TestV4WarningRestartParity")
    report["false_hard_prunes"] = [k for k in hard if not k.startswith("F")]
    report["defects_warned"] = [k for k in soft if k.startswith("D") and k != "D5"]
    report["passed"] = (report["unsupported_rate"] <= 0.25 and len(hard) >= 2
                        and not report["false_hard_prunes"] and "D5" not in soft
                        and len(report["defects_warned"]) >= 1)
    return report["passed"]


def semantic_query(root, binary, trust, lean, text, hybrid, check=True):
    return command(root, binary, "mathlib-semantic", "--query", text, "--trust-dir", trust,
                   "--lean-root", lean, "--limit", str(LIMIT), f"--hybrid={str(hybrid).lower()}", check=check)


def ranked(raw, hybrid, row_count=CORPUS_ROWS, limit=LIMIT):
    hits = decode(raw)
    require(type(row_count) is int and row_count > 0 and type(limit) is int and limit > 0
            and isinstance(hits, list) and len(hits) == min(limit, row_count), "invalid semantic result count")
    unique = {}
    for h in hits:
        require(isinstance(h, dict) and set(h) == {"name", "module", "signature", "line", "score", "sources"}
                and all(isinstance(h[k], str) and h[k].strip() for k in ("name", "module", "signature"))
                and type(h["line"]) is int and h["line"] > 0 and type(h["score"]) in (float, int)
                and -1 <= h["score"] <= 2 and isinstance(h["sources"], list)
                and all(isinstance(source, str) for source in h["sources"])
                and 1 <= len(h["sources"]) == len(set(h["sources"]))
                and set(h["sources"]) <= ({"semantic", "loogle"} if hybrid else {"semantic"}), "malformed semantic hit")
        key = (h["name"], h["module"])
        require(key not in unique, "duplicate semantic hit")
        unique[key] = h
    return list(unique.values())


def retrieve(args, binary, queries, hybrid, dest, row_count):
    recalls = []
    for q in queries:
        proc = semantic_query(args.repo_root, binary, args.trust_dir, args.lean_root, q["query"], hybrid)
        hits = ranked(proc.stdout, hybrid, row_count)
        relevant = set(q["relevant_decls"])
        found = relevant.intersection(h["name"] for h in hits)
        recall = len(found) / min(10, len(relevant))
        recalls.append(recall)
        save(dest / (q["id"] + ".json"), dict(q, hybrid=hybrid, top10=hits, found=sorted(found), recall=recall))
    count = sum(r > 0 for r in recalls)
    return {"hits": count, "Hit@10": count / 20, "macro_recall@10": sum(recalls) / 20}


def tamper_vectors(db):
    # Keep the internal vector checksum consistent, in semantic_mathlib.py order.
    rowid, vec = db.execute("SELECT rowid,vector FROM entries ORDER BY rowid LIMIT 1").fetchone()
    updated = bytes([vec[0] ^ 1]) + vec[1:]
    db.execute("UPDATE entries SET vector=? WHERE rowid=?", (updated, rowid))
    checksum = hashlib.sha256()
    rows = db.execute("SELECT module,line,name,signature,vector FROM entries ORDER BY module,line,name,signature")
    for module, line, name, signature, vector in rows:
        row = dict(module=module, line=line, name=name, signature=signature, vector=base64.b64encode(vector).decode())
        checksum.update((canonical(row) + "\n").encode())
    require(db.execute("UPDATE metadata SET vectors_sha256=? WHERE vectors_sha256<>?",
                       (checksum.hexdigest(), checksum.hexdigest())).rowcount == 1, "vector digest unchanged")


def check_install(root, binary, temp, lean):
    # Only generate disposable keys. Do not read or copy the supplied trust's private keys.
    scratch = temp / "install"
    init = [binary, "trust-init", "--dir", scratch, "--lean-root", lean]
    command(root, *init)
    keys = scratch / "keys"
    before = {k.name: file_hash(k) for k in keys.glob("*.ed25519")}
    command(root, *init)
    require(len(before) == 6 and before == {k.name: file_hash(k) for k in keys.glob("*.ed25519")},
            "trust-init did not preserve all six disposable keys")
    runner = scratch / "runners/ar-proof-runner.py"
    require(file_hash(runner) == file_hash(root / "scripts/ar-proof-runner.py")
            and b"mathlib-semantic" in runner.read_bytes(), "missing installed semantic tool")
    return {"scope": "ephemeral", "unchanged_keys": len(before), "runner_sha256": file_hash(runner)}


def dirty_source(root, binary, temp, lean, trust, report):
    clone = temp / "verification/lean"
    pkg = Path(".lake/packages/mathlib")
    checkout = clone / pkg
    checkout.parent.mkdir(parents=True)
    for pin in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        shutil.copyfile(lean / pin, clone / pin)
    command(root, "git", "clone", "--no-hardlinks", "--no-checkout", lean / pkg, checkout)
    command(checkout, "git", "checkout", "--detach", REV)
    require(not command(checkout, "git", "status", "--porcelain", "--", "Mathlib").stdout, "dirty source control")
    report["trust_init"] = check_install(root, binary, temp, clone)
    source = checkout / "Mathlib/Algebra/Group/Defs.lean"
    require(source.is_file() and not source.is_symlink(), "missing tracked source")
    with source.open("a", encoding="utf-8") as f:
        f.write("\n-- Wave 1 source substitution probe\n")
    require(command(checkout, "git", "rev-parse", "HEAD").stdout.strip() == REV, "HEAD moved")
    return command(root, binary, "mathlib-semantic", "--build", "--trust-dir", trust, "--lean-root", clone, check=False)


def rejected(proc, reason):
    require(proc.returncode > 0 and reason in proc.stderr, f"expected rejection: {reason}")
    return {"exit": proc.returncode, "reason": reason}


def tamper_checks(args, binary, temp, report, row_count):
    root, lean = args.repo_root, args.lean_root
    trust = temp / "trust"
    index = trust / "mathlib-index"
    source = args.trust_dir / "mathlib-index"
    trust.mkdir(mode=0o700)
    index.mkdir(mode=0o700)
    shutil.copy2(args.trust_dir / "clearance-policy.json", trust)
    (index / "models").mkdir(mode=0o700)
    shutil.copytree(source / "models" / MODEL, index / "models" / MODEL)
    semantic_db = SEMANTIC + ".sqlite"
    for name in (semantic_db, SEMANTIC + ".receipt.json", LEXICAL):
        shutil.copy2(source / name, index / name)

    def query():
        return semantic_query(root, binary, trust, lean, PATTERN, True, check=False)

    def lexical():
        return decode(command(root, binary, "loogle-local", "--trust-dir", trust, "--lean-root", lean,
                              "--query", PATTERN, "--limit", "100").stdout)

    control = query()
    require(control.returncode == 0 and ranked(control.stdout, True, row_count), "copied index failed positive control")
    report["dirty_source"] = rejected(dirty_source(root, binary, temp, lean, trust, report),
                                      "dirty or untracked Mathlib working tree")
    with closing(sqlite3.connect(index / semantic_db)) as db, db:
        tamper_vectors(db)
        vectors_sha = db.execute("SELECT vectors_sha256 FROM metadata").fetchone()[0]
    report["coordinated_vectors"] = rejected(query(), "semantic sqlite digest rejected")
    # Updating the external digests too must still fail Ed25519 authentication.
    envelope_path = index / (SEMANTIC + ".receipt.json")
    envelope = decode(envelope_path.read_bytes())
    envelope["receipt"].update(vectors_sha256=vectors_sha, sqlite_sha256=file_hash(index / semantic_db))
    envelope_path.write_bytes(canonical(envelope).encode())
    report["unsigned_substitution"] = rejected(query(), "semantic receipt rejected")
    shutil.copy2(source / envelope_path.name, envelope_path)
    shutil.copy2(source / semantic_db, index / semantic_db)
    require([hit["name"] for hit in lexical()] == ["List.map"], "expected a unique lexical control")
    for case in ("fabricated_row", "deleted_final_match"):
        shutil.copy2(source / LEXICAL, index / LEXICAL)
        with closing(sqlite3.connect(index / LEXICAL)) as db, db:
            metadata = db.execute("SELECT * FROM metadata").fetchall()
            sql = ("UPDATE declarations SET name='List.fabricated'" if case == "fabricated_row"
                   else "DELETE FROM declarations")
            require(db.execute(sql + " WHERE name='List.map'").rowcount == 1, "lexical edit failed")
            require(db.execute("SELECT * FROM metadata").fetchall() == metadata, "lexical metadata changed")
        expected = ["List.fabricated"] if case == "fabricated_row" else []
        require([hit["name"] for hit in lexical()] == expected, "ineffective lexical tamper")
        report[case] = rejected(query(), "lexical inventory digest rejected")
    report["offline_bwrap"] = test_proof(root, "./internal/proof", "TestHostSemanticMathlibPinnedModel",
                                        AR_SEMANTIC_MODEL_DIR=str(index / "models" / MODEL),
                                        AR_SEMANTIC_RUNTIME_ROOT=str(root))


def semantic(args, temp, binary, fixture, summary):
    queries = fixture["queries"]
    require(len(queries) == 20 and {q["id"] for q in queries} == {f"Q{i:02}" for i in range(1, 21)}
            and len({q["query"] for q in queries}) == 20, "bad query inventory")
    require(fixture["metadata"] == dict(mathlib_rev=REV, manifest_sha256=MANIFEST)
            and file_hash(args.lean_root / "lake-manifest.json") == MANIFEST, "wrong Mathlib pin")
    index = args.trust_dir / "mathlib-index"
    uri = (index / LEXICAL).as_uri() + "?mode=ro&immutable=1"
    with closing(sqlite3.connect(uri, uri=True)) as db:
        require(db.execute("SELECT manifest_sha256,mathlib_rev FROM metadata").fetchall() == [(MANIFEST, REV)],
                "wrong declaration index")
        names = {n for n, in db.execute("SELECT name FROM declarations")}
    for q in queries:
        decls = q["relevant_decls"]
        require(isinstance(decls, list) and 0 < len(decls) == len(set(decls)) and set(decls) <= names,
                f"{q['id']}: invalid gold declarations")
    receipt = index / (SEMANTIC + ".receipt.json")
    row_count = decode(receipt.read_bytes())["receipt"]["row_count"]
    require(type(row_count) is int and row_count > 0 and (args.allow_exploratory or row_count == CORPUS_ROWS),
            "incomplete semantic index")
    report = summary["semantic"] = {"receipt_sha256": file_hash(receipt), "row_count": row_count, "checks": {}}
    for mode in ("hybrid", "dense"):
        report[mode] = retrieve(args, binary, queries, mode == "hybrid", args.out_dir / "semantic_eval" / mode, row_count)
    tamper_checks(args, binary, temp, report["checks"], row_count)
    report["passed"] = report["hybrid"]["hits"] >= 16 and report["dense"]["hits"] >= 14
    return report["passed"]


def candidate_revision(root, baseline_ref, exploratory):
    if not exploratory:
        require(baseline_ref == BASELINE, "WRONG_BASELINE")
        require(not command(root, "git", "status", "--porcelain").stdout, "DIRTY_CANDIDATE")
    return command(root, "git", "rev-parse", "HEAD").stdout.strip()


def self_test():
    synthetic_home = Path("/home") / "example" / "scratch"
    raw = {"error": f"exception in {synthetic_home}", "stderr": "Bearer synthetic-marker",
           "nested": [{"failure_detail": "/tmp/example", "diagnostic": "sensitive-marker"}],
           "unexpected": "path=/opt/private/file", "status": "verified"}
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "result.json"
        save(path, raw)
        text = path.read_text()
        require(not any(part in text for part in ("/home", "/tmp", "/opt", "marker", "Bearer"))
                and text.count("REDACTED") == 5 and decode(text)["status"] == "verified", "redaction failed")
    hits = [dict(name=f"X{i}", module="Test", signature="True", line=i + 1, score=1, sources=["semantic"])
            for i in range(LIMIT)]
    require(ranked(canonical(hits), False) == hits and ranked(canonical(hits[:1]), False, 1) == hits[:1],
            "valid hit inventory rejected")
    bad = [None, [], hits[:-1], hits[:-1] + hits[:1], hits[:-1] + [None]]
    for key in hits[0]:
        bad.append(hits[:-1] + [dict(hits[-1], **{key: None})])
        bad.append(hits[:-1] + [{k: v for k, v in hits[-1].items() if k != key}])
    for result in bad:
        try:
            ranked(canonical(result), True)
        except ValueError:
            continue
        raise ValueError("invalid hit inventory accepted")
    print("sanitization and semantic inventory checks passed")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--trust-dir", type=Path, default=Path.home() / ".local/state/autoresearcher/trust")
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--out-dir", type=Path)
    parser.add_argument("--baseline-ref", default=BASELINE)
    parser.add_argument("--allow-exploratory", action="store_true", help="allow dirty or alternate revisions; never release evidence")
    parser.add_argument("--self-test-sanitize", action="store_true")
    parser.add_argument("--skip-semantic", action="store_true")
    parser.add_argument("--skip-falsifier", action="store_true")
    args = parser.parse_args()
    if args.self_test_sanitize:
        return self_test()
    if not args.out_dir:
        parser.error("--out-dir is required")
    if args.skip_semantic and args.skip_falsifier:
        parser.error("at least one suite must run")
    root = args.repo_root = args.repo_root.expanduser().resolve()
    args.trust_dir = args.trust_dir.expanduser().resolve()
    args.lean_root = (args.lean_root or root / "verification/lean").expanduser().resolve()
    out = args.out_dir = args.out_dir.expanduser().resolve()
    protected = [args.trust_dir, args.lean_root, root, parser.get_default("trust_dir").resolve()]
    if any(out.is_relative_to(path) for path in protected):
        parser.error("output must be outside the repository, trust and Lean roots")
    out.mkdir(mode=0o700, parents=True, exist_ok=True)
    if any(out.iterdir()):
        parser.error("use a fresh output directory")
    summary = {"passed": False, "release_eligible": False, "full_run": not (args.skip_falsifier or args.skip_semantic),
               "evaluator_sha256": file_hash(Path(__file__)), "fixtures_sha256": {}}
    try:
        candidate = candidate_revision(root, args.baseline_ref, args.allow_exploratory)
        fixtures = root / "docs/plans/v050/fixtures"
        with tempfile.TemporaryDirectory(prefix="ar-w1-") as scratch:
            temp = Path(scratch).resolve()
            binary = temp / "candidate"
            sources = [TRANSLATOR, SOLVER, "scripts/ar-falsify-num.py", "engine/v6/semantic_mathlib.py"]
            summary["candidate"] = build(root, binary, sources)
            passed = []
            for skip, suite, name in [(args.skip_falsifier, falsifier, "w1_falsifier_20.json"),
                                      (args.skip_semantic, semantic, "w1_semantic_queries_20.json")]:
                raw = (fixtures / name).read_bytes()
                summary["fixtures_sha256"][name] = hashlib.sha256(raw).hexdigest()
                if not skip:
                    passed.append(suite(args, temp, binary, decode(raw), summary))
        require(candidate_revision(root, args.baseline_ref, args.allow_exploratory) ==
                summary["candidate"]["commit"] == candidate, "CANDIDATE_MOVED")
        summary["passed"] = all(passed)
        summary["release_eligible"] = summary["passed"] and summary["full_run"] and not args.allow_exploratory
    except Exception as exc:
        summary["error"] = failure_code(exc)
        print(summary["error"], file=sys.stderr)
    finally:
        save(out / "w1_eval_summary.json", summary)
    return 0 if summary["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
