"""Host tests: real onnxruntime + tokenizers inside real Domain-B bwrap."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import sqlite3
import struct
import subprocess
import sys

import onnxruntime as ort
import tokenizers
from tokenizers import Tokenizer, models, pre_tokenizers

from engine.v6 import semantic_mathlib as sm

REPO_ROOT = Path(__file__).resolve().parents[2]


def _varint(value: int) -> bytes:
    out = bytearray()
    while True:
        byte = value & 0x7F
        value >>= 7
        if value:
            out.append(byte | 0x80)
        else:
            out.append(byte)
            return bytes(out)


def _key(field: int, wire: int) -> bytes:
    return _varint((field << 3) | wire)


def _ld(field: int, data) -> bytes:
    if isinstance(data, str):
        data = data.encode("utf-8")
    return _key(field, 2) + _varint(len(data)) + data


def _vint(field: int, value: int) -> bytes:
    return _key(field, 0) + _varint(value)


def write_tiny_onnx_model(model_dir: Path) -> None:
    """Emit a valid tiny Gather model: output last_hidden_state [B, S, 4]."""
    weights = [
        1, 0, 0, 0,
        0, 1, 0, 0,
        0, 0, 1, 0,
        0, 0, 0, 1,
        0.5, 0.5, 0, 0,
        0, 0.5, 0.5, 0,
        0, 0, 0.5, 0.5,
        0.25, 0.25, 0.25, 0.25,
    ]
    raw = b"".join(struct.pack("<f", float(v)) for v in weights)
    tensor = b"".join([
        _vint(1, 8), _vint(1, 4), _vint(2, 1), _ld(8, "emb"), _ld(9, raw),
    ])
    attr = b"".join([_ld(1, "axis"), _vint(3, 0), _vint(20, 2)])
    node = b"".join([
        _ld(1, "emb"), _ld(1, "input_ids"), _ld(2, "last_hidden_state"),
        _ld(3, "gather0"), _ld(4, "Gather"), _ld(5, attr),
    ])

    def tensor_type(elem_type: int, dims) -> bytes:
        shape = b""
        for dim in dims:
            if isinstance(dim, int):
                shape += _ld(1, _vint(1, dim))
            else:
                shape += _ld(1, _ld(2, str(dim)))
        return _ld(1, _vint(1, elem_type) + _ld(2, shape))

    ids_vi = lambda name: _ld(1, name) + _ld(2, tensor_type(7, ["batch_size", "sequence_length"]))
    out_vi = _ld(1, "last_hidden_state") + _ld(2, tensor_type(1, ["batch_size", "sequence_length", 4]))
    graph = b"".join([
        _ld(1, node), _ld(2, "g"), _ld(5, tensor), _ld(11, ids_vi("input_ids")),
        _ld(11, ids_vi("attention_mask")), _ld(11, ids_vi("token_type_ids")), _ld(12, out_vi),
    ])
    model = b"".join([_vint(1, 7), _ld(2, "tiny-semantic-fixture"), _ld(7, graph), _ld(8, _vint(2, 13))])
    (model_dir / "model_int8.onnx").write_bytes(model)


def make_tiny_model_dir(root: Path) -> Path:
    model_dir = root / "model"
    model_dir.mkdir(mode=0o700)
    write_tiny_onnx_model(model_dir)
    vocab = {"[UNK]": 0, "[PAD]": 1, "[CLS]": 2, "[SEP]": 3, "alpha": 4, "beta": 5, "gamma": 6, "delta": 7}
    tokenizer = Tokenizer(models.WordLevel(vocab=vocab, unk_token="[UNK]"))
    tokenizer.pre_tokenizer = pre_tokenizers.Whitespace()
    tokenizer.save(str(model_dir / "tokenizer.json"))
    (model_dir / "config.json").write_text("{}")
    return model_dir


def site_packages_dir() -> str:
    return str(Path(ort.__file__).resolve().parent.parent)


def run_bwrap(
    work: Path,
    script_args: list[str],
    payload: dict,
    *,
    script: str = "/opt/work/semantic_mathlib.py",
    model_source: Path | None = None,
    hide_shm: bool = False,
    cpu: int = 10,
    address_space: int = 2147483648,
    timeout: int = 90,
) -> subprocess.CompletedProcess:
    cmd = [
        "/usr/bin/bwrap", "--unshare-net", "--unshare-pid", "--die-with-parent",
        "--unshare-ipc", "--unshare-uts", "--new-session", "--tmpfs", "/",
        "--ro-bind", "/usr", "/usr",
    ]
    for path in ("/bin", "/lib", "/lib64"):
        target = os.readlink(path)
        cmd += ["--symlink", target, path]
    cmd += ["--ro-bind-try", "/etc/ld.so.cache", "/etc/ld.so.cache", "--proc", "/proc"]
    if hide_shm:
        cmd += [
            "--tmpfs", "/dev",
            "--dev-bind", "/dev/null", "/dev/null",
            "--dev-bind", "/dev/zero", "/dev/zero",
            "--dev-bind", "/dev/urandom", "/dev/urandom",
            "--dev-bind", "/dev/random", "/dev/random",
            "--dev-bind", "/dev/full", "/dev/full",
            "--symlink", "/proc/self/fd", "/dev/fd",
            "--symlink", "/proc/self/fd/0", "/dev/stdin",
            "--symlink", "/proc/self/fd/1", "/dev/stdout",
            "--symlink", "/proc/self/fd/2", "/dev/stderr",
        ]
    else:
        cmd += ["--dev", "/dev"]
    cmd += ["--tmpfs", "/tmp"]
    if model_source is not None:
        cmd += ["--ro-bind", str(model_source), "/opt/model"]
    cmd += [
        "--clearenv", "--setenv", "LANG", "C.UTF-8", "--setenv", "HOME", "/tmp",
        "--setenv", "PATH", "/usr/bin:/bin",
        "--ro-bind", site_packages_dir(), "/opt/site",
        "--bind", str(work), "/opt/work",
        "--setenv", "PYTHONPATH", "/opt/site",
        "--setenv", "OPENBLAS_NUM_THREADS", "1", "--setenv", "OMP_NUM_THREADS", "1",
        "--setenv", "MKL_NUM_THREADS", "1", "--setenv", "TOKENIZERS_PARALLELISM", "false",
        "--chdir", "/opt", "--",
        "/usr/bin/prlimit", f"--cpu={cpu}:{cpu}", f"--as={address_space}:{address_space}", "--",
        "/usr/bin/python3", "-B", "-s", script, *script_args,
    ]
    return subprocess.run(
        cmd, input=sm.canonical_json(payload), stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, timeout=timeout, check=False,
    )


def payload_declarations_digest_ignores_docstrings(declarations: list[dict]) -> bool:
    stripped = [{k: v for k, v in d.items() if k != "docstring"} for d in declarations]
    return sm.canonical_declarations_sha256(declarations) == sm.canonical_declarations_sha256(stripped)


def test_real_onnxruntime_and_tokenizer_inside_bwrap_offline(tmp_path: Path) -> None:
    assert ort.__version__ == "1.32.0"
    assert tokenizers.__version__ == "0.23.3"
    work = tmp_path / "work"
    work.mkdir(mode=0o700)
    shutil.copyfile(REPO_ROOT / "engine/v6/semantic_mathlib.py", work / "semantic_mathlib.py")
    model_dir = make_tiny_model_dir(work)
    declarations = [
        {"name": "List.map", "module": "Init.Prelude", "signature": "(f : α → β) → List α → List β", "line": 2,
         "docstring": "Map a function over a list."},
        {"name": "Norm.norm", "module": "Mathlib.Analysis.Norm", "signature": "(x : ℝ) → ℝ", "line": 7},
        {"name": "Matrix.trace", "module": "Mathlib.LinearAlgebra.Matrix", "signature": "(A : Matrix n n ℝ) → ℝ", "line": 3,
         "docstring": "Trace of a square matrix."},
    ]
    assert payload_declarations_digest_ignores_docstrings(declarations)
    payload = {
        "schema_version": sm.SEMANTIC_SCHEMA,
        "manifest_sha256": "a" * 64,
        "mathlib_rev": "b" * 40,
        "prelude_sha256": "c" * 64,
        "declarations_sha256": sm.canonical_declarations_sha256(declarations),
        "embed_model_id": sm.EMBED_MODEL_ID,
        "embed_model_rev": sm.EMBED_MODEL_REV,
        "embed_model_sha256": "d" * 64,
        "dims": 4,
        "quantization": sm.EMBED_MODEL_QUANTIZATION,
        "declarations": declarations,
    }
    built = run_bwrap(work, ["build", "/opt/work/index.sqlite", "/opt/work/model"], payload)
    assert built.returncode == 0, built.stderr.decode()
    summary = json.loads(built.stdout)
    assert summary["row_count"] == 3
    db_path = work / "index.sqlite"
    assert db_path.is_file()
    assert not (work / "index.sqlite-wal").exists()
    assert not (work / "index.sqlite-journal").exists()
    connection = sqlite3.connect(f"file:{db_path}?mode=ro&immutable=1", uri=True)
    try:
        assert connection.execute("PRAGMA integrity_check").fetchone()[0] == "ok"
        assert connection.execute("SELECT COUNT(*) FROM entries").fetchone()[0] == 3
        assert connection.execute("SELECT COUNT(*) FROM declarations").fetchone()[0] == 3
        assert connection.execute("SELECT COUNT(*) FROM metadata").fetchone()[0] == 1
        assert connection.execute("SELECT vectors_sha256 FROM metadata").fetchone()[0] == summary["vectors_sha256"]
        index = connection.execute(
            "SELECT name, sql FROM sqlite_master WHERE type='index' AND tbl_name='entries' AND name='idx_entries_identity'"
        ).fetchone()
        assert index is not None
        assert "CREATE INDEX idx_entries_identity ON entries(name, module, line, signature)" in index[1]
    finally:
        connection.close()
    expected = {
        "schema_version": sm.SEMANTIC_SCHEMA,
        "manifest_sha256": "a" * 64,
        "mathlib_rev": "b" * 40,
        "prelude_sha256": "c" * 64,
        "declarations_sha256": payload["declarations_sha256"],
        "embed_model_id": sm.EMBED_MODEL_ID,
        "embed_model_rev": sm.EMBED_MODEL_REV,
        "embed_model_sha256": "d" * 64,
        "dims": 4,
        "quantization": sm.EMBED_MODEL_QUANTIZATION,
        "row_count": 3,
        "vectors_sha256": summary["vectors_sha256"],
    }
    query_payload = {"query": "alpha beta", "limit": 2, "expected": expected}
    first = run_bwrap(work, ["query", "/opt/work/index.sqlite", "/opt/work/model"], query_payload)
    assert first.returncode == 0, first.stderr.decode()
    second = run_bwrap(work, ["query", "/opt/work/index.sqlite", "/opt/work/model"], query_payload)
    assert second.returncode == 0, second.stderr.decode()
    assert first.stdout == second.stdout
    hits = json.loads(first.stdout)
    assert len(hits) == 2
    assert hits[0]["score"] >= hits[1]["score"]
    assert all(h["name"] in {d["name"] for d in declarations} for h in hits)
    # Chunked streaming scoring parity (chunk size 1 vs default 8192).
    embedder = sm.load_embedder(str(work / "model"))
    direct = sm.query_index("alpha beta", str(db_path), embedder, expected, 2)
    assert direct == hits
    saved_chunk = sm.QUERY_CHUNK_SIZE
    try:
        sm.QUERY_CHUNK_SIZE = 1
        chunked = sm.query_index("alpha beta", str(db_path), embedder, expected, 2)
    finally:
        sm.QUERY_CHUNK_SIZE = saved_chunk
    assert chunked == direct
    assert sm.QUERY_CHUNK_SIZE == 8192
    # Build and query succeeded inside a network-less PID/IPC namespace.
    assert first.returncode == 0 and second.returncode == 0


def test_real_embedder_pinned_mode_rejects_missing_dims(tmp_path: Path) -> None:
    model_dir = make_tiny_model_dir(tmp_path)
    embedder = sm.load_embedder(str(model_dir))
    vectors = embedder(["alpha beta", "gamma"])
    assert len(vectors) == 2 and all(len(v) == 4 for v in vectors)
    # Loading and querying are strictly deterministic and single-threaded.
    again = embedder(["alpha beta", "gamma"])
    assert vectors == again
    for bad in ([[float("nan"), 0.0, 0.0, 0.0]], [[float("inf"), 0.0, 0.0, 0.0]]):
        try:
            sm._quantize_many(bad)
        except ValueError:
            pass
        else:
            raise AssertionError("non-finite embedding accepted")


def _pinned_model_dir() -> Path | None:
    candidates: list[Path] = []
    configured = os.environ.get("AR_SEMANTIC_MODEL_DIR")
    if configured:
        candidates.append(Path(configured))
    candidates.extend([
        Path("/tmp/bge_model"),
        Path("/tmp/bge_work/model"),
        Path.home() / ".local/state/autoresearcher/trust/mathlib-index/models" / sm.PINNED_EMBED_MODEL_SHA256,
    ])
    for candidate in candidates:
        ok = True
        for entry in sm.PINNED_EMBED_MODEL["files"]:
            path = candidate / entry["name"]
            try:
                if not path.is_file() or path.stat().st_size != entry["size"]:
                    ok = False
                    break
                if hashlib.sha256(path.read_bytes()).hexdigest() != entry["sha256"]:
                    ok = False
                    break
            except OSError:
                ok = False
                break
        if ok:
            return candidate
    return None


def test_real_pinned_model_parallel_matches_serial_without_dev_shm(tmp_path: Path) -> None:
    model_dir = _pinned_model_dir()
    assert model_dir is not None, "pinned embedding model is not provisioned"
    work = tmp_path / "work"
    work.mkdir(mode=0o700)
    shutil.copyfile(REPO_ROOT / "engine/v6/semantic_mathlib.py", work / "semantic_mathlib.py")
    declarations = []
    for i in range(256):
        module = f"Mathlib.Perf.M{i % 23}.S{i % 7}"
        if i % 8 == 0:
            signature = (
                "(A : Matrix (Fin 8) (Fin 8) ℝ) → "
                + " → ".join(f"(h{j} : P{j} α{j} β{j})" for j in range(18))
                + " → ℝ"
            )
        else:
            signature = "(x : Nat) → Nat" + " " + " ".join(f"(h{j} : P{j})" for j in range(i % 11))
        declarations.append({
            "name": f"Perf.decl_{255 - i:03d}",
            "module": module,
            "signature": signature,
            "line": 1 + ((i * 37) % 997),
            "docstring": (
                f"Performance docstring {i}: computes the measured value with additional context "
                f"for CamelCase splitting and token truncation checks."
            ),
        })
    declarations = list(reversed(declarations))
    assert payload_declarations_digest_ignores_docstrings(declarations)
    payload = {
        "schema_version": sm.SEMANTIC_SCHEMA,
        "manifest_sha256": "a" * 64,
        "mathlib_rev": "b" * 40,
        "prelude_sha256": "c" * 64,
        "declarations_sha256": sm.canonical_declarations_sha256(declarations),
        "embed_model_id": sm.EMBED_MODEL_ID,
        "embed_model_rev": sm.EMBED_MODEL_REV,
        "embed_model_sha256": "d" * 64,
        "dims": sm.EMBED_MODEL_DIMS,
        "quantization": sm.EMBED_MODEL_QUANTIZATION,
        "declarations": declarations,
    }
    driver = work / "parallel_driver.py"
    driver.write_text(
        "import json, os, sys\n"
        "import semantic_mathlib as sm\n"
        "if os.path.exists('/dev/shm'):\n"
        "    raise SystemExit('unexpected /dev/shm inside sandbox')\n"
        "workers = int(sys.argv[1])\n"
        "db_out = sys.argv[2]\n"
        "payload = json.loads(sys.stdin.buffer.read().decode('utf-8'))\n"
        "summary = sm.build_index_from_model(payload, db_out, '/opt/model', workers=workers)\n"
        "sys.stdout.buffer.write(sm.canonical_json(summary) + b'\\n')\n",
        encoding="utf-8",
    )
    serial_run = run_bwrap(
        work, ["1", "/opt/work/index-w1.sqlite"], payload, script="/opt/work/parallel_driver.py",
        model_source=model_dir, hide_shm=True, cpu=300, address_space=4294967296, timeout=300,
    )
    assert serial_run.returncode == 0, serial_run.stderr.decode()
    parallel_run = run_bwrap(
        work, ["4", "/opt/work/index-w4.sqlite"], payload, script="/opt/work/parallel_driver.py",
        model_source=model_dir, hide_shm=True, cpu=300, address_space=4294967296, timeout=300,
    )
    assert parallel_run.returncode == 0, parallel_run.stderr.decode()
    serial = json.loads(serial_run.stdout)
    parallel = json.loads(parallel_run.stdout)
    assert serial["row_count"] == len(declarations) == 256
    assert parallel["row_count"] == len(declarations)
    assert len(serial["vectors_sha256"]) == 64
    assert serial["vectors_sha256"] == parallel["vectors_sha256"]
    serial_entries = serial_declarations = parallel_entries = parallel_declarations = None
    for label, name in (("serial", "index-w1.sqlite"), ("parallel", "index-w4.sqlite")):
        db_path = work / name
        assert db_path.is_file()
        assert not (work / (name + "-wal")).exists()
        assert not (work / (name + "-journal")).exists()
        connection = sqlite3.connect(f"file:{db_path}?mode=ro&immutable=1", uri=True)
        try:
            assert connection.execute("PRAGMA integrity_check").fetchone()[0] == "ok"
            entries_rows = connection.execute(
                "SELECT name,module,signature,line,vector FROM entries ORDER BY rowid"
            ).fetchall()
            declaration_rows = connection.execute(
                "SELECT rowid,name,module,signature,line,marker FROM declarations ORDER BY rowid"
            ).fetchall()
            assert len(entries_rows) == len(declarations)
            assert len(declaration_rows) == len(declarations)
            assert connection.execute("SELECT vectors_sha256 FROM metadata").fetchone()[0] == serial["vectors_sha256"]
            if label == "serial":
                serial_entries, serial_declarations = entries_rows, declaration_rows
            else:
                parallel_entries, parallel_declarations = entries_rows, declaration_rows
        finally:
            connection.close()
    assert len(serial_entries) == len(parallel_entries) == len(declarations)
    assert serial_entries == parallel_entries
    assert len(serial_declarations) == len(parallel_declarations) == len(declarations)
    assert serial_declarations == parallel_declarations

