#!/usr/bin/env python3
"""Offline deterministic semantic Mathlib4 index builder and query engine.

The Go controller authenticates the pinned git source tree, model files and
Ed25519-signed receipt. This module only embeds declaration signatures with a
single-threaded INT8 ONNX model and serves deterministic dense retrieval from an
immutable SQLite artifact inside a Domain-B sandbox (--unshare-net).
"""

from __future__ import annotations

import base64
import hashlib
import json
import math
import os
import re
import selectors
import signal
import sqlite3
import struct
import sys
from typing import Any, Callable, Iterable

SEMANTIC_SCHEMA = "ar.semantic_mathlib_index.v1"
EMBED_MODEL_ID = "Xenova/bge-small-en-v1.5"
EMBED_MODEL_REV = "ea104dacec62c0de699686887e3f920caeb4f3e3"
EMBED_MODEL_DIMS = 384
EMBED_MODEL_QUANTIZATION = "int8_symmetric_unit_norm"
PINNED_EMBED_MODEL = {
    "dims": 384,
    "files": [
        {"name": "config.json", "sha256": "fa73f90bf92c8cace1fbcb709626306f2bdbc9ea3e5b5f94b440df9b6aa56350", "size": 683},
        {"name": "model_int8.onnx", "sha256": "bf64d05457cb391fa88d045faf5927a15ea36d96228ddf23ea970087afdc1197", "size": 33760831},
        {"name": "tokenizer.json", "sha256": "d241a60d5e8f04cc1b2b3e9ef7a4921b27bf526d9f6050ab90f9267a1f9e5c66", "size": 711396},
    ],
    "id": "Xenova/bge-small-en-v1.5",
    "quantization": "int8_symmetric_unit_norm",
    "revision": "ea104dacec62c0de699686887e3f920caeb4f3e3",
}
PINNED_EMBED_MODEL_SHA256 = "f0d8f6eeb64205f9a9172d817e85e86239838408047ea640a8650bf52e0fbb73"
MAX_INPUT_BYTES = 512 << 20
MAX_QUERY_BYTES = 1024
MAX_EMBED_DIMS = 4096
BUILD_BATCH_SIZE = 16
MAX_DOCSTRING_BYTES = 1024
QUERY_PREFIX = "Represent this sentence for searching relevant passages: "
_MAX_BUILD_FRAME_BYTES = BUILD_BATCH_SIZE * MAX_EMBED_DIMS
_FRAME_HEADER = struct.Struct(">II")
_IDENTIFIER_SEPARATORS = re.compile(r"[._']")
_CAMEL_BOUNDARY = re.compile(r"([a-z0-9])([A-Z])|([A-Z]+)([A-Z][a-z])")


def canonical_json(value: Any) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def sha256_hex(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def embed_manifest_sha256(manifest: dict[str, Any] | None = None) -> str:
    return sha256_hex(canonical_json(PINNED_EMBED_MODEL if manifest is None else manifest))


def canonical_declarations_sha256(declarations: Iterable[dict[str, Any]]) -> str:
    required = {"name", "module", "signature", "line"}
    allowed = required | {"docstring"}
    items = []
    for d in declarations:
        if not isinstance(d, dict):
            raise ValueError("declaration must be a closed object")
        keys = set(d)
        if not required.issubset(keys) or not keys.issubset(allowed):
            raise ValueError("declaration must be a closed object")
        name, module, signature, line = d["name"], d["module"], d["signature"], d["line"]
        if (not isinstance(name, str) or not name or not isinstance(module, str) or not module or
                not isinstance(signature, str) or not isinstance(line, int) or isinstance(line, bool) or line < 1):
            raise ValueError("invalid declaration record")
        if "docstring" in d:
            docstring = d["docstring"]
            if not isinstance(docstring, str) or len(docstring.encode("utf-8")) > MAX_DOCSTRING_BYTES:
                raise ValueError("invalid declaration docstring")
        items.append({"line": line, "module": module, "name": name, "signature": signature})
    items.sort(key=lambda x: (x["module"], x["line"], x["name"], x["signature"]))
    return sha256_hex(canonical_json(items))


def _round_half_away(value: float) -> int:
    return int(value + 0.5) if value >= 0 else -int(-value + 0.5)


def quantize_unit_vector(values: Iterable[float]) -> bytes:
    """Quantize a vector to symmetric int8 after unit L2 normalization."""
    vec = [float(v) for v in values]
    if not vec or any(not math.isfinite(v) for v in vec):
        raise ValueError("non-finite or empty embedding vector")
    norm = math.sqrt(sum(v * v for v in vec))
    if norm == 0.0:
        return bytes(len(vec))
    out = bytearray(len(vec))
    for i, v in enumerate(vec):
        scaled = (v / norm) * 127.0
        q = _round_half_away(scaled)
        if q > 127:
            q = 127
        elif q < -127:
            q = -127
        out[i] = q & 0xFF
    return bytes(out)


def _int8_values(blob: bytes) -> list[int]:
    return [b - 256 if b > 127 else b for b in blob]


def vectors_sha256(entries: Iterable[tuple[dict[str, Any], bytes]]) -> str:
    rows = []
    for decl, vec in entries:
        rows.append({
            "line": decl["line"], "module": decl["module"], "name": decl["name"],
            "signature": decl["signature"], "vector": base64.b64encode(vec).decode("ascii"),
        })
    rows.sort(key=lambda x: (x["module"], x["line"], x["name"], x["signature"]))
    h = hashlib.sha256()
    for row in rows:
        h.update(canonical_json(row))
        h.update(b"\n")
    return h.hexdigest()


def split_identifier(text: str) -> str:
    def split_camel(match: re.Match[str]) -> str:
        if match.group(1) is not None:
            return f"{match.group(1)} {match.group(2)}"
        return f"{match.group(3)} {match.group(4)}"
    text = _IDENTIFIER_SEPARATORS.sub(" ", text)
    text = _CAMEL_BOUNDARY.sub(split_camel, text)
    return " ".join(text.split())


def document_text(name: str, module: str, signature: str, docstring: str = "") -> str:
    parts = [split_identifier(name)]
    if docstring.strip():
        parts.append(" ".join(docstring.split()))
    parts.append(split_identifier(module.removeprefix("Mathlib.")))
    parts.append(signature)
    return " | ".join(parts)


def load_embedder(model_dir: str) -> Callable[[list[str]], list[list[float]]]:
    """Load pinned ONNX/tokenizer files with strict single-thread execution."""
    import numpy as np
    import onnxruntime as ort
    from tokenizers import Tokenizer

    model_path = os.path.join(model_dir, "model_int8.onnx")
    tokenizer_path = os.path.join(model_dir, "tokenizer.json")
    config_path = os.path.join(model_dir, "config.json")
    for path in (model_path, tokenizer_path, config_path):
        if not os.path.isfile(path):
            raise ValueError("missing embedding model file")
    tokenizer = Tokenizer.from_file(tokenizer_path)
    tokenizer.enable_truncation(max_length=96)
    pad_id = tokenizer.token_to_id("[PAD]")
    if pad_id is None:
        pad_id = 0
    tokenizer.enable_padding(pad_id=pad_id, pad_token="[PAD]")
    options = ort.SessionOptions()
    options.intra_op_num_threads = 1
    options.inter_op_num_threads = 1
    options.execution_mode = ort.ExecutionMode.ORT_SEQUENTIAL
    options.graph_optimization_level = ort.GraphOptimizationLevel.ORT_ENABLE_ALL
    options.log_severity_level = 3
    session = ort.InferenceSession(model_path, sess_options=options, providers=["CPUExecutionProvider"])
    input_names = [i.name for i in session.get_inputs()]
    output_names = [o.name for o in session.get_outputs()]

    def embed(texts: list[str]) -> list[list[float]]:
        encodings = tokenizer.encode_batch(list(texts))
        ids = np.asarray([e.ids for e in encodings], dtype=np.int64)
        mask = np.asarray([e.attention_mask for e in encodings], dtype=np.int64)
        feeds: dict[str, Any] = {}
        for name in input_names:
            if name == "input_ids":
                feeds[name] = ids
            elif name == "attention_mask":
                feeds[name] = mask
            elif name == "token_type_ids":
                feeds[name] = np.zeros_like(ids)
            elif name == "position_ids":
                feeds[name] = np.broadcast_to(np.arange(ids.shape[1], dtype=np.int64), ids.shape).copy()
            else:
                raise ValueError("unsupported ONNX input")
        outputs = session.run(output_names, feeds)
        arr = outputs[0]
        if arr.ndim == 3:
            arr = arr[:, 0, :]
        if arr.ndim != 2:
            raise ValueError("unexpected ONNX output rank")
        matrix = np.asarray(arr, dtype=np.float64)
        norms = np.linalg.norm(matrix, axis=1, keepdims=True)
        norms[norms == 0.0] = 1.0
        matrix = matrix / norms
        return matrix.tolist()

    return embed


QUERY_CHUNK_SIZE = 8192


def _quantize_many(vectors: list[list[float]]) -> list[bytes]:
    try:
        import numpy as np
    except ModuleNotFoundError:
        if not vectors:
            raise ValueError("invalid embedding matrix")
        dims = len(vectors[0])
        if dims == 0:
            raise ValueError("invalid embedding matrix")
        out: list[bytes] = []
        for vec in vectors:
            if len(vec) != dims:
                raise ValueError("invalid embedding matrix")
            out.append(quantize_unit_vector(vec))
        return out
    arr = np.asarray(vectors, dtype=np.float64)
    if arr.ndim != 2 or arr.shape[0] == 0 or arr.shape[1] == 0:
        raise ValueError("invalid embedding matrix")
    if not bool(np.isfinite(arr).all()):
        raise ValueError("non-finite embedding matrix")
    norms = np.linalg.norm(arr, axis=1, keepdims=True)
    norms[norms == 0.0] = 1.0
    scaled = (arr / norms) * 127.0
    rounded = np.where(scaled >= 0, np.floor(scaled + 0.5), -np.floor(-scaled + 0.5))
    rounded = np.clip(rounded, -127, 127).astype(np.int8)
    return [rounded[i].tobytes() for i in range(rounded.shape[0])]


def _build_batches(texts: list[str]) -> list[list[tuple[int, str]]]:
    length_order = sorted(range(len(texts)), key=lambda i: (len(texts[i]), i))
    return [
        [(i, texts[i]) for i in length_order[start:start + BUILD_BATCH_SIZE]]
        for start in range(0, len(length_order), BUILD_BATCH_SIZE)
    ]


def _resolve_build_workers(batch_count: int, workers: int | None) -> int:
    if workers is None:
        if batch_count < 16:
            return 1
        return min(4, max(1, (os.cpu_count() or 1) // 2))
    if not isinstance(workers, int) or isinstance(workers, bool) or workers < 1 or workers > 64:
        raise ValueError("invalid worker count")
    if batch_count > 0 and workers > batch_count:
        return batch_count
    return workers


def _waitpid_no_intr(pid: int) -> int:
    while True:
        try:
            return os.waitpid(pid, 0)[1]
        except InterruptedError:
            continue


def _write_all(fd: int, data: bytes) -> None:
    view = memoryview(data)
    while view:
        try:
            written = os.write(fd, view)
        except InterruptedError:
            continue
        if written <= 0:
            raise OSError("short pipe write")
        view = view[written:]


def _embed_batches_sequential(
    batches: list[list[tuple[int, str]]],
    embed_fn: Callable[[list[str]], list[list[float]]],
) -> list[bytes]:
    if not batches:
        return []
    max_idx = max(index for batch in batches for index, _ in batch)
    vectors: list[bytes | None] = [None] * (max_idx + 1)
    for batch in batches:
        embedded = embed_fn([text for _, text in batch])
        if len(embedded) != len(batch):
            raise ValueError("embedding count mismatch")
        quantized = _quantize_many(embedded)
        for (orig_idx, _), vec in zip(batch, quantized):
            if vectors[orig_idx] is not None:
                raise ValueError("duplicate embedding batch index")
            vectors[orig_idx] = bytes(vec)
    if any(vec is None for vec in vectors):
        raise ValueError("incomplete embedding batches")
    return [bytes(vec) for vec in vectors if vec is not None]


def _embed_batches_parallel(
    model_dir: str,
    batches: list[list[tuple[int, str]]],
    workers: int,
) -> list[bytes]:
    """Embed fixed length-sorted batches using fork+pipe only (no /dev/shm)."""
    if not isinstance(model_dir, str) or not model_dir:
        raise ValueError("invalid model directory")
    if not batches:
        return []
    if not isinstance(workers, int) or isinstance(workers, bool) or workers < 1:
        raise ValueError("invalid worker count")
    max_idx = -1
    for batch in batches:
        if not isinstance(batch, list) or not batch:
            raise ValueError("empty embedding batch")
        for item in batch:
            if not isinstance(item, tuple) or len(item) != 2:
                raise ValueError("invalid embedding batch item")
            orig_idx, text = item
            if (not isinstance(orig_idx, int) or isinstance(orig_idx, bool) or orig_idx < 0 or
                    not isinstance(text, str)):
                raise ValueError("invalid embedding batch item")
            if orig_idx > max_idx:
                max_idx = orig_idx
    worker_count = min(workers, len(batches))
    r_fds: list[int] = []
    w_fds: list[int] = []
    pids: list[int] = []
    reaped: set[int] = set()
    closed_r: set[int] = set()
    try:
        for _ in range(worker_count):
            read_fd, write_fd = os.pipe()
            r_fds.append(read_fd)
            w_fds.append(write_fd)
        for worker in range(worker_count):
            pid = os.fork()
            if pid == 0:
                exit_code = 0
                try:
                    for fd in r_fds:
                        try:
                            os.close(fd)
                        except OSError:
                            pass
                    for index, fd in enumerate(w_fds):
                        if index != worker:
                            try:
                                os.close(fd)
                            except OSError:
                                pass
                    embedder = load_embedder(model_dir)
                    for batch_idx in range(worker, len(batches), worker_count):
                        batch = batches[batch_idx]
                        embedded = embedder([text for _, text in batch])
                        if len(embedded) != len(batch):
                            raise ValueError("embedding count mismatch")
                        quantized = _quantize_many(embedded)
                        if len(quantized) != len(batch):
                            raise ValueError("embedding count mismatch")
                        dims = len(quantized[0])
                        if dims <= 0 or any(len(vec) != dims for vec in quantized):
                            raise ValueError("invalid embedding dimension mismatch")
                        flat = b"".join(bytes(vec) for vec in quantized)
                        if len(flat) > _MAX_BUILD_FRAME_BYTES:
                            raise ValueError("invalid embedding byte length")
                        _write_all(w_fds[worker], _FRAME_HEADER.pack(batch_idx, len(flat)) + flat)
                except BaseException as exc:
                    exit_code = 1
                    try:
                        os.write(2, f"semantic_mathlib worker {worker}: {type(exc).__name__}\n".encode())
                    except OSError:
                        pass
                finally:
                    try:
                        os.close(w_fds[worker])
                    except OSError:
                        pass
                os._exit(exit_code)
            pids.append(pid)
        for fd in w_fds:
            try:
                os.close(fd)
            except OSError:
                pass
        w_fds.clear()
        results: dict[int, bytes] = {}
        selector = selectors.DefaultSelector()
        buffers = {fd: bytearray() for fd in r_fds}
        fd_to_worker = {fd: worker for worker, fd in enumerate(r_fds)}
        expected_for_worker = {
            worker: set(range(worker, len(batches), worker_count)) for worker in range(worker_count)
        }
        seen_for_worker = {worker: set() for worker in range(worker_count)}
        failure: BaseException | None = None
        try:
            for fd in r_fds:
                selector.register(fd, selectors.EVENT_READ, fd)
            while len(closed_r) < len(r_fds) and failure is None:
                events = selector.select()
                for key, _ in events:
                    fd = key.fd
                    worker = fd_to_worker[fd]
                    try:
                        chunk = os.read(fd, 65536)
                    except InterruptedError:
                        continue
                    except OSError as exc:
                        failure = exc
                        break
                    if not chunk:
                        selector.unregister(fd)
                        os.close(fd)
                        closed_r.add(fd)
                        if buffers[fd]:
                            failure = ValueError("truncated embedding worker frame")
                            break
                        pid = pids[worker]
                        status = _waitpid_no_intr(pid)
                        reaped.add(pid)
                        if not os.WIFEXITED(status) or os.WEXITSTATUS(status) != 0:
                            failure = ValueError("embedding worker failed")
                            break
                        if seen_for_worker[worker] != expected_for_worker[worker]:
                            failure = ValueError("incomplete embedding worker batches")
                            break
                        continue
                    buf = buffers[fd]
                    buf.extend(chunk)
                    while len(buf) >= _FRAME_HEADER.size:
                        batch_idx, byte_len = _FRAME_HEADER.unpack_from(buf, 0)
                        if (batch_idx >= len(batches) or byte_len == 0 or
                                byte_len > _MAX_BUILD_FRAME_BYTES):
                            failure = ValueError("invalid embedding worker frame")
                            break
                        total = _FRAME_HEADER.size + byte_len
                        if len(buf) < total:
                            break
                        if byte_len % len(batches[batch_idx]) != 0:
                            failure = ValueError("invalid embedding worker byte length")
                            break
                        if batch_idx in results:
                            failure = ValueError("duplicate embedding worker batch")
                            break
                        payload = bytes(buf[_FRAME_HEADER.size:total])
                        del buf[:total]
                        results[batch_idx] = payload
                        seen_for_worker[worker].add(batch_idx)
                    if failure is not None:
                        break
        finally:
            selector.close()
            for fd in r_fds:
                if fd not in closed_r:
                    try:
                        os.close(fd)
                    except OSError:
                        pass
                    closed_r.add(fd)
        if failure is not None:
            raise failure
        for pid in pids:
            if pid in reaped:
                continue
            status = _waitpid_no_intr(pid)
            reaped.add(pid)
            if not os.WIFEXITED(status) or os.WEXITSTATUS(status) != 0:
                failure = ValueError("embedding worker failed")
        if failure is not None:
            raise failure
        if set(results) != set(range(len(batches))):
            raise ValueError("incomplete embedding worker batches")
        dims: int | None = None
        vectors: list[bytes | None] = [None] * (max_idx + 1)
        for batch_idx, flat in results.items():
            batch = batches[batch_idx]
            nvec = len(batch)
            if len(flat) % nvec != 0:
                raise ValueError("invalid embedding worker byte length")
            batch_dims = len(flat) // nvec
            if batch_dims <= 0 or (dims is not None and batch_dims != dims):
                raise ValueError("invalid embedding dimension mismatch")
            dims = batch_dims
            for offset, (orig_idx, _) in enumerate(batch):
                if vectors[orig_idx] is not None:
                    raise ValueError("duplicate embedding batch index")
                start = offset * batch_dims
                vectors[orig_idx] = flat[start:start + batch_dims]
        if any(vec is None for vec in vectors):
            raise ValueError("incomplete embedding batches")
        return [bytes(vec) for vec in vectors if vec is not None]
    finally:
        for fd in r_fds:
            if fd not in closed_r:
                try:
                    os.close(fd)
                except OSError:
                    pass
                closed_r.add(fd)
        for fd in w_fds:
            try:
                os.close(fd)
            except OSError:
                pass
        remaining = [pid for pid in pids if pid not in reaped]
        for pid in remaining:
            try:
                os.kill(pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
        for pid in remaining:
            try:
                _waitpid_no_intr(pid)
            except ChildProcessError:
                pass
            reaped.add(pid)


def _prepare_build(payload: dict[str, Any]) -> tuple[list[dict[str, Any]], list[list[tuple[int, str]]], int]:
    required = {
        "schema_version", "manifest_sha256", "mathlib_rev", "prelude_sha256", "declarations_sha256",
        "embed_model_id", "embed_model_rev", "embed_model_sha256", "dims", "quantization", "declarations",
    }
    if not isinstance(payload, dict) or set(payload) != required or payload["schema_version"] != SEMANTIC_SCHEMA:
        raise ValueError("invalid semantic build payload")
    declarations = payload["declarations"]
    if not isinstance(declarations, list) or not declarations:
        raise ValueError("empty semantic declarations")
    if canonical_declarations_sha256(declarations) != payload["declarations_sha256"]:
        raise ValueError("declarations digest mismatch")
    dims = payload["dims"]
    if not isinstance(dims, int) or isinstance(dims, bool) or dims < 1 or dims > MAX_EMBED_DIMS:
        raise ValueError("invalid embedding dimensions")
    ordered = sorted(declarations, key=lambda d: (d["module"], d["line"], d["name"], d["signature"]))
    texts = [
        document_text(d["name"], d["module"], d["signature"], d.get("docstring", ""))
        for d in ordered
    ]
    return ordered, _build_batches(texts), dims


def _write_index(
    payload: dict[str, Any],
    db_path: str,
    ordered: list[dict[str, Any]],
    dims: int,
    vectors: list[bytes],
) -> dict[str, Any]:
    if len(vectors) != len(ordered):
        raise ValueError("embedding count mismatch")
    for vec in vectors:
        if not isinstance(vec, (bytes, bytearray)) or len(vec) != dims:
            raise ValueError("embedding dimension mismatch")
    vectors = [bytes(vec) for vec in vectors]
    connection = sqlite3.connect(db_path)
    try:
        connection.execute("PRAGMA journal_mode=OFF")
        connection.execute("PRAGMA synchronous=OFF")
        connection.execute("PRAGMA temp_store=MEMORY")
        connection.execute(
            "CREATE TABLE metadata(schema_version TEXT NOT NULL,manifest_sha256 TEXT NOT NULL,mathlib_rev TEXT NOT NULL,"
            "prelude_sha256 TEXT NOT NULL,declarations_sha256 TEXT NOT NULL,embed_model_id TEXT NOT NULL,"
            "embed_model_rev TEXT NOT NULL,embed_model_sha256 TEXT NOT NULL,dims INTEGER NOT NULL,"
            "quantization TEXT NOT NULL,row_count INTEGER NOT NULL,vectors_sha256 TEXT NOT NULL)"
        )
        connection.execute(
            "CREATE TABLE entries(rowid INTEGER PRIMARY KEY,name TEXT NOT NULL,module TEXT NOT NULL,"
            "signature TEXT NOT NULL,line INTEGER NOT NULL,vector BLOB NOT NULL)"
        )
        connection.execute(
            "CREATE INDEX idx_entries_identity ON entries(name, module, line, signature)"
        )
        connection.execute(
            "CREATE VIRTUAL TABLE declarations USING fts5(name,module,signature,line UNINDEXED,marker)"
        )
        vector_rows = list(zip(ordered, vectors))
        vec_sha = vectors_sha256(vector_rows)
        connection.execute(
            "INSERT INTO metadata VALUES(?,?,?,?,?,?,?,?,?,?,?,?)",
            (
                SEMANTIC_SCHEMA, payload["manifest_sha256"], payload["mathlib_rev"], payload["prelude_sha256"],
                payload["declarations_sha256"], payload["embed_model_id"], payload["embed_model_rev"],
                payload["embed_model_sha256"], dims, payload["quantization"], len(ordered), vec_sha,
            ),
        )
        connection.executemany(
            "INSERT INTO entries(name,module,signature,line,vector) VALUES(?,?,?,?,?)",
            [(d["name"], d["module"], d["signature"], d["line"], sqlite3.Binary(v)) for d, v in vector_rows],
        )
        connection.executemany(
            "INSERT INTO declarations VALUES(?,?,?,?,'alltypes')",
            [(d["name"], d["module"], d["signature"], d["line"]) for d in ordered],
        )
        connection.commit()
    finally:
        connection.close()
    return {"row_count": len(ordered), "vectors_sha256": vec_sha}


def build_index(payload: dict[str, Any], db_path: str, embed_fn: Callable[[list[str]], list[list[float]]]) -> dict[str, Any]:
    ordered, batches, dims = _prepare_build(payload)
    vectors = _embed_batches_sequential(batches, embed_fn)
    return _write_index(payload, db_path, ordered, dims, vectors)


def build_index_from_model(
    payload: dict[str, Any],
    db_path: str,
    model_dir: str,
    workers: int | None = None,
) -> dict[str, Any]:
    ordered, batches, dims = _prepare_build(payload)
    worker_count = _resolve_build_workers(len(batches), workers)
    if worker_count > 1:
        vectors = _embed_batches_parallel(model_dir, batches, worker_count)
    else:
        vectors = _embed_batches_sequential(batches, load_embedder(model_dir))
    return _write_index(payload, db_path, ordered, dims, vectors)


EXPECTED_METADATA_FIELDS = (
    "schema_version", "manifest_sha256", "mathlib_rev", "prelude_sha256", "declarations_sha256",
    "embed_model_id", "embed_model_rev", "embed_model_sha256", "dims", "quantization", "row_count", "vectors_sha256",
)


def validate_metadata(metadata: tuple[Any, ...], expected: dict[str, Any]) -> None:
    if not isinstance(expected, dict) or set(expected) != set(EXPECTED_METADATA_FIELDS):
        raise ValueError("closed expected metadata required")
    row = dict(zip(EXPECTED_METADATA_FIELDS, metadata))
    for key in EXPECTED_METADATA_FIELDS:
        if key not in row or row[key] != expected[key]:
            raise ValueError(f"stale or mismatched metadata: {key}")
    if row["schema_version"] != SEMANTIC_SCHEMA:
        raise ValueError("invalid schema version")


def _cosine_int8(query: bytes, query_norm: float, vec: bytes) -> float:
    a_vals, b_vals = _int8_values(query), _int8_values(vec)
    if query_norm == 0.0:
        return 0.0
    norm = math.sqrt(sum(float(v) * float(v) for v in b_vals))
    if norm == 0.0:
        return 0.0
    total = sum(float(a) * float(b) for a, b in zip(a_vals, b_vals))
    score = total / (query_norm * norm)
    return max(-1.0, min(1.0, score))


def _score_rows_chunk(query_vec: bytes, rows: list[tuple[Any, ...]]) -> list[float]:
    try:
        import numpy as np
    except ModuleNotFoundError:
        dims = len(query_vec)
        q_norm = math.sqrt(sum(float(v) * float(v) for v in _int8_values(query_vec)))
        out: list[float] = []
        for row in rows:
            blob = row[4]
            if not isinstance(blob, (bytes, bytearray, memoryview)) or len(blob) != dims:
                raise ValueError("vector dimension mismatch")
            out.append(_cosine_int8(query_vec, q_norm, bytes(blob)))
        return out
    dims = len(query_vec)
    q = np.frombuffer(query_vec, dtype=np.int8).astype(np.float32)
    q_norm = float(np.linalg.norm(q))
    matrix = np.empty((len(rows), dims), dtype=np.int8)
    for i, row in enumerate(rows):
        blob = row[4]
        if not isinstance(blob, (bytes, bytearray, memoryview)) or len(blob) != dims:
            raise ValueError("vector dimension mismatch")
        matrix[i] = np.frombuffer(blob, dtype=np.int8)
    mat32 = matrix.astype(np.float32)
    if q_norm == 0.0:
        scores = np.zeros(len(rows), dtype=np.float64)
    else:
        norms = np.linalg.norm(mat32, axis=1)
        denom = np.maximum(norms * q_norm, 1e-12)
        scores = (mat32 @ q) / denom
    scores = np.clip(scores, -1.0, 1.0)
    return [float(v) for v in scores]


def query_index(query: str, db_path: str, embed_fn: Callable[[list[str]], list[list[float]]],
                expected: dict[str, Any], limit: int) -> list[dict[str, Any]]:
    if not isinstance(query, str) or not query.strip() or len(query.encode("utf-8")) > MAX_QUERY_BYTES:
        raise ValueError("invalid query")
    if not isinstance(limit, int) or isinstance(limit, bool) or limit < 1 or limit > 50:
        raise ValueError("invalid limit")
    best: list[tuple[float, str, str, str, int]] = []
    connection = sqlite3.connect(f"file:{db_path}?mode=ro&immutable=1", uri=True)
    try:
        connection.execute("PRAGMA trusted_schema=OFF")
        metadata = connection.execute("SELECT " + ",".join(EXPECTED_METADATA_FIELDS) + " FROM metadata").fetchall()
        if len(metadata) != 1:
            raise ValueError("invalid metadata inventory")
        validate_metadata(metadata[0], expected)
        row_count = connection.execute("SELECT COUNT(*) FROM entries").fetchone()[0]
        fts_count = connection.execute("SELECT COUNT(*) FROM declarations").fetchone()[0]
        if row_count != expected["row_count"] or fts_count != expected["row_count"]:
            raise ValueError("entry inventory mismatch")
        embedded = embed_fn([QUERY_PREFIX + query])
        if len(embedded) != 1:
            raise ValueError("query embedding count mismatch")
        query_vec = quantize_unit_vector(embedded[0])
        if len(query_vec) != expected["dims"]:
            raise ValueError("query embedding dimension mismatch")
        cursor = connection.execute("SELECT name,module,signature,line,vector FROM entries")
        while True:
            rows = cursor.fetchmany(QUERY_CHUNK_SIZE)
            if not rows:
                break
            scores = _score_rows_chunk(query_vec, rows)
            for row, score in zip(rows, scores):
                name, module, signature, line = row[0], row[1], row[2], row[3]
                best.append((score, name, module, signature, line))
            best.sort(key=lambda x: (-x[0], x[1], x[2], x[4], x[3]))
            if len(best) > limit:
                del best[limit:]
    finally:
        connection.close()
    out = []
    for score, name, module, signature, line in best[:limit]:
        if not math.isfinite(score) or score < -1.0 or score > 2.0:
            raise ValueError("invalid score")
        out.append({"name": name, "module": module, "signature": signature, "line": line, "score": score})
    return out


def _read_stdin_json() -> dict[str, Any]:
    raw = sys.stdin.buffer.read(MAX_INPUT_BYTES + 1)
    if len(raw) > MAX_INPUT_BYTES:
        raise ValueError("oversized input")
    value = json.loads(raw.decode("utf-8"))
    if not isinstance(value, dict):
        raise ValueError("JSON object required")
    return value


def run_cli(argv: list[str]) -> int:
    if len(argv) not in (4, 5) or argv[1] not in ("build", "query"):
        raise ValueError("usage: semantic_mathlib.py build|query <db> <model_dir>")
    mode, db_path, model_dir = argv[1], argv[2], argv[3]
    workers: int | None = None
    if len(argv) == 5:
        if mode != "build":
            raise ValueError("usage: semantic_mathlib.py build|query <db> <model_dir>")
        try:
            workers = int(argv[4])
        except ValueError:
            raise ValueError("invalid worker count") from None
    payload = _read_stdin_json()
    if mode == "build":
        summary = build_index_from_model(payload, db_path, model_dir, workers=workers)
        sys.stdout.buffer.write(canonical_json(summary) + b"\n")
        return 0
    embedder = load_embedder(model_dir)
    hits = query_index(payload["query"], db_path, embedder, payload["expected"], payload["limit"])
    sys.stdout.buffer.write(canonical_json(hits) + b"\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(run_cli(sys.argv))
    except Exception as exc:
        sys.stderr.write(f"semantic_mathlib: {type(exc).__name__}\n")
        sys.exit(2)
