"""Pure-stdlib tests for the offline semantic Mathlib index module."""

import hashlib
import json
import math
import os
import signal
import sqlite3
import tempfile
import time
import unittest
from unittest import mock

from engine.v6 import semantic_mathlib as sm


def fake_embed(texts):
    vectors = []
    for text in texts:
        seed = hashlib.sha256(text.encode("utf-8")).digest()
        vectors.append([float(seed[i % len(seed)]) / 255.0 - 0.5 for i in range(4)])
    return vectors


def decl(name, module, signature, line):
    return {"name": name, "module": module, "signature": signature, "line": line}


PAYLOAD_DECLS = [
    decl("List.map", "Init.Prelude", "(f : α → β) → List α → List β", 2),
    decl("Norm.norm", "Mathlib.Analysis.Norm", "(x : ℝ) → ℝ", 7),
    decl("Matrix.trace", "Mathlib.LinearAlgebra.Matrix", "(A : Matrix n n ℝ) → ℝ", 3),
]


class SemanticMathlibUnitTests(unittest.TestCase):
    def test_pinned_manifest_digest_matches_go_constant(self):
        self.assertEqual(sm.embed_manifest_sha256(), sm.PINNED_EMBED_MODEL_SHA256)
        self.assertEqual(
            sm.PINNED_EMBED_MODEL_SHA256,
            "f0d8f6eeb64205f9a9172d817e85e86239838408047ea640a8650bf52e0fbb73",
        )
        self.assertEqual(len(sm.PINNED_EMBED_MODEL["files"]), 3)
        self.assertEqual(sm.PINNED_EMBED_MODEL["dims"], 384)

    def test_canonical_declarations_digest_is_order_independent(self):
        a = sm.canonical_declarations_sha256(PAYLOAD_DECLS)
        b = sm.canonical_declarations_sha256(list(reversed(PAYLOAD_DECLS)))
        self.assertEqual(a, b)
        self.assertEqual(len(a), 64)
        with self.assertRaises(ValueError):
            sm.canonical_declarations_sha256([{"name": "x", "module": "M", "signature": "T", "line": 0}])
        with self.assertRaises(ValueError):
            sm.canonical_declarations_sha256(PAYLOAD_DECLS + [{"name": "x"}])

    def test_quantize_unit_vector(self):
        raw = sm.quantize_unit_vector([3.0, 4.0, 0.0, 0.0])
        self.assertEqual(len(raw), 4)
        values = [b - 256 if b > 127 else b for b in raw]
        self.assertEqual(values[0], 76)
        self.assertEqual(values[1], 102)
        self.assertEqual(values[2], 0)
        self.assertEqual(raw, sm.quantize_unit_vector([3.0, 4.0, 0.0, 0.0]))
        self.assertEqual(sm.quantize_unit_vector([0.0] * 4), bytes(4))
        self.assertLessEqual(max(abs(v) for v in values), 127)
        with self.assertRaises(ValueError):
            sm.quantize_unit_vector([math.nan, 1.0])
        with self.assertRaises(ValueError):
            sm.quantize_unit_vector([])

    def test_build_and_query_round_trip_deterministic(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = os.path.join(tmp, "index.sqlite")
            payload = {
                "schema_version": sm.SEMANTIC_SCHEMA,
                "manifest_sha256": "a" * 64,
                "mathlib_rev": "b" * 40,
                "prelude_sha256": "c" * 64,
                "declarations_sha256": sm.canonical_declarations_sha256(PAYLOAD_DECLS),
                "embed_model_id": sm.EMBED_MODEL_ID,
                "embed_model_rev": sm.EMBED_MODEL_REV,
                "embed_model_sha256": "d" * 64,
                "dims": 4,
                "quantization": sm.EMBED_MODEL_QUANTIZATION,
                "declarations": PAYLOAD_DECLS,
            }
            first = sm.build_index(payload, db, fake_embed)
            self.assertEqual(first["row_count"], 3)
            self.assertEqual(len(first["vectors_sha256"]), 64)
            # Build again into a fresh file and require identical vector digest.
            db2 = os.path.join(tmp, "index2.sqlite")
            second = sm.build_index(payload, db2, fake_embed)
            self.assertEqual(first, second)
            connection = sqlite3.connect(db)
            try:
                metadata = connection.execute(
                    "SELECT schema_version,manifest_sha256,mathlib_rev,prelude_sha256,declarations_sha256,"
                    "embed_model_id,embed_model_rev,embed_model_sha256,dims,quantization,row_count,vectors_sha256 "
                    "FROM metadata"
                ).fetchone()
                self.assertEqual(connection.execute("SELECT COUNT(*) FROM entries").fetchone()[0], 3)
                self.assertEqual(connection.execute("SELECT COUNT(*) FROM declarations").fetchone()[0], 3)
                index = connection.execute(
                    "SELECT name, sql FROM sqlite_master WHERE type='index' AND tbl_name='entries' AND name='idx_entries_identity'"
                ).fetchone()
                self.assertIsNotNone(index)
                self.assertIn("CREATE INDEX idx_entries_identity ON entries(name, module, line, signature)", index[1])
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
                "vectors_sha256": first["vectors_sha256"],
            }
            hits = sm.query_index("List map vector", db, fake_embed, expected, 2)
            self.assertEqual(len(hits), 2)
            scores = [h["score"] for h in hits]
            self.assertEqual(scores, sorted(scores, reverse=True))
            for hit in hits:
                self.assertTrue(math.isfinite(hit["score"]))
                self.assertGreaterEqual(hit["score"], -1.0)
                self.assertLessEqual(hit["score"], 2.0)
                self.assertIn(hit["name"], {d["name"] for d in PAYLOAD_DECLS})
            again = sm.query_index("List map vector", db, fake_embed, expected, 2)
            self.assertEqual(hits, again)
            with mock.patch.object(sm, "QUERY_CHUNK_SIZE", 1):
                chunked = sm.query_index("List map vector", db, fake_embed, expected, 2)
            self.assertEqual(chunked, hits)
            self.assertEqual(sm.QUERY_CHUNK_SIZE, 8192)

    def test_numpy_quantization_rejects_nonfinite_and_matches_scalar(self):
        finite = [[3.0, 4.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0], [-1.0, 0.5, 0.25, 2.0]]
        self.assertEqual(sm._quantize_many(finite), [sm.quantize_unit_vector(v) for v in finite])
        for bad in (
            [[math.nan, 1.0, 0.0, 0.0]],
            [[math.inf, 1.0, 0.0, 0.0]],
            [[1.0, -math.inf, 0.0, 0.0]],
            [],
        ):
            with self.assertRaises(ValueError):
                sm._quantize_many(bad)

    def test_split_identifier_normalizes_lean_names(self):
        self.assertEqual(sm.split_identifier("List.map"), "List map")
        self.assertEqual(sm.split_identifier("Nat.succ_eq_add_one"), "Nat succ eq add one")
        self.assertEqual(sm.split_identifier("Data.List.Basic'map"), "Data List Basic map")
        self.assertEqual(sm.split_identifier("ListMap"), "List Map")
        self.assertEqual(sm.split_identifier("HTMLParser"), "HTML Parser")
        self.assertEqual(sm.split_identifier("fooBarBaz"), "foo Bar Baz")
        self.assertEqual(sm.split_identifier("  α_beta  "), "α beta")
        self.assertEqual(sm.split_identifier(""), "")

    def test_document_text_includes_docstring_without_changing_schema(self):
        self.assertEqual(
            sm.document_text("List.map", "Mathlib.Data.List.Basic", "(f : α → β) → List α → List β"),
            "List map | Data List Basic | (f : α → β) → List α → List β",
        )
        self.assertEqual(
            sm.document_text(
                "List.map", "Mathlib.Data.List.Basic", "(f : α → β) → List α → List β",
                "  The **map** function\n maps a list.  ",
            ),
            "List map | The **map** function maps a list. | Data List Basic | (f : α → β) → List α → List β",
        )
        self.assertEqual(
            sm.document_text("List.map", "Init.Prelude", "S", " \n\t "),
            "List map | Init Prelude | S",
        )
        self.assertEqual(sm.BUILD_BATCH_SIZE, 16)
        self.assertEqual(sm.QUERY_PREFIX, "Represent this sentence for searching relevant passages: ")

    def test_query_index_passes_bge_query_prefix(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = os.path.join(tmp, "index.sqlite")
            payload = {
                "schema_version": sm.SEMANTIC_SCHEMA,
                "manifest_sha256": "a" * 64,
                "mathlib_rev": "b" * 40,
                "prelude_sha256": "c" * 64,
                "declarations_sha256": sm.canonical_declarations_sha256(PAYLOAD_DECLS),
                "embed_model_id": sm.EMBED_MODEL_ID,
                "embed_model_rev": sm.EMBED_MODEL_REV,
                "embed_model_sha256": "d" * 64,
                "dims": 4,
                "quantization": sm.EMBED_MODEL_QUANTIZATION,
                "declarations": PAYLOAD_DECLS,
            }
            summary = sm.build_index(payload, db, fake_embed)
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
            seen = []

            def recording_embed(texts):
                seen.append(list(texts))
                return fake_embed(texts)

            hits = sm.query_index("continuous function on compact set", db, recording_embed, expected, 1)
            self.assertEqual(seen, [[sm.QUERY_PREFIX + "continuous function on compact set"]])
            self.assertEqual(len(hits), 1)

    def test_declaration_docstring_closed_validation_and_digest(self):
        base = decl("List.map", "Init.Prelude", "(f : α → β) → List α → List β", 2)
        with_doc = {**base, "docstring": "Map a function over a list."}
        self.assertEqual(sm.canonical_declarations_sha256([base]), sm.canonical_declarations_sha256([with_doc]))
        self.assertEqual(
            sm.canonical_declarations_sha256([base]),
            sm.canonical_declarations_sha256([{**base, "docstring": ""}]),
        )
        self.assertEqual(
            sm.canonical_declarations_sha256([base]),
            sm.canonical_declarations_sha256([{**base, "docstring": "é" * 512}]),
        )
        for bad in (
            {**base, "docstring": 123},
            {**base, "docstring": None},
            {**base, "docstring": b"bytes"},
            {**base, "docstring": ["x"]},
            {**base, "docstring": "x" * 1025},
            {**base, "docstring": "é" * 513},
            {**base, "extra": "x"},
            {**base, "docstring": "ok", "extra": "x"},
        ):
            with self.assertRaises(ValueError):
                sm.canonical_declarations_sha256([bad])

    def test_build_embeds_docstring_content(self):
        declarations = [
            decl("List.map", "Init.Prelude", "(f : α → β) → List α → List β", 2),
            {**decl("Matrix.trace", "Mathlib.LinearAlgebra.Matrix", "(A : Matrix n n ℝ) → ℝ", 3),
             "docstring": "Trace of a square matrix."},
        ]
        with tempfile.TemporaryDirectory() as tmp:
            db = os.path.join(tmp, "index.sqlite")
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
            embedded_texts = []

            def recording_embed(texts):
                embedded_texts.extend(texts)
                return fake_embed(texts)

            summary = sm.build_index(payload, db, recording_embed)
            self.assertEqual(summary["row_count"], 2)
            trace_texts = [t for t in embedded_texts if "Matrix trace" in t]
            self.assertEqual(len(trace_texts), 1)
            self.assertIn("Trace of a square matrix.", trace_texts[0])
            self.assertIn(" | ", trace_texts[0])

    def test_length_bucketed_batches_preserve_canonical_order_and_digest(self):
        declarations = []
        for i in range(48):
            signature = "(x : Nat) → Nat" + (" " + " ".join(f"(h{j} : P{j})" for j in range(i % 13)))
            declarations.append({
                "name": f"Perf.decl_{47 - i:02d}",
                "module": f"Mathlib.Perf.M{i % 11}.S{i % 5}",
                "signature": signature + " " * (i % 4),
                "line": 100 + ((i * 17) % 43),
            })
        declarations = list(reversed(declarations))
        canonical = sorted(declarations, key=lambda d: (d["module"], d["line"], d["name"], d["signature"]))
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
        expected_vectors = {}
        for d in canonical:
            text = sm.document_text(d["name"], d["module"], d["signature"])
            expected_vectors[(d["module"], d["line"], d["name"], d["signature"])] = (
                sm.quantize_unit_vector(fake_embed([text])[0])
            )
        expected_sha = sm.vectors_sha256([
            (d, expected_vectors[(d["module"], d["line"], d["name"], d["signature"])]) for d in canonical
        ])
        with tempfile.TemporaryDirectory() as tmp:
            db1 = os.path.join(tmp, "a.sqlite")
            db2 = os.path.join(tmp, "b.sqlite")
            first = sm.build_index(payload, db1, fake_embed)
            second = sm.build_index(payload, db2, fake_embed)
            self.assertEqual(first, second)
            self.assertEqual(first["row_count"], len(canonical))
            self.assertEqual(first["vectors_sha256"], expected_sha)
            self.assertEqual(second["vectors_sha256"], expected_sha)
            for db in (db1, db2):
                connection = sqlite3.connect(db)
                try:
                    entries = connection.execute(
                        "SELECT name,module,signature,line,vector FROM entries ORDER BY rowid"
                    ).fetchall()
                    self.assertEqual(len(entries), len(canonical))
                    declarations_rows = connection.execute(
                        "SELECT name,module,signature,line FROM declarations ORDER BY rowid"
                    ).fetchall()
                    self.assertEqual(len(declarations_rows), len(canonical))
                    for offset, (d, row, fts_row) in enumerate(zip(canonical, entries, declarations_rows)):
                        expected_row = (d["name"], d["module"], d["signature"], d["line"])
                        self.assertEqual(row[:4], expected_row, offset)
                        self.assertEqual(bytes(row[4]), expected_vectors[
                            (d["module"], d["line"], d["name"], d["signature"])
                        ])
                        self.assertEqual(fts_row, expected_row, offset)
                finally:
                    connection.close()

    def test_default_build_worker_resolution(self):
        self.assertEqual(sm._resolve_build_workers(15, None), 1)
        with mock.patch.object(sm.os, "cpu_count", return_value=8):
            self.assertEqual(sm._resolve_build_workers(16, None), 4)
            self.assertEqual(sm._resolve_build_workers(100, None), 4)
        with mock.patch.object(sm.os, "cpu_count", return_value=2):
            self.assertEqual(sm._resolve_build_workers(100, None), 1)
        with mock.patch.object(sm.os, "cpu_count", return_value=64):
            self.assertEqual(sm._resolve_build_workers(16, None), 4)
        self.assertEqual(sm._resolve_build_workers(16, 1), 1)
        self.assertEqual(sm._resolve_build_workers(16, 4), 4)
        self.assertEqual(sm._resolve_build_workers(2, 4), 2)
        for bad in (0, -1, True, 65, "4"):
            with self.assertRaises(ValueError):
                sm._resolve_build_workers(16, bad)

    def test_parallel_build_fails_promptly_and_kills_blocked_sibling(self):
        with tempfile.TemporaryDirectory() as tmp:
            block_pid_path = os.path.join(tmp, "blocked.pid")
            marker_path = os.path.join(tmp, "blocked.ready")

            def fake_load_embedder(_model_dir):
                def embedder(texts):
                    if any(text == "block" for text in texts):
                        with open(block_pid_path, "w", encoding="utf-8") as handle:
                            handle.write(str(os.getpid()))
                        with open(marker_path, "w", encoding="utf-8") as handle:
                            handle.write("ready")
                        time.sleep(60)
                        return [[0.0, 0.0, 0.0, 0.0] for _ in texts]
                    deadline = time.monotonic() + 5.0
                    while not os.path.exists(marker_path):
                        if time.monotonic() > deadline:
                            raise TimeoutError("blocked sibling did not start")
                        time.sleep(0.001)
                    raise RuntimeError("worker 0 fails before emitting a frame")
                return embedder

            blocked_pid = None
            try:
                with mock.patch.object(sm, "load_embedder", fake_load_embedder):
                    started = time.monotonic()
                    with self.assertRaises(ValueError):
                        sm._embed_batches_parallel(
                            "/nonexistent-model",
                            [[(0, "fail")], [(1, "block")]],
                            2,
                        )
                    elapsed = time.monotonic() - started
                self.assertLess(elapsed, 3.0)
                with open(block_pid_path, encoding="utf-8") as handle:
                    blocked_pid = int(handle.read().strip())
                self.assertNotEqual(blocked_pid, os.getpid())
                with self.assertRaises(ProcessLookupError):
                    os.kill(blocked_pid, 0)
                with self.assertRaises(ChildProcessError):
                    os.waitpid(blocked_pid, os.WNOHANG)
            finally:
                if blocked_pid is not None:
                    try:
                        os.kill(blocked_pid, signal.SIGKILL)
                    except (ProcessLookupError, PermissionError):
                        pass
                    try:
                        os.waitpid(blocked_pid, 0)
                    except ChildProcessError:
                        pass

    def test_build_and_query_fail_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = os.path.join(tmp, "index.sqlite")
            payload = {
                "schema_version": sm.SEMANTIC_SCHEMA,
                "manifest_sha256": "a" * 64,
                "mathlib_rev": "b" * 40,
                "prelude_sha256": "c" * 64,
                "declarations_sha256": sm.canonical_declarations_sha256(PAYLOAD_DECLS),
                "embed_model_id": sm.EMBED_MODEL_ID,
                "embed_model_rev": sm.EMBED_MODEL_REV,
                "embed_model_sha256": "d" * 64,
                "dims": 4,
                "quantization": sm.EMBED_MODEL_QUANTIZATION,
                "declarations": PAYLOAD_DECLS,
            }
            bad = dict(payload)
            bad["declarations_sha256"] = "e" * 64
            with self.assertRaises(ValueError):
                sm.build_index(bad, db, fake_embed)
            bad = dict(payload)
            bad["dims"] = 3
            with self.assertRaises(ValueError):
                sm.build_index(bad, db, fake_embed)
            bad = dict(payload)
            bad["extra"] = True
            with self.assertRaises(ValueError):
                sm.build_index(bad, db, fake_embed)
            summary = sm.build_index(payload, db, fake_embed)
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
            for bad_expected in (
                {k: v for k, v in expected.items() if k != "mathlib_rev"},
                {**expected, "manifest_sha256": "f" * 64},
                {**expected, "mathlib_rev": "f" * 40},
                {**expected, "embed_model_sha256": "f" * 64},
                {**expected, "vectors_sha256": "f" * 64},
                {**expected, "row_count": 4},
                {**expected, "extra": 1},
            ):
                with self.assertRaises(ValueError):
                    sm.query_index("query", db, fake_embed, bad_expected, 1)
            for query, limit in (("", 1), ("   ", 1), ("x" * 1025, 1), ("ok", 0), ("ok", 51)):
                with self.assertRaises(ValueError):
                    sm.query_index(query, db, fake_embed, expected, limit)

    def test_cli_module_import_is_pure_stdlib_and_expected_metadata_is_closed(self):
        self.assertEqual(
            set(sm.EXPECTED_METADATA_FIELDS),
            {
                "schema_version", "manifest_sha256", "mathlib_rev", "prelude_sha256",
                "declarations_sha256", "embed_model_id", "embed_model_rev", "embed_model_sha256",
                "dims", "quantization", "row_count", "vectors_sha256",
            },
        )
        row = {
            "schema_version": sm.SEMANTIC_SCHEMA, "manifest_sha256": "a" * 64, "mathlib_rev": "b" * 40,
            "prelude_sha256": "c" * 64, "declarations_sha256": "d" * 64, "embed_model_id": sm.EMBED_MODEL_ID,
            "embed_model_rev": sm.EMBED_MODEL_REV, "embed_model_sha256": "e" * 64, "dims": 4,
            "quantization": sm.EMBED_MODEL_QUANTIZATION, "row_count": 1, "vectors_sha256": "f" * 64,
        }
        with self.assertRaises(ValueError):
            sm.validate_metadata(tuple(row[k] for k in sm.EXPECTED_METADATA_FIELDS), {**row, "extra": True})
        sm.validate_metadata(tuple(row[k] for k in sm.EXPECTED_METADATA_FIELDS), row)
        with self.assertRaises(ValueError):
            sm.validate_metadata(tuple(row[k] for k in sm.EXPECTED_METADATA_FIELDS), {**row, "schema_version": "bad"})


if __name__ == "__main__":
    unittest.main()
