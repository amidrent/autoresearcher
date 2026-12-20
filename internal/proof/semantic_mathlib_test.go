package proof

import (
	"context"
	"database/sql"
	"encoding/base64"
	"io"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
)

func writeSemanticTrust(t *testing.T, trust string) *testkeys.Keys {
	t.Helper()
	must(t, os.Chmod(trust, 0700))
	k := testkeys.New(t)
	for _, name := range []string{"owner", "sweep"} {
		writeTest(t, filepath.Join(trust, "keys", name+".ed25519"), []byte(base64.StdEncoding.EncodeToString(k.Priv[name])+"\n"))
	}
	raw, err := novelty.Canonical(k.P)
	must(t, err)
	writeTest(t, filepath.Join(trust, "clearance-policy.json"), raw)
	return k
}

func testEmbedSpec(t *testing.T) embedModelSpec {
	t.Helper()
	files := []struct{ name, body string }{
		{"config.json", "config"},
		{"model_int8.onnx", "onnx"},
		{"tokenizer.json", "tokenizer"},
	}
	spec := embedModelSpec{
		ID: embeddedModelID, Revision: embeddedModelRevision, Quantization: embeddedModelQuantization,
		Dims: 4, URLs: map[string]string{},
	}
	for _, file := range files {
		spec.Files = append(spec.Files, embedModelFile{Name: file.name, SHA256: digest([]byte(file.body)), Size: int64(len(file.body))})
		spec.URLs[file.name] = "https://example.invalid/" + file.name
	}
	spec.SHA256 = spec.manifestSHA256()
	return spec
}

type semanticFixture struct {
	trust, lean      string
	keys             *testkeys.Keys
	spec             embedModelSpec
	pin              mathlibPin
	decls            PinnedDeclarations
	receipt          SemanticIndexReceipt
	envelope         SemanticIndexEnvelope
	hits             []LoogleHit
	semPath, lexPath string
	receiptPath      string
	modelDir         string
}

func buildSemanticFixture(t *testing.T) *semanticFixture {
	t.Helper()
	trust, lean, _ := indexFixture(t)
	keys := writeSemanticTrust(t, trust)
	spec := testEmbedSpec(t)
	t.Setenv("AR_SEMANTIC_FIXTURE", "1")
	decls, err := ReadPinnedDeclarations(t.Context(), lean)
	must(t, err)
	pin := mathlibPin{decls.ManifestSHA256, decls.MathlibRev}
	index := filepath.Join(trust, indexDir)
	must(t, os.MkdirAll(index, 0700))
	models := filepath.Join(index, "models")
	must(t, os.MkdirAll(models, 0700))
	modelDir := filepath.Join(models, spec.SHA256)
	must(t, os.MkdirAll(modelDir, 0700))
	bodyFor := map[string]string{"config.json": "config", "model_int8.onnx": "onnx", "tokenizer.json": "tokenizer"}
	for _, file := range spec.Files {
		writeTest(t, filepath.Join(modelDir, file.Name), []byte(bodyFor[file.Name]))
	}
	f := &semanticFixture{
		trust: trust, lean: lean, keys: keys, spec: spec, pin: pin, decls: decls,
		hits: decls.Hits, modelDir: modelDir,
	}
	f.lexPath = filepath.Join(index, pin.hash+semanticSQLiteSuffix)
	lf, err := os.OpenFile(f.lexPath, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0600)
	must(t, err)
	_, err = populateIndexFromHits(t.Context(), lf, pin, decls.Hits)
	must(t, err)
	must(t, lf.Sync())
	must(t, lf.Close())
	f.semPath = filepath.Join(index, pin.hash+"-"+spec.SHA256+semanticSQLiteSuffix)
	sf, err := os.OpenFile(f.semPath, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0600)
	must(t, err)
	db, err := openSQLite(sf, false)
	must(t, err)
	vecSHA := digest([]byte("fixture-vectors"))
	_, err = db.Exec(`PRAGMA journal_mode=OFF;
		CREATE TABLE metadata(schema_version TEXT NOT NULL,manifest_sha256 TEXT NOT NULL,mathlib_rev TEXT NOT NULL,
		prelude_sha256 TEXT NOT NULL,declarations_sha256 TEXT NOT NULL,embed_model_id TEXT NOT NULL,
		embed_model_rev TEXT NOT NULL,embed_model_sha256 TEXT NOT NULL,dims INTEGER NOT NULL,
		quantization TEXT NOT NULL,row_count INTEGER NOT NULL,vectors_sha256 TEXT NOT NULL);
		CREATE TABLE entries(rowid INTEGER PRIMARY KEY,name TEXT NOT NULL,module TEXT NOT NULL,
		signature TEXT NOT NULL,line INTEGER NOT NULL,vector BLOB NOT NULL);
		CREATE VIRTUAL TABLE declarations USING fts5(name,module,signature,line UNINDEXED,marker);`)
	must(t, err)
	_, err = db.Exec(`INSERT INTO metadata VALUES(?,?,?,?,?,?,?,?,?,?,?,?)`,
		SemanticIndexDBSchema, pin.hash, pin.rev, decls.PreludeSHA256, decls.DeclarationsSHA256,
		spec.ID, spec.Revision, spec.SHA256, spec.Dims, spec.Quantization, len(decls.Hits), vecSHA)
	must(t, err)
	for i, hit := range decls.Hits {
		vec := []byte{byte(i + 1), byte(i + 2), byte(i + 3), byte(i + 4)}
		_, err = db.Exec(`INSERT INTO entries(name,module,signature,line,vector) VALUES(?,?,?,?,?)`,
			hit.Name, hit.Module, hit.Signature, hit.Line, vec)
		must(t, err)
		_, err = db.Exec(`INSERT INTO declarations VALUES(?,?,?,?,'alltypes')`,
			hit.Name, hit.Module, hit.Signature, hit.Line)
		must(t, err)
	}
	must(t, db.Close())
	must(t, sf.Close())
	sqliteRaw := readTest(t, f.semPath)
	lexRaw := readTest(t, f.lexPath)
	f.receipt = SemanticIndexReceipt{
		ManifestSHA256: pin.hash, MathlibRev: pin.rev, PreludeSHA256: decls.PreludeSHA256,
		DeclarationsSHA256: decls.DeclarationsSHA256, EmbedModelID: spec.ID, EmbedModelRev: spec.Revision,
		EmbedModelSHA256: spec.SHA256, Dims: spec.Dims, Quantization: spec.Quantization,
		RowCount: len(decls.Hits), VectorsSHA256: vecSHA, SQLiteSHA256: digest(sqliteRaw),
		LoogleSQLiteSHA256: digest(lexRaw),
	}
	must(t, f.receipt.Validate())
	f.envelope = SemanticIndexEnvelope{SchemaVersion: SemanticIndexEnvelopeSchema, Receipt: f.receipt, Signature: []byte{}}
	f.envelope.Signature, err = novelty.SignV3(trust, keys.P, novelty.V4SemanticIndex, f.envelope)
	must(t, err)
	rawEnv, err := novelty.Canonical(f.envelope)
	must(t, err)
	f.receiptPath = filepath.Join(index, pin.hash+"-"+spec.SHA256+semanticReceiptSuffix)
	writeTest(t, f.receiptPath, rawEnv)
	return f
}

func writeFixtureReceipt(t *testing.T, f *semanticFixture, receipt SemanticIndexReceipt) {
	t.Helper()
	must(t, receipt.Validate())
	env := SemanticIndexEnvelope{SchemaVersion: SemanticIndexEnvelopeSchema, Receipt: receipt, Signature: []byte{}}
	sig, err := novelty.SignV3(f.trust, f.keys.P, novelty.V4SemanticIndex, env)
	must(t, err)
	env.Signature = sig
	raw, err := novelty.Canonical(env)
	must(t, err)
	writeTest(t, f.receiptPath, raw)
}

func withSemanticStub(t *testing.T, fn func(context.Context, semanticQueryDeps) ([]semanticCandidate, error)) {
	t.Helper()
	old := semanticQueryFunc
	semanticQueryFunc = fn
	t.Cleanup(func() { semanticQueryFunc = old })
}

func stubCandidates(f *semanticFixture) func(context.Context, semanticQueryDeps) ([]semanticCandidate, error) {
	return func(_ context.Context, deps semanticQueryDeps) ([]semanticCandidate, error) {
		out := make([]semanticCandidate, 0, deps.Limit)
		for i, hit := range f.hits {
			if i >= deps.Limit {
				break
			}
			out = append(out, semanticCandidate{Name: hit.Name, Module: hit.Module, Signature: hit.Signature, Line: hit.Line, Score: 0.9 - float64(i)*0.1})
		}
		return out, nil
	}
}

func mutateFixtureDB(t *testing.T, path string, fn func(*sql.DB)) {
	t.Helper()
	f, err := os.OpenFile(path, os.O_RDWR, 0)
	must(t, err)
	db, err := openSQLite(f, false)
	must(t, err)
	_, err = db.Exec(`PRAGMA journal_mode=OFF`)
	must(t, err)
	fn(db)
	must(t, db.Close())
	must(t, f.Close())
}

func TestPinnedEmbedManifestLockstep(t *testing.T) {
	if pinnedEmbeddedModel.manifestSHA256() != PinnedEmbedModelSHA256 {
		t.Fatalf("pinned manifest digest mismatch: %s", pinnedEmbeddedModel.manifestSHA256())
	}
	manifest := pinnedEmbeddedModel.manifest()
	if manifest.Dims != 384 || manifest.ID != "Xenova/bge-small-en-v1.5" || manifest.Revision != "ea104dacec62c0de699686887e3f920caeb4f3e3" ||
		manifest.Quantization != "int8_symmetric_unit_norm" || len(manifest.Files) != 3 {
		t.Fatal("pinned model manifest changed")
	}
}

func TestReadPinnedDeclarationsGitAuthentication(t *testing.T) {
	trust, lean, manifest := indexFixture(t)
	_ = trust
	decls, err := ReadPinnedDeclarations(t.Context(), lean)
	must(t, err)
	if len(decls.Hits) != 5 || decls.ManifestSHA256 != digest(manifest) || !gitRevision.MatchString(decls.MathlibRev) ||
		!hash64Pattern.MatchString(decls.PreludeSHA256) || !hash64Pattern.MatchString(decls.DeclarationsSHA256) {
		t.Fatalf("unexpected authenticated declarations: %+v", decls)
	}
	again, err := ReadPinnedDeclarations(t.Context(), lean)
	must(t, err)
	if again.DeclarationsSHA256 != decls.DeclarationsSHA256 || again.PreludeSHA256 != decls.PreludeSHA256 {
		t.Fatal("declarations digest is not deterministic")
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := ReadPinnedDeclarations(ctx, lean); !errorsIsCancelled(err) {
		t.Fatalf("canceled read: %v", err)
	}
}

func errorsIsCancelled(err error) bool {
	return err == context.Canceled
}

func TestReadPinnedDeclarationsRejectsWorkingTreeTamper(t *testing.T) {
	t.Run("modified_file", func(t *testing.T) {
		_, lean, _ := indexFixture(t)
		pkg := filepath.Join(lean, ".lake/packages/mathlib")
		path := filepath.Join(pkg, "Mathlib/Data/Example.lean")
		writeTest(t, path, append(readTest(t, path), []byte("\n-- dirty\n")...))
		if _, err := ReadPinnedDeclarations(t.Context(), lean); err == nil || !strings.Contains(err.Error(), "dirty") {
			t.Fatalf("working tree modification accepted: %v", err)
		}
	})
	t.Run("untracked_file", func(t *testing.T) {
		_, lean, _ := indexFixture(t)
		pkg := filepath.Join(lean, ".lake/packages/mathlib")
		writeTest(t, filepath.Join(pkg, "Mathlib/Untracked.lean"), []byte("def leaked : Nat := 0\n"))
		if _, err := ReadPinnedDeclarations(t.Context(), lean); err == nil || !strings.Contains(err.Error(), "dirty") {
			t.Fatalf("untracked Mathlib file accepted: %v", err)
		}
	})
	t.Run("manifest_revision_mismatch", func(t *testing.T) {
		_, lean, _ := indexFixture(t)
		pkg := filepath.Join(lean, ".lake/packages/mathlib")
		writeTest(t, filepath.Join(pkg, ".git/HEAD"), []byte(strings.Repeat("e", 40)+"\n"))
		if _, err := ReadPinnedDeclarations(t.Context(), lean); err == nil {
			t.Fatal("revision mismatch accepted")
		}
	})
}

func TestBuildRejectsDirtyMathlibBeforeEmbedding(t *testing.T) {
	f := buildSemanticFixture(t)
	pkg := filepath.Join(f.lean, ".lake/packages/mathlib")
	path := filepath.Join(pkg, "Mathlib/Data/Example.lean")
	writeTest(t, path, append(readTest(t, path), []byte("\n-- changed\n")...))
	if _, err := buildSemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, f.spec); err == nil || !strings.Contains(err.Error(), "dirty") {
		t.Fatalf("semantic build accepted dirty Mathlib working tree: %v", err)
	}
}

func TestSemanticQueryVerificationAndHybrid(t *testing.T) {
	f := buildSemanticFixture(t)
	calls := 0
	withSemanticStub(t, func(ctx context.Context, deps semanticQueryDeps) ([]semanticCandidate, error) {
		calls++
		return stubCandidates(f)(ctx, deps)
	})
	hits, err := querySemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, mapPattern, 10, true, f.spec)
	must(t, err)
	if len(hits) == 0 {
		t.Fatal("hybrid query returned no hits")
	}
	found := false
	for _, hit := range hits {
		must(t, validateSemanticHits([]SemanticHit{hit}))
		if hit.Name == "List.map" && hit.Module == "Init.Prelude" {
			found = true
			if len(hit.Sources) != 2 || hit.Sources[0] != "semantic" || hit.Sources[1] != "loogle" || hit.Score <= 0 {
				t.Fatalf("hybrid RRF merge wrong: %+v", hit)
			}
		}
	}
	if !found {
		t.Fatalf("List.map missing from hybrid results: %+v", hits)
	}
	if calls != 1 {
		t.Fatalf("semantic query calls = %d", calls)
	}
	warm, err := querySemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, mapPattern, 10, true, f.spec)
	must(t, err)
	if len(warm) != len(hits) || warm[0].Score != hits[0].Score || calls != 2 {
		t.Fatal("warm query differs")
	}
	dense, err := querySemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, "continuous function on compact set", 3, false, f.spec)
	must(t, err)
	if len(dense) != 3 || len(dense[0].Sources) != 1 || dense[0].Sources[0] != "semantic" {
		t.Fatalf("dense query wrong: %+v", dense)
	}
	natural, err := querySemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, "continuous function on compact set", 3, true, f.spec)
	must(t, err)
	if len(natural) != 3 || len(natural[0].Sources) != 1 || natural[0].Sources[0] != "semantic" {
		t.Fatalf("authenticated dense fallback wrong: %+v", natural)
	}
	for _, bad := range []struct {
		q     string
		limit int
	}{
		{"", 10}, {"   ", 10}, {strings.Repeat("a", 1025), 10}, {"query", 0}, {"query", 51},
	} {
		if _, err := querySemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, bad.q, bad.limit, true, f.spec); err == nil {
			t.Fatalf("invalid query accepted: %+v", bad)
		}
	}
}

func TestSemanticTamperRejections(t *testing.T) {
	query := func(t *testing.T, f *semanticFixture, hybrid bool) ([]SemanticHit, error) {
		t.Helper()
		return querySemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, mapPattern, 10, hybrid, f.spec)
	}
	t.Run("coordinated_sqlite_and_vectors_metadata", func(t *testing.T) {
		f := buildSemanticFixture(t)
		mutateFixtureDB(t, f.semPath, func(db *sql.DB) {
			_, err := db.Exec(`UPDATE entries SET vector=? WHERE rowid=(SELECT MIN(rowid) FROM entries)`, []byte{9, 9, 9, 9})
			must(t, err)
			_, err = db.Exec(`UPDATE metadata SET vectors_sha256=?`, digest([]byte("forged")))
			must(t, err)
		})
		called := false
		withSemanticStub(t, func(ctx context.Context, deps semanticQueryDeps) ([]semanticCandidate, error) {
			called = true
			return nil, nil
		})
		if _, err := query(t, f, true); err == nil || called {
			t.Fatalf("coordinated sqlite tamper accepted or queried: %v", err)
		}
		env := f.envelope
		env.Receipt.VectorsSHA256 = digest([]byte("forged"))
		env.Receipt.SQLiteSHA256 = digest(readTest(t, f.semPath))
		raw, err := novelty.Canonical(env)
		must(t, err)
		writeTest(t, f.receiptPath, raw)
		if _, err := query(t, f, true); err == nil || called {
			t.Fatalf("unsigned receipt substitution accepted: %v", err)
		}
	})
	t.Run("receipt_signature_and_schema", func(t *testing.T) {
		f := buildSemanticFixture(t)
		raw := readTest(t, f.receiptPath)
		writeTest(t, f.receiptPath, append(raw, []byte("\n")...))
		if _, err := query(t, f, true); err == nil {
			t.Fatal("noncanonical receipt accepted")
		}
		f = buildSemanticFixture(t)
		env := f.envelope
		env.Receipt.VectorsSHA256 = digest([]byte("other"))
		raw, err := novelty.Canonical(env)
		must(t, err)
		writeTest(t, f.receiptPath, raw)
		if _, err := query(t, f, true); err == nil {
			t.Fatal("mutated signed receipt accepted")
		}
	})
	t.Run("lexical_fabricated_row", func(t *testing.T) {
		f := buildSemanticFixture(t)
		mutateFixtureDB(t, f.lexPath, func(db *sql.DB) {
			_, err := db.Exec(`DELETE FROM declarations WHERE name='List.map'`)
			must(t, err)
			_, err = db.Exec(`INSERT INTO declarations VALUES('Fake.member','Fake','(x : Nat) → Nat',1,'alltypes')`)
			must(t, err)
		})
		withSemanticStub(t, stubCandidates(f))
		if _, err := query(t, f, true); err == nil {
			t.Fatal("metadata-preserving fabricated lexical row accepted")
		}
	})
	t.Run("lexical_deleted_final_match_zero_hits", func(t *testing.T) {
		f := buildSemanticFixture(t)
		mutateFixtureDB(t, f.lexPath, func(db *sql.DB) {
			_, err := db.Exec(`DELETE FROM declarations WHERE name='List.map'`)
			must(t, err)
		})
		withSemanticStub(t, stubCandidates(f))
		if _, err := query(t, f, true); err == nil {
			t.Fatal("metadata-preserving lexical deletion accepted as zero-hit fallback")
		}
	})
	t.Run("lexical_cross_check_rejects_unlisted_signature", func(t *testing.T) {
		f := buildSemanticFixture(t)
		// Replace both lexical hash and receipt SQLite? Instead keep lexical bytes
		// signed but alter semantic entry signature to differ -> lexical hash is
		// valid, yet the returned lexical row is not authenticated by entries.
		mutateFixtureDB(t, f.semPath, func(db *sql.DB) {
			_, err := db.Exec(`UPDATE entries SET signature='(f : Nat → Nat) → Nat' WHERE name='List.map'`)
			must(t, err)
		})
		rec := f.receipt
		rec.SQLiteSHA256 = digest(readTest(t, f.semPath))
		writeFixtureReceipt(t, f, rec)
		withSemanticStub(t, func(context.Context, semanticQueryDeps) ([]semanticCandidate, error) {
			return []semanticCandidate{}, nil
		})
		if _, err := query(t, f, true); err == nil {
			t.Fatal("lexical hit missing from signed entries accepted")
		}
	})
	t.Run("cold_warm_cache_tamper", func(t *testing.T) {
		f := buildSemanticFixture(t)
		withSemanticStub(t, stubCandidates(f))
		if _, err := query(t, f, true); err != nil {
			t.Fatal("cold query failed", err)
		}
		if _, err := query(t, f, true); err != nil {
			t.Fatal("warm query failed", err)
		}
		mutateFixtureDB(t, f.semPath, func(db *sql.DB) {
			_, err := db.Exec(`UPDATE entries SET vector=? WHERE rowid=(SELECT MIN(rowid) FROM entries)`, []byte{7, 7, 7, 7})
			must(t, err)
		})
		if _, err := query(t, f, true); err == nil {
			t.Fatal("warm-cache tamper accepted")
		}
	})
	t.Run("stale_manifest", func(t *testing.T) {
		f := buildSemanticFixture(t)
		writeTest(t, filepath.Join(f.lean, "lake-manifest.json"),
			[]byte(`{"packages":[{"name":"mathlib","rev":"`+strings.Repeat("f", 40)+`"}]}`))
		if _, err := query(t, f, true); err == nil {
			t.Fatal("stale manifest accepted")
		}
	})
	t.Run("stale_mathlib_rev", func(t *testing.T) {
		f := buildSemanticFixture(t)
		rec := f.receipt
		rec.MathlibRev = strings.Repeat("f", 40)
		writeFixtureReceipt(t, f, rec)
		withSemanticStub(t, stubCandidates(f))
		if _, err := query(t, f, true); err == nil {
			t.Fatal("stale mathlib revision accepted")
		}
	})
	t.Run("stale_embed_model_sha", func(t *testing.T) {
		f := buildSemanticFixture(t)
		rec := f.receipt
		rec.EmbedModelSHA256 = strings.Repeat("a", 64)
		writeFixtureReceipt(t, f, rec)
		withSemanticStub(t, stubCandidates(f))
		if _, err := query(t, f, true); err == nil {
			t.Fatal("stale embedding model digest accepted")
		}
	})
	t.Run("tampered_model_file", func(t *testing.T) {
		f := buildSemanticFixture(t)
		path := filepath.Join(f.modelDir, "model_int8.onnx")
		must(t, os.Chmod(path, 0600))
		writeTest(t, path, []byte("evil"))
		withSemanticStub(t, stubCandidates(f))
		if _, err := query(t, f, true); err == nil {
			t.Fatal("tampered model file accepted")
		}
	})
	t.Run("unsafe_files_and_modes", func(t *testing.T) {
		f := buildSemanticFixture(t)
		must(t, os.Chmod(f.semPath, 0644))
		if _, err := query(t, f, false); err == nil {
			t.Fatal("mode 0644 sqlite accepted")
		}
		f = buildSemanticFixture(t)
		must(t, os.Chmod(filepath.Join(f.modelDir, "tokenizer.json"), 0644))
		if _, err := query(t, f, false); err == nil {
			t.Fatal("mode 0644 model accepted")
		}
		f = buildSemanticFixture(t)
		must(t, os.Link(f.semPath, filepath.Join(f.trust, "hard.sqlite")))
		if _, err := query(t, f, false); err == nil {
			t.Fatal("hardlinked sqlite accepted")
		}
		f = buildSemanticFixture(t)
		must(t, os.Rename(f.semPath, f.semPath+".orig"))
		must(t, os.Symlink(f.semPath+".orig", f.semPath))
		if _, err := query(t, f, false); err == nil {
			t.Fatal("symlink sqlite accepted")
		}
		f = buildSemanticFixture(t)
		must(t, os.Link(filepath.Join(f.modelDir, "config.json"), filepath.Join(f.trust, "hard.json")))
		if _, err := query(t, f, false); err == nil {
			t.Fatal("hardlinked model accepted")
		}
		f = buildSemanticFixture(t)
		must(t, os.Rename(f.receiptPath, f.receiptPath+".orig"))
		must(t, os.Symlink(f.receiptPath+".orig", f.receiptPath))
		if _, err := query(t, f, false); err == nil {
			t.Fatal("symlink receipt accepted")
		}
		f = buildSemanticFixture(t)
		must(t, os.Chmod(f.lexPath, 0644))
		if _, err := query(t, f, true); err == nil {
			t.Fatal("mode 0644 lexical sqlite accepted")
		}
		f = buildSemanticFixture(t)
		modelPath := filepath.Join(f.modelDir, "model_int8.onnx")
		must(t, os.Rename(modelPath, modelPath+".orig"))
		must(t, os.Symlink(modelPath+".orig", modelPath))
		if _, err := query(t, f, false); err == nil {
			t.Fatal("symlink model accepted")
		}
	})
}

type roundTripFunc func(*http.Request) (*http.Response, error)

func (f roundTripFunc) RoundTrip(r *http.Request) (*http.Response, error) { return f(r) }

func TestProvisionEmbedModelHTTPSAndVerification(t *testing.T) {
	spec := testEmbedSpec(t)
	bodies := map[string]string{"config.json": "config", "model_int8.onnx": "onnx", "tokenizer.json": "tokenizer"}
	trust := t.TempDir()
	requests := 0
	transport := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		requests++
		name := filepath.Base(r.URL.Path)
		body, ok := bodies[name]
		if !ok {
			return &http.Response{StatusCode: 404, Body: io.NopCloser(strings.NewReader(""))}, nil
		}
		return &http.Response{StatusCode: 200, Body: io.NopCloser(strings.NewReader(body)), Header: make(http.Header)}, nil
	})
	must(t, provisionEmbedModel(t.Context(), trust, spec, transport))
	modelDir := filepath.Join(trust, indexDir, "models", spec.SHA256)
	for _, name := range []string{"config.json", "model_int8.onnx", "tokenizer.json"} {
		path := filepath.Join(modelDir, name)
		st, err := os.Lstat(path)
		must(t, err)
		if st.Mode().Perm() != 0600 || !st.Mode().IsRegular() {
			t.Fatal("wrong provisioned file mode")
		}
	}
	if requests != 3 {
		t.Fatalf("requests = %d", requests)
	}
	must(t, provisionEmbedModel(t.Context(), trust, spec, transport))
	if requests != 3 {
		t.Fatal("idempotent provision downloaded again")
	}
	t.Run("reject_non_https_redirect", func(t *testing.T) {
		bad := testEmbedSpec(t)
		bad.URLs = map[string]string{}
		for _, file := range bad.Files {
			bad.URLs[file.Name] = "https://example.invalid/" + file.Name
		}
		tr := roundTripFunc(func(r *http.Request) (*http.Response, error) {
			h := make(http.Header)
			h.Set("Location", "http://insecure.invalid/file")
			return &http.Response{StatusCode: 302, Body: io.NopCloser(strings.NewReader("")), Header: h, Request: r}, nil
		})
		if err := provisionEmbedModel(t.Context(), t.TempDir(), bad, tr); err == nil {
			t.Fatal("non-HTTPS redirect accepted")
		}
	})
	t.Run("reject_size_or_digest_mismatch", func(t *testing.T) {
		badTrust := t.TempDir()
		tr := roundTripFunc(func(r *http.Request) (*http.Response, error) {
			return &http.Response{StatusCode: 200, Body: io.NopCloser(strings.NewReader("wrong")), Header: make(http.Header)}, nil
		})
		if err := provisionEmbedModel(t.Context(), badTrust, spec, tr); err == nil {
			t.Fatal("wrong model bytes accepted")
		}
		entries, err := os.ReadDir(filepath.Join(badTrust, indexDir, "models"))
		if err == nil {
			for _, ent := range entries {
				if strings.HasPrefix(ent.Name(), ".provision-") {
					t.Fatal("provision temp file leaked")
				}
			}
		}
	})
}
