package proof

import (
	"context"
	"database/sql"
	"encoding/base64"
	"errors"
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

func nestedIndexFixture(t *testing.T) (trust, lean string, manifest []byte) {
	t.Helper()
	trust, lean, _ = indexFixture(t)
	pkg := filepath.Join(lean, ".lake/packages/mathlib")
	writeTest(t, filepath.Join(pkg, "Mathlib/A.lean"), []byte("theorem alpha (n : Nat) : n = n := rfl\n"))
	writeTest(t, filepath.Join(pkg, "Mathlib/A/B.lean"), []byte("theorem beta (n : Nat) : n = n := rfl\n"))
	writeTest(t, filepath.Join(pkg, "Mathlib/Sub/Deep/C.lean"), []byte("theorem gamma (n : Nat) : n = n := rfl\n"))
	rev := commitGitFixture(t, pkg, "nested")
	manifest = []byte(`{"packages":[{"name":"mathlib","rev":"` + rev + `"}]}`)
	writeTest(t, filepath.Join(lean, "lake-manifest.json"), manifest)
	return trust, lean, manifest
}

func prepareSemanticFixture(t *testing.T, nested bool) *semanticFixture {
	t.Helper()
	var trust, lean string
	if nested {
		trust, lean, _ = nestedIndexFixture(t)
	} else {
		trust, lean, _ = indexFixture(t)
	}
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
	return &semanticFixture{
		trust: trust, lean: lean, keys: keys, spec: spec, pin: pin, decls: decls,
		hits: decls.Hits, modelDir: modelDir,
		lexPath:     filepath.Join(index, pin.hash+semanticSQLiteSuffix),
		semPath:     filepath.Join(index, pin.hash+"-"+spec.SHA256+semanticSQLiteSuffix),
		receiptPath: filepath.Join(index, pin.hash+"-"+spec.SHA256+semanticReceiptSuffix),
	}
}

func buildSemanticFixture(t *testing.T) *semanticFixture {
	t.Helper()
	f := prepareSemanticFixture(t, false)
	lf, err := os.OpenFile(f.lexPath, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0600)
	must(t, err)
	_, err = populateIndexFromHits(t.Context(), lf, f.pin, f.decls.Hits)
	must(t, err)
	must(t, lf.Sync())
	must(t, lf.Close())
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
		SemanticIndexDBSchema, f.pin.hash, f.pin.rev, f.decls.PreludeSHA256, f.decls.DeclarationsSHA256,
		f.spec.ID, f.spec.Revision, f.spec.SHA256, f.spec.Dims, f.spec.Quantization, len(f.decls.Hits), vecSHA)
	must(t, err)
	for i, hit := range f.decls.Hits {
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
		ManifestSHA256: f.pin.hash, MathlibRev: f.pin.rev, PreludeSHA256: f.decls.PreludeSHA256,
		DeclarationsSHA256: f.decls.DeclarationsSHA256, EmbedModelID: f.spec.ID, EmbedModelRev: f.spec.Revision,
		EmbedModelSHA256: f.spec.SHA256, Dims: f.spec.Dims, Quantization: f.spec.Quantization,
		RowCount: len(f.decls.Hits), VectorsSHA256: vecSHA, SQLiteSHA256: digest(sqliteRaw),
		LoogleSQLiteSHA256: digest(lexRaw),
	}
	must(t, f.receipt.Validate())
	f.envelope = SemanticIndexEnvelope{SchemaVersion: SemanticIndexEnvelopeSchema, Receipt: f.receipt, Signature: []byte{}}
	f.envelope.Signature, err = novelty.SignV3(f.trust, f.keys.P, novelty.V4SemanticIndex, f.envelope)
	must(t, err)
	rawEnv, err := novelty.Canonical(f.envelope)
	must(t, err)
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

func withSemanticBuildStub(t *testing.T, fn func(context.Context, ToolRuntime, *os.File, *verifiedEmbedModel, []byte) ([]byte, error)) {
	t.Helper()
	old := semanticBuildFunc
	semanticBuildFunc = fn
	t.Cleanup(func() { semanticBuildFunc = old })
}

func withSemanticModelHook(t *testing.T, fn func()) {
	t.Helper()
	old := semanticModelHook
	semanticModelHook = fn
	t.Cleanup(func() { semanticModelHook = old })
}

func writeStubSemanticDB(t *testing.T, out *os.File, input []byte, damage string) []byte {
	t.Helper()
	var body semanticBuildInput
	must(t, novelty.Decode(input, &body))
	vectors := make([][]byte, len(body.Declarations))
	rows := make([]canonicalVectorRow, len(body.Declarations))
	for i, hit := range body.Declarations {
		vectors[i] = []byte{byte(i + 1), byte(i + 2), byte(i + 3), byte(i + 4)}
		rows[i] = canonicalVectorRow{Line: hit.Line, Module: hit.Module, Name: hit.Name,
			Signature: hit.Signature, Vector: base64.StdEncoding.EncodeToString(vectors[i])}
	}
	vecSHA, err := computeVectorsSHA256(rows)
	must(t, err)
	db, err := openSQLite(out, false)
	must(t, err)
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
		body.SchemaVersion, body.ManifestSHA256, body.MathlibRev, body.PreludeSHA256,
		body.DeclarationsSHA256, body.EmbedModelID, body.EmbedModelRev, body.EmbedModelSHA256,
		body.Dims, body.Quantization, len(body.Declarations), vecSHA)
	must(t, err)
	for i, hit := range body.Declarations {
		vec := vectors[i]
		if damage == "vector" && i == len(body.Declarations)-1 {
			vec = []byte{99, 98, 97, 96}
		}
		if damage != "drop_entry" || i != len(body.Declarations)-1 {
			_, err = db.Exec(`INSERT INTO entries(name,module,signature,line,vector) VALUES(?,?,?,?,?)`,
				hit.Name, hit.Module, hit.Signature, hit.Line, vec)
			must(t, err)
		}
		if damage != "drop_declaration" || i != len(body.Declarations)-1 {
			_, err = db.Exec(`INSERT INTO declarations VALUES(?,?,?,?,'alltypes')`,
				hit.Name, hit.Module, hit.Signature, hit.Line)
			must(t, err)
		}
	}
	must(t, db.Close())
	raw, err := novelty.Canonical(semanticBuildSummary{RowCount: len(body.Declarations), VectorsSHA256: vecSHA})
	must(t, err)
	return raw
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

func TestProvisionEmbedModelRecoversInterruptedAndCorrupt(t *testing.T) {
	spec := testEmbedSpec(t)
	bodies := map[string]string{"config.json": "config", "model_int8.onnx": "onnx", "tokenizer.json": "tokenizer"}
	newTransport := func(requests *int) http.RoundTripper {
		return roundTripFunc(func(r *http.Request) (*http.Response, error) {
			*requests++
			name := filepath.Base(r.URL.Path)
			body, ok := bodies[name]
			if !ok {
				return &http.Response{StatusCode: 404, Body: io.NopCloser(strings.NewReader(""))}, nil
			}
			return &http.Response{StatusCode: 200, Body: io.NopCloser(strings.NewReader(body)), Header: make(http.Header)}, nil
		})
	}
	checkProvisioned := func(t *testing.T, trust string) {
		t.Helper()
		models := filepath.Join(trust, indexDir, "models")
		entries, err := os.ReadDir(models)
		must(t, err)
		if len(entries) != 1 || entries[0].Name() != spec.SHA256 {
			t.Fatalf("unexpected model staging debris: %v", entries)
		}
		modelDir := filepath.Join(models, spec.SHA256)
		st, err := os.Lstat(modelDir)
		must(t, err)
		if st.Mode().Perm() != 0700 || !st.IsDir() {
			t.Fatal("destination model directory mode")
		}
		for _, file := range spec.Files {
			path := filepath.Join(modelDir, file.Name)
			info, err := os.Lstat(path)
			must(t, err)
			if info.Mode().Perm() != 0600 || !info.Mode().IsRegular() {
				t.Fatal("provisioned model file mode")
			}
			if got := string(readTest(t, path)); got != bodies[file.Name] {
				t.Fatalf("provisioned %s content mismatch: %q", file.Name, got)
			}
		}
	}
	t.Run("partial_config_only", func(t *testing.T) {
		trust := t.TempDir()
		models := filepath.Join(trust, indexDir, "models")
		must(t, os.MkdirAll(models, 0700))
		modelDir := filepath.Join(models, spec.SHA256)
		must(t, os.MkdirAll(modelDir, 0700))
		writeTest(t, filepath.Join(modelDir, "config.json"), []byte("config"))
		requests := 0
		must(t, provisionEmbedModel(t.Context(), trust, spec, newTransport(&requests)))
		if requests != 3 {
			t.Fatalf("requests = %d", requests)
		}
		checkProvisioned(t, trust)
	})
	t.Run("corrupt_and_extra_entry", func(t *testing.T) {
		trust := t.TempDir()
		models := filepath.Join(trust, indexDir, "models")
		must(t, os.MkdirAll(models, 0700))
		modelDir := filepath.Join(models, spec.SHA256)
		must(t, os.MkdirAll(modelDir, 0700))
		for _, file := range spec.Files {
			writeTest(t, filepath.Join(modelDir, file.Name), []byte("corrupt-"+file.Name))
		}
		writeTest(t, filepath.Join(modelDir, "stale.tmp"), []byte("stale"))
		requests := 0
		must(t, provisionEmbedModel(t.Context(), trust, spec, newTransport(&requests)))
		if requests != 3 {
			t.Fatalf("requests = %d", requests)
		}
		checkProvisioned(t, trust)
	})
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
	query := func(f *semanticFixture, hybrid bool) ([]SemanticHit, error) {
		return querySemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, mapPattern, 10, hybrid, f.spec)
	}
	type tamperCase struct {
		name    string
		hybrid  bool
		mutate  func(t *testing.T, f *semanticFixture)
		wantIs  error
		wantSub string
	}
	cases := []tamperCase{
		{
			name: "coordinated_sqlite_and_vectors_metadata", hybrid: true,
			mutate: func(t *testing.T, f *semanticFixture) {
				mutateFixtureDB(t, f.semPath, func(db *sql.DB) {
					_, err := db.Exec(`UPDATE entries SET vector=? WHERE rowid=(SELECT MIN(rowid) FROM entries)`, []byte{9, 9, 9, 9})
					must(t, err)
					_, err = db.Exec(`UPDATE metadata SET vectors_sha256=?`, digest([]byte("forged")))
					must(t, err)
				})
			},
			wantIs: ErrInvalid, wantSub: "semantic sqlite digest rejected",
		},
		{
			name: "receipt_signed_field_mutation", hybrid: true,
			mutate: func(t *testing.T, f *semanticFixture) {
				env := f.envelope
				env.Receipt.RowCount = f.receipt.RowCount - 1
				raw, err := novelty.Canonical(env)
				must(t, err)
				writeTest(t, f.receiptPath, raw)
			},
			wantIs: ErrInvalid, wantSub: "semantic receipt rejected",
		},
		{
			name: "receipt_unsigned_field_substitution", hybrid: false,
			mutate: func(t *testing.T, f *semanticFixture) {
				env := f.envelope
				env.Receipt.VectorsSHA256 = digest([]byte("unsigned"))
				env.Receipt.SQLiteSHA256 = digest(readTest(t, f.semPath))
				raw, err := novelty.Canonical(env)
				must(t, err)
				writeTest(t, f.receiptPath, raw)
			},
			wantIs: ErrInvalid, wantSub: "semantic receipt rejected",
		},
		{
			name: "lexical_fabricated_row", hybrid: true,
			mutate: func(t *testing.T, f *semanticFixture) {
				mutateFixtureDB(t, f.lexPath, func(db *sql.DB) {
					_, err := db.Exec(`DELETE FROM declarations WHERE name='List.map'`)
					must(t, err)
					_, err = db.Exec(`INSERT INTO declarations VALUES('Fake.member','Fake','(x : Nat) → Nat',1,'alltypes')`)
					must(t, err)
				})
			},
			wantIs: ErrInvalid, wantSub: "lexical inventory digest rejected",
		},
		{
			name: "lexical_deleted_final_match_zero_hits", hybrid: true,
			mutate: func(t *testing.T, f *semanticFixture) {
				mutateFixtureDB(t, f.lexPath, func(db *sql.DB) {
					_, err := db.Exec(`DELETE FROM declarations WHERE name='List.map'`)
					must(t, err)
				})
			},
			wantIs: ErrInvalid, wantSub: "lexical inventory digest rejected",
		},
		{
			name: "lexical_cross_check_rejects_unlisted_signature", hybrid: true,
			mutate: func(t *testing.T, f *semanticFixture) {
				mutateFixtureDB(t, f.semPath, func(db *sql.DB) {
					_, err := db.Exec(`UPDATE entries SET signature='(f : Nat → Nat) → Nat' WHERE name='List.map'`)
					must(t, err)
				})
				rec := f.receipt
				rec.SQLiteSHA256 = digest(readTest(t, f.semPath))
				writeFixtureReceipt(t, f, rec)
			},
			wantIs: ErrInvalid, wantSub: "lexical row not authenticated by signed semantic index",
		},
		{
			name: "cold_warm_cache_tamper", hybrid: true,
			mutate: func(t *testing.T, f *semanticFixture) {
				mutateFixtureDB(t, f.semPath, func(db *sql.DB) {
					_, err := db.Exec(`UPDATE entries SET vector=? WHERE rowid=(SELECT MIN(rowid) FROM entries)`, []byte{7, 7, 7, 7})
					must(t, err)
				})
			},
			wantIs: ErrInvalid, wantSub: "semantic sqlite digest rejected",
		},
		{
			name: "stale_manifest", hybrid: true,
			mutate: func(t *testing.T, f *semanticFixture) {
				writeTest(t, filepath.Join(f.lean, "lake-manifest.json"),
					[]byte(`{"packages":[{"name":"mathlib","rev":"`+strings.Repeat("f", 40)+`"}]}`))
			},
			wantIs: nil, wantSub: "no such file",
		},
		{
			name: "stale_mathlib_rev", hybrid: true,
			mutate: func(t *testing.T, f *semanticFixture) {
				rec := f.receipt
				rec.MathlibRev = strings.Repeat("f", 40)
				writeFixtureReceipt(t, f, rec)
			},
			wantIs: ErrInvalid, wantSub: "stale semantic receipt",
		},
		{
			name: "stale_embed_model_sha", hybrid: true,
			mutate: func(t *testing.T, f *semanticFixture) {
				rec := f.receipt
				rec.EmbedModelSHA256 = strings.Repeat("a", 64)
				writeFixtureReceipt(t, f, rec)
			},
			wantIs: ErrInvalid, wantSub: "stale semantic receipt",
		},
		{
			name: "tampered_model_file", hybrid: true,
			mutate: func(t *testing.T, f *semanticFixture) {
				path := filepath.Join(f.modelDir, "model_int8.onnx")
				must(t, os.Rename(path, path+".orig"))
				writeTest(t, path, []byte("evil"))
			},
			wantIs: ErrInvalid, wantSub: "embedding model digest mismatch",
		},
		{
			name: "unsafe_sqlite_mode", hybrid: false,
			mutate: func(t *testing.T, f *semanticFixture) { must(t, os.Chmod(f.semPath, 0644)) },
			wantIs: ErrUnsafePath, wantSub: "unsafe or replaced proof path",
		},
		{
			name: "unsafe_model_mode", hybrid: false,
			mutate: func(t *testing.T, f *semanticFixture) {
				must(t, os.Chmod(filepath.Join(f.modelDir, "tokenizer.json"), 0644))
			},
			wantIs: ErrUnsafePath, wantSub: "unsafe or replaced proof path",
		},
		{
			name: "unsafe_sqlite_hardlink", hybrid: false,
			mutate: func(t *testing.T, f *semanticFixture) {
				must(t, os.Link(f.semPath, filepath.Join(f.trust, "hard.sqlite")))
			},
			wantIs: ErrUnsafePath, wantSub: "unsafe or replaced proof path",
		},
		{
			name: "unsafe_sqlite_symlink", hybrid: false,
			mutate: func(t *testing.T, f *semanticFixture) {
				must(t, os.Rename(f.semPath, f.semPath+".orig"))
				must(t, os.Symlink(f.semPath+".orig", f.semPath))
			},
			wantIs: ErrUnsafePath, wantSub: "unsafe or replaced proof path",
		},
		{
			name: "unsafe_model_hardlink", hybrid: false,
			mutate: func(t *testing.T, f *semanticFixture) {
				must(t, os.Link(filepath.Join(f.modelDir, "config.json"), filepath.Join(f.trust, "hard.json")))
			},
			wantIs: ErrUnsafePath, wantSub: "unsafe or replaced proof path",
		},
		{
			name: "unsafe_receipt_symlink", hybrid: false,
			mutate: func(t *testing.T, f *semanticFixture) {
				must(t, os.Rename(f.receiptPath, f.receiptPath+".orig"))
				must(t, os.Symlink(f.receiptPath+".orig", f.receiptPath))
			},
			wantIs: ErrUnsafePath, wantSub: "unsafe or replaced proof path",
		},
		{
			name: "unsafe_lexical_mode", hybrid: true,
			mutate: func(t *testing.T, f *semanticFixture) { must(t, os.Chmod(f.lexPath, 0644)) },
			wantIs: ErrUnsafePath, wantSub: "unsafe or replaced proof path",
		},
		{
			name: "unsafe_model_symlink", hybrid: false,
			mutate: func(t *testing.T, f *semanticFixture) {
				path := filepath.Join(f.modelDir, "model_int8.onnx")
				must(t, os.Rename(path, path+".orig"))
				must(t, os.Symlink(path+".orig", path))
			},
			wantIs: ErrUnsafePath, wantSub: "unsafe or replaced proof path",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			f := buildSemanticFixture(t)
			calls := 0
			withSemanticStub(t, func(ctx context.Context, deps semanticQueryDeps) ([]semanticCandidate, error) {
				calls++
				return stubCandidates(f)(ctx, deps)
			})
			if _, err := query(f, tc.hybrid); err != nil {
				t.Fatalf("positive control failed: %v", err)
			}
			if calls != 1 {
				t.Fatalf("positive control semantic calls = %d", calls)
			}
			calls = 0
			tc.mutate(t, f)
			hits, err := query(f, tc.hybrid)
			if err == nil || len(hits) != 0 || calls != 0 {
				t.Fatalf("tamper accepted or queried: hits=%v calls=%d err=%v", hits, calls, err)
			}
			if tc.wantIs != nil && !errors.Is(err, tc.wantIs) {
				t.Fatalf("wrong error category: %v", err)
			}
			if !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("error %q does not contain %q", err, tc.wantSub)
			}
		})
	}
}

func TestSemanticQueryClosedJSONDecoding(t *testing.T) {
	valid := `[{"name":"A","module":"M","signature":"S","line":1,"score":0.5}]`
	hits, err := decodeSemanticCandidates([]byte(valid), 10)
	must(t, err)
	if len(hits) != 1 || hits[0].Name != "A" || hits[0].Score != 0.5 {
		t.Fatalf("valid decode wrong: %+v", hits)
	}
	bad := map[string]string{
		"null":                  `null`,
		"not_array":             `{"name":"A","module":"M","signature":"S","line":1,"score":0.5}`,
		"missing_score":         `[{"name":"A","module":"M","signature":"S","line":1}]`,
		"missing_signature":     `[{"name":"A","module":"M","line":1,"score":0.5}]`,
		"null_field":            `[{"name":null,"module":"M","signature":"S","line":1,"score":0.5}]`,
		"unknown_field":         `[{"name":"A","module":"M","signature":"S","line":1,"score":0.5,"extra":1}]`,
		"duplicate_key":         `[{"name":"A","name":"B","module":"M","signature":"S","line":1,"score":0.5}]`,
		"duplicate_json_member": `[{"name":"A","module":"M","signature":"S","line":1,"score":0.5,"score":0.2}]`,
		"trailing_tokens":       valid + ` {}`,
		"invalid_score":         `[{"name":"A","module":"M","signature":"S","line":1,"score":2.5}]`,
	}
	for name, raw := range bad {
		t.Run(name, func(t *testing.T) {
			_, err := decodeSemanticCandidates([]byte(raw), 10)
			if err == nil || !errors.Is(err, ErrInvalid) {
				t.Fatalf("malformed response accepted: %s: %v", raw, err)
			}
		})
	}
}

func TestSemanticQueryRequiresExactCandidateInventory(t *testing.T) {
	for _, tc := range []struct {
		name   string
		hybrid bool
		build  func(f *semanticFixture) []semanticCandidate
	}{
		{"empty_dense", false, func(*semanticFixture) []semanticCandidate { return []semanticCandidate{} }},
		{"empty_hybrid", true, func(*semanticFixture) []semanticCandidate { return nil }},
		{"truncated_hybrid", true, func(f *semanticFixture) []semanticCandidate {
			hit := f.hits[0]
			return []semanticCandidate{{Name: hit.Name, Module: hit.Module, Signature: hit.Signature, Line: hit.Line, Score: 0.5}}
		}},
		{"excess_candidates", false, func(f *semanticFixture) []semanticCandidate {
			out := make([]semanticCandidate, 0, len(f.hits)+1)
			for _, hit := range f.hits {
				out = append(out, semanticCandidate{Name: hit.Name, Module: hit.Module, Signature: hit.Signature, Line: hit.Line, Score: 0.5})
			}
			out = append(out, out[0])
			return out
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f := buildSemanticFixture(t)
			withSemanticStub(t, func(ctx context.Context, deps semanticQueryDeps) ([]semanticCandidate, error) {
				return tc.build(f), nil
			})
			hits, err := querySemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, mapPattern, 10, tc.hybrid, f.spec)
			if err == nil || len(hits) != 0 || !errors.Is(err, ErrInvalid) ||
				!strings.Contains(err.Error(), "incomplete semantic candidate inventory") {
				t.Fatalf("candidate inventory mismatch accepted: hits=%v err=%v", hits, err)
			}
		})
	}
}

func TestSemanticQueryRejectsDuplicateCandidateIdentity(t *testing.T) {
	for _, tc := range []struct {
		name   string
		hybrid bool
		limit  int
	}{
		{"dense_exact_length_duplicate", false, 10},
		{"hybrid_exact_length_duplicate", true, 10},
		{"dense_limit_duplicate", false, 3},
		{"hybrid_limit_duplicate", true, 3},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f := buildSemanticFixture(t)
			withSemanticStub(t, func(ctx context.Context, deps semanticQueryDeps) ([]semanticCandidate, error) {
				out := make([]semanticCandidate, 0, min(deps.Limit, len(f.hits)))
				for i, hit := range f.hits {
					if i >= deps.Limit {
						break
					}
					out = append(out, semanticCandidate{Name: hit.Name, Module: hit.Module, Signature: hit.Signature, Line: hit.Line, Score: 0.9 - float64(i)*0.1})
				}
				if len(out) < 2 {
					t.Fatalf("fixture too small for duplicate identity: %+v", out)
				}
				dup := out[0]
				dup.Score = 0.01
				out[len(out)-1] = dup
				return out, nil
			})
			hits, err := querySemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, mapPattern, tc.limit, tc.hybrid, f.spec)
			if err == nil || len(hits) != 0 || !errors.Is(err, ErrInvalid) ||
				!strings.Contains(err.Error(), "duplicate semantic candidate identity") {
				t.Fatalf("duplicate candidate identity accepted: hits=%v err=%v", hits, err)
			}
		})
	}
}

func TestSemanticModelMutationBetweenVerificationAndConsumption(t *testing.T) {
	t.Run("build", func(t *testing.T) {
		f := prepareSemanticFixture(t, false)
		stubCalled := false
		withSemanticBuildStub(t, func(ctx context.Context, rt ToolRuntime, out *os.File, model *verifiedEmbedModel, input []byte) ([]byte, error) {
			stubCalled = true
			return writeStubSemanticDB(t, out, input, "valid"), nil
		})
		withSemanticModelHook(t, func() {
			path := filepath.Join(f.modelDir, "model_int8.onnx")
			must(t, os.Rename(path, path+".orig"))
			writeTest(t, path, []byte("substituted"))
		})
		if _, err := buildSemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, f.spec); !errors.Is(err, ErrUnsafePath) {
			t.Fatalf("substituted model accepted during build: %v", err)
		}
		if !stubCalled {
			t.Fatal("build domain stub was never consumed")
		}
		if _, err := os.Lstat(f.receiptPath); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("receipt published after model substitution: %v", err)
		}
	})
	t.Run("query", func(t *testing.T) {
		f := buildSemanticFixture(t)
		calls := 0
		withSemanticStub(t, func(ctx context.Context, deps semanticQueryDeps) ([]semanticCandidate, error) {
			calls++
			return stubCandidates(f)(ctx, deps)
		})
		if _, err := querySemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, mapPattern, 10, true, f.spec); err != nil {
			t.Fatalf("positive control failed: %v", err)
		}
		calls = 0
		withSemanticModelHook(t, func() {
			path := filepath.Join(f.modelDir, "model_int8.onnx")
			must(t, os.Rename(path, path+".orig"))
			writeTest(t, path, []byte("substituted"))
		})
		hits, err := querySemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, mapPattern, 10, true, f.spec)
		if !errors.Is(err, ErrUnsafePath) || len(hits) != 0 {
			t.Fatalf("substituted model accepted during query: hits=%v err=%v", hits, err)
		}
		if calls != 1 {
			t.Fatalf("semantic query stub calls = %d, want 1", calls)
		}
	})
}

func TestSemanticBuildRejectsBuilderOutputInconsistency(t *testing.T) {
	for _, tc := range []struct {
		damage  string
		wantSub string
	}{
		{"vector", "semantic vectors digest mismatch"},
		{"drop_declaration", "semantic declarations row count mismatch"},
		{"drop_entry", "semantic entries row count mismatch"},
	} {
		t.Run(tc.damage, func(t *testing.T) {
			f := prepareSemanticFixture(t, false)
			withSemanticBuildStub(t, func(ctx context.Context, rt ToolRuntime, out *os.File, model *verifiedEmbedModel, input []byte) ([]byte, error) {
				return writeStubSemanticDB(t, out, input, tc.damage), nil
			})
			if _, err := buildSemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, f.spec); err == nil || !errors.Is(err, ErrInvalid) ||
				!strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("inconsistent builder output accepted: %v", err)
			}
			for _, path := range []string{f.receiptPath, f.semPath, f.lexPath} {
				if _, err := os.Lstat(path); !errors.Is(err, os.ErrNotExist) {
					t.Fatalf("published output after inconsistent builder: %s %v", path, err)
				}
			}
		})
	}
}

func TestSemanticVectorsSHA256MatchesPythonAlgorithm(t *testing.T) {
	rows := []canonicalVectorRow{
		{Line: 7, Module: "Mathlib.Analysis.Norm", Name: "Norm.norm", Signature: "(x : ℝ) → ℝ",
			Vector: base64.StdEncoding.EncodeToString([]byte{1, 2, 3, 4})},
		{Line: 2, Module: "Init.Prelude", Name: "List.map", Signature: "(f : α → β) → List α → List β",
			Vector: base64.StdEncoding.EncodeToString([]byte{250, 251, 252, 253})},
	}
	got, err := computeVectorsSHA256(rows)
	must(t, err)
	if got != "293d65f6bb581c56e3b9f25b69ccb5b6ac4b04bca44078b73e451d47801d8fd7" {
		t.Fatalf("vectors digest mismatch with Python canonicalization: %s", got)
	}
}

func TestSemanticBuildInputCarriesAuthenticatedDocstrings(t *testing.T) {
	f := prepareSemanticFixture(t, false)
	if len(f.decls.Docstrings) != len(f.decls.Hits) {
		t.Fatalf("fixture docstrings=%d hits=%d", len(f.decls.Docstrings), len(f.decls.Hits))
	}
	var captured semanticBuildInput
	withSemanticBuildStub(t, func(ctx context.Context, rt ToolRuntime, out *os.File, model *verifiedEmbedModel, input []byte) ([]byte, error) {
		must(t, novelty.Decode(input, &captured))
		return writeStubSemanticDB(t, out, input, "valid"), nil
	})
	_, err := buildSemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, f.spec)
	must(t, err)
	if len(captured.Declarations) != len(f.decls.Hits) {
		t.Fatalf("build input declarations=%d hits=%d", len(captured.Declarations), len(f.decls.Hits))
	}
	found := false
	for i, decl := range captured.Declarations {
		hit := f.decls.Hits[i]
		if decl.Name != hit.Name || decl.Module != hit.Module || decl.Signature != hit.Signature || decl.Line != hit.Line {
			t.Fatalf("build declaration %d identity mismatch: %+v vs %+v", i, decl, hit)
		}
		if decl.Docstring != f.decls.Docstrings[i] {
			t.Fatalf("build declaration %d docstring = %q, want %q", i, decl.Docstring, f.decls.Docstrings[i])
		}
		if decl.Name == "Example.identity" {
			found = true
			if decl.Docstring != "Identity keeps a list unchanged with bold and code docs." {
				t.Fatalf("Example.identity build docstring = %q", decl.Docstring)
			}
		}
	}
	if !found {
		t.Fatal("Example.identity missing from semantic build input")
	}
}

func TestBuildSemanticTrustInitHybridCompatibility(t *testing.T) {
	f := prepareSemanticFixture(t, true)
	withSemanticBuildStub(t, func(ctx context.Context, rt ToolRuntime, out *os.File, model *verifiedEmbedModel, input []byte) ([]byte, error) {
		return writeStubSemanticDB(t, out, input, "valid"), nil
	})
	receipt, err := buildSemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, f.spec)
	must(t, err)
	if receipt.RowCount != len(f.decls.Hits) || receipt.LoogleSQLiteSHA256 == "" {
		t.Fatalf("unexpected receipt: %+v", receipt)
	}
	// trust-init's offline indexing step calls BuildLocalLoogle with the same
	// authenticated checkout and preserves the existing keys/policy.
	n, err := BuildLocalLoogle(t.Context(), f.trust, f.lean)
	must(t, err)
	if n != len(f.decls.Hits) {
		t.Fatalf("trust-init indexed %d, want %d", n, len(f.decls.Hits))
	}
	if again, err := BuildLocalLoogle(t.Context(), f.trust, f.lean); err != nil || again != n {
		t.Fatalf("repeat trust-init indexing: %d, %v", again, err)
	}
	if got := digest(readTest(t, f.lexPath)); got != receipt.LoogleSQLiteSHA256 {
		t.Fatalf("trust-init rewrote lexical index: %s != %s", got, receipt.LoogleSQLiteSHA256)
	}
	calls := 0
	withSemanticStub(t, func(ctx context.Context, deps semanticQueryDeps) ([]semanticCandidate, error) {
		calls++
		out := make([]semanticCandidate, 0, min(deps.Limit, len(f.decls.Hits)))
		for i, hit := range f.decls.Hits {
			if i >= deps.Limit {
				break
			}
			out = append(out, semanticCandidate{Name: hit.Name, Module: hit.Module, Signature: hit.Signature, Line: hit.Line, Score: 0.9 - float64(i)*0.05})
		}
		return out, nil
	})
	hits, err := querySemanticMathlib(t.Context(), ToolRuntime{}, f.trust, f.lean, mapPattern, 10, true, f.spec)
	must(t, err)
	if calls != 1 {
		t.Fatalf("semantic query calls = %d", calls)
	}
	found := false
	for _, hit := range hits {
		if hit.Name == "List.map" && hit.Module == "Init.Prelude" {
			found = true
			if len(hit.Sources) != 2 {
				t.Fatalf("List.map not hybrid-authenticated: %+v", hit)
			}
		}
	}
	if !found {
		t.Fatalf("List.map missing after trust-init: %+v", hits)
	}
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
				name := ent.Name()
				if strings.HasPrefix(name, ".stage-") || strings.HasPrefix(name, ".trash-") ||
					strings.HasPrefix(name, ".provision-") {
					t.Fatal("provision temp file leaked")
				}
			}
		}
	})
}
