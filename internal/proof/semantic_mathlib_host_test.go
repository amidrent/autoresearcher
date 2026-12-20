//go:build host_lean

package proof

import (
	"os"
	"path/filepath"
	"testing"
)

func TestHostSemanticMathlibPinnedModel(t *testing.T) {
	modelSource := os.Getenv("AR_SEMANTIC_MODEL_DIR")
	if modelSource == "" {
		t.Skip("pinned embedding model not provisioned in test environment")
	}
	runtimeRoot := os.Getenv("AR_SEMANTIC_RUNTIME_ROOT")
	trust, lean, _ := indexFixture(t)
	writeSemanticTrust(t, trust)
	modelsDir := filepath.Join(trust, indexDir, "models")
	must(t, os.MkdirAll(modelsDir, 0700))
	dest := filepath.Join(modelsDir, PinnedEmbedModelSHA256)
	must(t, os.MkdirAll(dest, 0700))
	for _, file := range pinnedEmbeddedModel.Files {
		data, err := os.ReadFile(filepath.Join(modelSource, file.Name))
		must(t, err)
		if int64(len(data)) != file.Size || digest(data) != file.SHA256 {
			t.Fatalf("host model file mismatch: %s", file.Name)
		}
		writeTest(t, filepath.Join(dest, file.Name), data)
	}
	rt := ToolRuntime{RuntimeRoot: runtimeRoot}
	receipt, err := BuildSemanticMathlib(t.Context(), rt, trust, lean)
	must(t, err)
	if receipt.ManifestSHA256 == "" || receipt.SQLiteSHA256 == "" || receipt.LoogleSQLiteSHA256 == "" || receipt.RowCount != 5 {
		t.Fatalf("unexpected receipt: %+v", receipt)
	}
	hits, err := QuerySemanticMathlib(t.Context(), rt, trust, lean, mapPattern, 5, true)
	must(t, err)
	found := false
	for _, hit := range hits {
		if hit.Name == "List.map" && hit.Module == "Init.Prelude" {
			found = true
		}
	}
	if !found {
		t.Fatalf("List.map missing from host hybrid query: %+v", hits)
	}
	dense, err := QuerySemanticMathlib(t.Context(), rt, trust, lean, "List map function", 5, false)
	must(t, err)
	if len(dense) == 0 {
		t.Fatal("empty host dense query")
	}
}
