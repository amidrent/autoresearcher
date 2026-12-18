//go:build host_lean

package proof

import (
	"os"
	"testing"

	"autoresearcher/internal/v6/verifier"
)

func TestHostMathlibTypeIndex(t *testing.T) {
	root, err := verifier.FindLeanRoot(os.Getenv("AR_V6_TEST_LEAN_ROOT"))
	must(t, err)
	trust := t.TempDir()
	count, err := BuildLocalLoogle(t.Context(), trust, root)
	must(t, err)
	t.Logf("indexed %d declarations", count)
	if count < 10000 {
		t.Fatal("incomplete Mathlib installation")
	}
	for _, pattern := range []string{mapPattern, repeatedPattern} {
		hits, err := LoogleLocal(t.Context(), trust, root, pattern, 20)
		must(t, err)
		found := false
		for _, h := range hits {
			if h.Name == "List.map" && h.Module == "Init.Prelude" {
				found = true
			}
		}
		if found != (pattern == mapPattern) {
			t.Fatalf("List.map result for %q: %+v", pattern, hits)
		}
	}
}
