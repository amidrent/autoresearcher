package proof

import (
	"bytes"
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

const mapPattern = "(?a → ?b) → List ?a → List ?b"
const repeatedPattern = "(?a → ?b) → List ?a → List ?a"
const mapSignature = "{α β : Type u} → (f : α → β) → (xs : List α) → List β"

func TestStructuralTypeUnification(t *testing.T) {
	for _, tc := range []struct {
		query, signature string
		want             bool
	}{
		{mapPattern, mapSignature, true},
		{repeatedPattern, mapSignature, false},
		{"(?a -> ?b) -> List ?a -> List ?b", mapSignature, true},
		{"(?b → ?a) → List ?a → List ?b", mapSignature, false},
		{"(?a → ?a) → List ?a → List ?a", mapSignature, false},
		{"List ?a → (?a → ?b) → List ?b", mapSignature, false},
		{"(?a → ?b) → List _ → List _", mapSignature, true},
		{"?f ?a → ?f ?a", "Option (List Nat) → Option (List Nat)", true},
		{"?f ?a → ?f ?a", "Option (List Nat) → Option (List Int)", false},
		{"List (?a → ?b)", "(List α) → β", false},
		{"∀ (x : Nat), P x → P x", "∀ (n : Nat), P n → P n", true},
		{"forall x : Nat, P x -> P x", "(n : Nat) → P n → P n", true},
		{"∀ (x y : Nat), x = y", "∀ (a b : Nat), b = a", false},
		{"(a : Type) → a → a", "(b : Type) → b → Nat", false},
		{"(a : Type) → a → a", "{b : Type} → Type → b → b", false},
		{"{a b : Type u} → (a → b) → List a → List b", mapSignature, true},
		{"Nat → Nat → Nat", "(Nat → Nat) → Nat", false},
		{"∀ {A : Type}, A → A", "(A : Type) → A → A", false},
		{"_ → _", "[Inhabited α] → α → Option α", true},
		{"?x → ?x", "(∀ (a : Nat), P a) → (∀ (b : Nat), P b)", true},
		{"?x → ?x", "(∀ (a : Nat), P a) → (∀ (b : Nat), Q b)", false},
	} {
		ok, err := MatchLeanType(tc.query, tc.signature)
		if err != nil || ok != tc.want {
			t.Errorf("%s vs %s = %v, %v; want %v", tc.query, tc.signature, ok, err, tc.want)
		}
	}
	for _, s := range []string{"", "(Nat", "Nat →", "?", "Nat ; DROP", "∀ (x : A),", "?a )", "(x : Nat)", strings.Repeat("(a → ", 500)} {
		if _, err := MatchLeanType(s, mapSignature); err == nil {
			t.Error("malformed query", s)
		}
	}
}

func gitFixtureRun(t *testing.T, dir string, env []string, args ...string) string {
	t.Helper()
	cmd := exec.Command("git", append([]string{"-C", dir}, args...)...)
	cmd.Env = append(os.Environ(), env...)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("git %v: %v: %s", args, err, out)
	}
	return strings.TrimSpace(string(out))
}

func initGitMathlibFixture(t *testing.T, pkg string) (rev string) {
	t.Helper()
	email := "fixture" + string(rune(64)) + "users.noreply.github.com"
	env := []string{
		"GIT_CONFIG_NOSYSTEM=1", "GIT_CONFIG_GLOBAL=/dev/null", "GIT_TERMINAL_PROMPT=0",
		"GIT_AUTHOR_NAME=fixture", "GIT_AUTHOR_EMAIL=" + email,
		"GIT_COMMITTER_NAME=fixture", "GIT_COMMITTER_EMAIL=" + email,
	}
	must(t, os.MkdirAll(pkg, 0700))
	gitFixtureRun(t, pkg, env, "init", "-q")
	gitFixtureRun(t, pkg, env, "add", "Mathlib")
	gitFixtureRun(t, pkg, env, "commit", "-q", "-m", "fixture")
	rev = gitFixtureRun(t, pkg, env, "rev-parse", "HEAD")
	if !gitRevision.MatchString(rev) {
		t.Fatal("fixture commit", rev)
	}
	return rev
}

func indexFixture(t *testing.T) (trust, lean string, manifest []byte) {
	t.Helper()
	base := t.TempDir()
	trust = t.TempDir()
	lean = filepath.Join(base, "verification/lean")
	elan := filepath.Join(base, ".elan")
	t.Setenv("ELAN_HOME", elan)
	writeTest(t, filepath.Join(lean, "lean-toolchain"), []byte("test/lean:v1\n"))
	writeTest(t, filepath.Join(elan, "toolchains/test--lean---v1/src/lean/Init/Prelude.lean"), []byte(`
/- Outer /- def List.spoof : (α → β) → List α → List β := x -/ -/
@[inline] def List.reversed (f : β → α) : (l : List α) → List β := by exact []
@[specialize, implicit_reducible] def List.map (f : α → β) : (l : List α) → List β
  | nil => nil
  | cons a as => cons (f a) (map f as)
`))
	pkg := filepath.Join(lean, ".lake/packages/mathlib")
	writeTest(t, filepath.Join(pkg, "Mathlib/Data/Example.lean"), []byte(`
namespace Example
section
-- theorem comment : List Nat → List Nat := x
theorem identity {α : Type}
    (xs : List α) : List α := xs
@[simp] lemma _root_.outside (x : Nat) : x = x := rfl
end
noncomputable def result : List Nat → Nat := fun _ => 0
end Example
`))
	rev := initGitMathlibFixture(t, pkg)
	manifest = []byte(`{"packages":[{"name":"mathlib","rev":"` + rev + `"}]}`)
	writeTest(t, filepath.Join(lean, "lake-manifest.json"), manifest)
	return trust, lean, manifest
}

func TestLoogleSQLiteAndStructuralPass(t *testing.T) {
	trust, lean, manifest := indexFixture(t)
	n, err := BuildLocalLoogle(t.Context(), trust, lean)
	must(t, err)
	if n != 5 {
		t.Fatalf("indexed %d", n)
	}
	path := filepath.Join(trust, indexDir, digest(manifest)+".sqlite")
	before := readTest(t, path)
	if !bytes.HasPrefix(before, []byte("SQLite format 3")) || !bytes.Contains(before, []byte("fts5")) {
		t.Fatal("not FTS5")
	}
	for _, tc := range []struct{ query, name string }{
		{mapPattern, "List.map"}, {repeatedPattern, ""}, {"List ?a -> List ?a", "Example.identity"},
		{"∀ (n : Nat), n = n", "outside"}, {"List Nat → Nat", "Example.result"}, {"(?a → ?b) → List ?b → List ?a", "List.reversed"},
		{"?a → ?a", "Example.identity"},
	} {
		hits, err := LoogleLocal(t.Context(), trust, lean, tc.query, 1)
		must(t, err)
		if tc.name == "" && len(hits) != 0 || tc.name != "" && (len(hits) != 1 || hits[0].Name != tc.name) {
			t.Fatalf("%q: %+v, want %q", tc.query, hits, tc.name)
		}
		if tc.name == "List.map" && (hits[0].Module != "Init.Prelude" || hits[0].Line != 4) {
			t.Fatal(hits)
		}
	}
	if !bytes.Equal(before, readTest(t, path)) {
		t.Fatal("read-only query mutated index")
	}
	writeTest(t, filepath.Join(lean, "lake-manifest.json"), append(manifest, '\n'))
	if _, err := LoogleLocal(t.Context(), trust, lean, mapPattern, 1); err == nil {
		t.Fatal("stale index")
	}
	wrong := filepath.Join(trust, indexDir, digest(append(manifest, '\n'))+".sqlite")
	writeTest(t, wrong, before)
	if _, err := LoogleLocal(t.Context(), trust, lean, mapPattern, 1); err == nil {
		t.Fatal("renamed stale SQLite")
	}
}

func TestLoogleRejectsUnpinnedInputs(t *testing.T) {
	trust, lean, _ := indexFixture(t)
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := BuildLocalLoogle(ctx, trust, lean); !errors.Is(err, context.Canceled) {
		t.Fatal("canceled build", err)
	}
	writeTest(t, filepath.Join(lean, ".lake/packages/mathlib/.git/HEAD"), []byte(strings.Repeat("a", 40)))
	if _, err := BuildLocalLoogle(t.Context(), trust, lean); err == nil {
		t.Fatal("revision mismatch")
	}
	entries, err := os.ReadDir(filepath.Join(trust, indexDir))
	if err != nil || len(entries) != 0 {
		t.Fatal("published partial index", entries, err)
	}
}
