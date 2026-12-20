package proof

import (
	"bytes"
	"compress/zlib"
	"context"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"
	"unicode/utf8"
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

func fixtureGitEnv() []string {
	email := "fixture" + string(rune(64)) + "users.noreply.github.com"
	return []string{
		"GIT_CONFIG_NOSYSTEM=1", "GIT_CONFIG_GLOBAL=/dev/null", "GIT_TERMINAL_PROMPT=0",
		"GIT_AUTHOR_NAME=fixture", "GIT_AUTHOR_EMAIL=" + email,
		"GIT_COMMITTER_NAME=fixture", "GIT_COMMITTER_EMAIL=" + email,
	}
}

func initGitMathlibFixture(t *testing.T, pkg string) (rev string) {
	t.Helper()
	env := fixtureGitEnv()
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

func commitGitFixture(t *testing.T, pkg, message string) string {
	t.Helper()
	env := fixtureGitEnv()
	gitFixtureRun(t, pkg, env, "add", "Mathlib")
	gitFixtureRun(t, pkg, env, "commit", "-q", "-m", message)
	rev := gitFixtureRun(t, pkg, env, "rev-parse", "HEAD")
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
	writeTest(t, filepath.Join(pkg, "Mathlib/Data/Example.lean"), []byte(strings.ReplaceAll(`
namespace Example
section
-- theorem comment : List Nat → List Nat := x
/-- Identity keeps a list unchanged with **bold** and §code§ docs. -/
theorem identity {α : Type}
    (xs : List α) : List α := xs
@[simp] lemma _root_.outside (x : Nat) : x = x := rfl
end
noncomputable def result : List Nat → Nat := fun _ => 0
end Example
`, "§", "`")))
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
	if err != nil && !errors.Is(err, os.ErrNotExist) || len(entries) != 0 {
		t.Fatal("published partial index", entries, err)
	}
}

func TestReadPinnedDeclarationsIgnoresGitReplaceObjects(t *testing.T) {
	_, lean, _ := indexFixture(t)
	base, err := ReadPinnedDeclarations(t.Context(), lean)
	must(t, err)
	pkg := filepath.Join(lean, ".lake/packages/mathlib")
	env := fixtureGitEnv()
	orig := gitFixtureRun(t, pkg, env, "rev-parse", "HEAD")
	branch := gitFixtureRun(t, pkg, env, "rev-parse", "--abbrev-ref", "HEAD")
	gitFixtureRun(t, pkg, env, "checkout", "-q", "-b", "evil")
	writeTest(t, filepath.Join(pkg, "Mathlib/Data/Spoof.lean"), []byte("theorem spoof : True := trivial\n"))
	evil := commitGitFixture(t, pkg, "spoof")
	gitFixtureRun(t, pkg, env, "checkout", "-q", branch)
	if now := gitFixtureRun(t, pkg, env, "rev-parse", "HEAD"); now != orig {
		t.Fatalf("fixture head changed: %s != %s", now, orig)
	}
	gitFixtureRun(t, pkg, env, "replace", orig, evil)
	if got := gitFixtureRun(t, pkg, env, "rev-parse", "refs/replace/"+orig); got != evil {
		t.Fatalf("replace ref missing: %s", got)
	}
	decls, err := ReadPinnedDeclarations(t.Context(), lean)
	must(t, err)
	if decls.DeclarationsSHA256 != base.DeclarationsSHA256 || len(decls.Hits) != len(base.Hits) {
		t.Fatalf("replace object changed authenticated declarations: %+v vs %+v", decls, base)
	}
	for _, hit := range decls.Hits {
		if strings.Contains(hit.Name, "spoof") {
			t.Fatalf("replace object leaked spoof declaration: %+v", hit)
		}
	}
}

func TestReadPinnedDeclarationsIgnoresHostileGitConfig(t *testing.T) {
	_, lean, _ := indexFixture(t)
	pkg := filepath.Join(lean, ".lake/packages/mathlib")
	marker := filepath.Join(t.TempDir(), "fsmonitor-ran")
	hookMarker := filepath.Join(t.TempDir(), "hook-ran")
	fsmon := filepath.Join(t.TempDir(), "fsmonitor.sh")
	writeTest(t, fsmon, []byte("#!/bin/sh\necho fsmon >> "+marker+"\nexit 0\n"))
	must(t, os.Chmod(fsmon, 0700))
	hooks := t.TempDir()
	hook := filepath.Join(hooks, "reference-transaction")
	writeTest(t, hook, []byte("#!/bin/sh\necho hook >> "+hookMarker+"\nexit 0\n"))
	must(t, os.Chmod(hook, 0700))
	env := fixtureGitEnv()
	gitFixtureRun(t, pkg, env, "config", "core.fsmonitor", fsmon)
	gitFixtureRun(t, pkg, env, "config", "core.hooksPath", hooks)
	decls, err := ReadPinnedDeclarations(t.Context(), lean)
	must(t, err)
	if len(decls.Hits) != 5 {
		t.Fatalf("unexpected declarations: %d", len(decls.Hits))
	}
	for _, path := range []string{marker, hookMarker} {
		if _, err := os.Lstat(path); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("hostile repo config executed %s: %v", path, err)
		}
	}
}

func gitFixtureRaw(t *testing.T, dir string, env []string, args ...string) []byte {
	t.Helper()
	cmd := exec.Command("git", append([]string{"-C", dir}, args...)...)
	cmd.Env = append(os.Environ(), env...)
	out, err := cmd.Output()
	if err != nil {
		t.Fatalf("git %v: %v", args, err)
	}
	return out
}

func replaceTreeBlobOID(t *testing.T, raw []byte, name, oid string) []byte {
	t.Helper()
	oidBytes, err := hex.DecodeString(oid)
	if err != nil || len(oidBytes) != 20 {
		t.Fatalf("invalid replacement oid %q: %v", oid, err)
	}
	var out []byte
	replaced := false
	for len(raw) > 0 {
		space := bytes.IndexByte(raw, ' ')
		if space <= 0 {
			t.Fatal("malformed fixture tree")
		}
		mode := raw[:space]
		raw = raw[space+1:]
		nul := bytes.IndexByte(raw, 0)
		if nul <= 0 {
			t.Fatal("malformed fixture tree")
		}
		entryName := string(raw[:nul])
		raw = raw[nul+1:]
		if len(raw) < 20 {
			t.Fatal("truncated fixture tree")
		}
		entryOID := raw[:20]
		raw = raw[20:]
		out = append(out, mode...)
		out = append(out, ' ')
		out = append(out, entryName...)
		out = append(out, 0)
		if entryName == name {
			out = append(out, oidBytes...)
			replaced = true
		} else {
			out = append(out, entryOID...)
		}
	}
	if !replaced {
		t.Fatalf("tree entry %q not found", name)
	}
	return out
}

func TestReadPinnedDeclarationsAuthenticatesIntermediateTrees(t *testing.T) {
	t.Run("nested_extraction", func(t *testing.T) {
		_, lean, _ := nestedIndexFixture(t)
		decls, err := ReadPinnedDeclarations(t.Context(), lean)
		must(t, err)
		want := map[string]string{
			"alpha": "Mathlib.A",
			"beta":  "Mathlib.A.B",
			"gamma": "Mathlib.Sub.Deep.C",
		}
		for name, module := range want {
			found := false
			for _, hit := range decls.Hits {
				if hit.Name == name {
					if hit.Module != module {
						t.Fatalf("%s module = %s, want %s", name, hit.Module, module)
					}
					found = true
				}
			}
			if !found {
				t.Fatalf("missing nested declaration %s (%s) in %+v", name, module, decls.Hits)
			}
		}
	})
	t.Run("replace_ref_cannot_spoof_intermediate_tree", func(t *testing.T) {
		_, lean, _ := nestedIndexFixture(t)
		base, err := ReadPinnedDeclarations(t.Context(), lean)
		must(t, err)
		pkg := filepath.Join(lean, ".lake/packages/mathlib")
		env := fixtureGitEnv()
		orig := gitFixtureRun(t, pkg, env, "rev-parse", "HEAD")
		branch := gitFixtureRun(t, pkg, env, "rev-parse", "--abbrev-ref", "HEAD")
		origSubtree := gitFixtureRun(t, pkg, env, "rev-parse", "HEAD:Mathlib/Sub")
		gitFixtureRun(t, pkg, env, "checkout", "-q", "-b", "evil-subtree")
		writeTest(t, filepath.Join(pkg, "Mathlib/Sub/Deep/Spoof.lean"), []byte("theorem spoof_subtree : True := trivial\n"))
		commitGitFixture(t, pkg, "spoof subtree")
		evilSubtree := gitFixtureRun(t, pkg, env, "rev-parse", "HEAD:Mathlib/Sub")
		gitFixtureRun(t, pkg, env, "checkout", "-q", branch)
		if now := gitFixtureRun(t, pkg, env, "rev-parse", "HEAD"); now != orig {
			t.Fatalf("fixture head changed: %s != %s", now, orig)
		}
		gitFixtureRun(t, pkg, env, "replace", origSubtree, evilSubtree)
		if got := gitFixtureRun(t, pkg, env, "rev-parse", "refs/replace/"+origSubtree); got != evilSubtree {
			t.Fatalf("replace ref missing: %s", got)
		}
		decls, err := ReadPinnedDeclarations(t.Context(), lean)
		must(t, err)
		if decls.DeclarationsSHA256 != base.DeclarationsSHA256 || len(decls.Hits) != len(base.Hits) {
			t.Fatalf("intermediate replace object changed declarations: %+v vs %+v", decls, base)
		}
		for _, hit := range decls.Hits {
			if strings.Contains(hit.Name, "spoof") {
				t.Fatalf("intermediate replace object leaked spoof declaration: %+v", hit)
			}
		}
	})
	t.Run("tampered_intermediate_tree_object_cannot_spoof", func(t *testing.T) {
		_, lean, _ := nestedIndexFixture(t)
		pkg := filepath.Join(lean, ".lake/packages/mathlib")
		env := fixtureGitEnv()
		spoof := []byte("theorem spoof_tree : True := trivial\n")
		writeTest(t, filepath.Join(pkg, "Mathlib/A/B.lean"), spoof)
		gitFixtureRun(t, pkg, env, "add", "Mathlib/A/B.lean")
		spoofOID := gitFixtureRun(t, pkg, env, "hash-object", "Mathlib/A/B.lean")
		subtreeOID := gitFixtureRun(t, pkg, env, "rev-parse", "HEAD:Mathlib/A")
		rawTree := gitFixtureRaw(t, pkg, env, "cat-file", "tree", subtreeOID)
		tampered := replaceTreeBlobOID(t, rawTree, "B.lean", spoofOID)
		var compressed bytes.Buffer
		zw := zlib.NewWriter(&compressed)
		_, err := zw.Write([]byte(fmt.Sprintf("tree %d\x00", len(tampered))))
		must(t, err)
		_, err = zw.Write(tampered)
		must(t, err)
		must(t, zw.Close())
		objPath := filepath.Join(pkg, ".git/objects", subtreeOID[:2], subtreeOID[2:])
		must(t, os.MkdirAll(filepath.Dir(objPath), 0700))
		if err = os.Remove(objPath); err != nil && !errors.Is(err, os.ErrNotExist) {
			t.Fatal(err)
		}
		must(t, os.WriteFile(objPath, compressed.Bytes(), 0600))
		decls, err := ReadPinnedDeclarations(t.Context(), lean)
		if err == nil {
			t.Fatalf("tampered intermediate tree accepted: %+v", decls.Hits)
		}
		if !errors.Is(err, ErrInvalid) || !strings.Contains(err.Error(), "tree SHA-1 mismatch") {
			t.Fatalf("tampered intermediate tree wrong error: %v", err)
		}
		if strings.Contains(fmt.Sprint(decls.Hits), "spoof") {
			t.Fatalf("tampered intermediate tree leaked spoof declaration: %+v", decls.Hits)
		}
	})
}

func TestDeclarationsWithDocsExtraction(t *testing.T) {
	source := `
/-! Module doc comment /-- ignored module inner -/ -/
theorem moduleDoc (n : Nat) : n = n := rfl

/- Plain block comment
   /-- ignored inner doc -/
-/
theorem plainDoc (n : Nat) : n = n := rfl

/-- Single line doc with **bold** and §code§. -/
@[simp]
protected
theorem singleLine (n : Nat) : n = n := rfl

/-- Multi-line
  documentation /- nested -/ here
  with **markdown** and §ticks§ -/
@[simp
  (priority := 100)]
noncomputable
theorem multiLine (n : Nat) : n = n := rfl

/-- Doc that must not bleed past section -/
section
theorem afterSection (n : Nat) : n = n := rfl
end

/-- Doc that must not bleed past namespace -/
namespace Inner
theorem afterNamespace (n : Nat) : n = n := rfl
end Inner

/-- Doc that must not bleed past open -/
open Nat
theorem afterOpen (n : Nat) : n = n := rfl

/-- Doc with plain line comment safe -/
-- a line comment between doc and decl
theorem afterLineComment (n : Nat) : n = n := rfl
`
	source = strings.ReplaceAll(source, "§", "`")
	hits, docs := declarationsWithDocs("Mathlib.Test", []byte(source))
	if len(docs) != len(hits) {
		t.Fatalf("docstrings %d != hits %d", len(docs), len(hits))
	}
	got := map[string]string{}
	for i, hit := range hits {
		got[hit.Name] = docs[i]
	}
	want := map[string]string{
		"moduleDoc":            "",
		"plainDoc":             "",
		"singleLine":           "Single line doc with bold and code.",
		"multiLine":            "Multi-line documentation nested here with markdown and ticks",
		"afterSection":         "",
		"Inner.afterNamespace": "",
		"afterOpen":            "",
		"afterLineComment":     "Doc with plain line comment safe",
	}
	if len(got) != len(want) {
		t.Fatalf("extracted %d declarations %v", len(got), got)
	}
	for name, doc := range want {
		if got[name] != doc {
			t.Fatalf("docstring %q = %q, want %q", name, got[name], doc)
		}
	}
}

func TestDeclarationsWithDocsInlineAttributeBodyBrackets(t *testing.T) {
	source := `/-- Construct a list. -/
@[inline] def xs : List Nat := [
  1, 2]
theorem unrelated : True := trivial
`
	hits, docs := declarationsWithDocs("Mathlib.Test", []byte(source))
	if len(hits) != 2 || len(docs) != 2 {
		t.Fatalf("hits=%+v docs=%v", hits, docs)
	}
	wantHits := []LoogleHit{
		{Name: "xs", Module: "Mathlib.Test", Signature: "List Nat", Line: 2},
		{Name: "unrelated", Module: "Mathlib.Test", Signature: "True", Line: 4},
	}
	wantDocs := []string{"Construct a list.", ""}
	for i := range wantHits {
		if hits[i] != wantHits[i] || docs[i] != wantDocs[i] {
			t.Fatalf("hit[%d]=%+v doc=%q, want %+v doc=%q", i, hits[i], docs[i], wantHits[i], wantDocs[i])
		}
	}
	oldHits := declarations("Mathlib.Test", []byte(source))
	if len(oldHits) != len(wantHits) {
		t.Fatalf("declarations=%+v, want %+v", oldHits, wantHits)
	}
	for i := range wantHits {
		if oldHits[i] != wantHits[i] {
			t.Fatalf("declarations[%d]=%+v, want %+v", i, oldHits[i], wantHits[i])
		}
	}
}

func TestDeclarationsWithDocsMultilineAttributeClosingIntoDeclaration(t *testing.T) {
	source := `/-- Documentation for first. -/
@[inline,
  specialize] def first (n : Nat) : Nat := n
theorem second : True := trivial
`
	hits, docs := declarationsWithDocs("Mathlib.Test", []byte(source))
	if len(hits) != 2 || len(docs) != 2 {
		t.Fatalf("hits=%+v docs=%v", hits, docs)
	}
	wantHits := []LoogleHit{
		{Name: "first", Module: "Mathlib.Test", Signature: "( n : Nat ) → Nat", Line: 3},
		{Name: "second", Module: "Mathlib.Test", Signature: "True", Line: 4},
	}
	wantDocs := []string{"Documentation for first.", ""}
	for i := range wantHits {
		if hits[i] != wantHits[i] || docs[i] != wantDocs[i] {
			t.Fatalf("hit[%d]=%+v doc=%q, want %+v doc=%q", i, hits[i], docs[i], wantHits[i], wantDocs[i])
		}
	}
}

func TestDeclarationsWithDocsBridgesStandaloneModifiers(t *testing.T) {
	for _, line := range []string{"public", "nonrec", "public nonrec", "@[simp] public", "@[simp] nonrec"} {
		if !leanBridgeLine(line) {
			t.Fatalf("standalone modifier %q did not bridge", line)
		}
	}
	source := `/-- Public theorem docs -/
@[simp]
public
theorem publicTheorem (n : Nat) : n = n := rfl

/-- Nonrec definition docs -/
nonrec
def nonrecDef (n : Nat) : Nat := n

/-- Combined modifier docs -/
@[simp] nonrec
def combinedDef (n : Nat) : Nat := n
`
	hits, docs := declarationsWithDocs("Mathlib.Test", []byte(source))
	want := map[string]string{
		"publicTheorem": "Public theorem docs",
		"nonrecDef":     "Nonrec definition docs",
		"combinedDef":   "Combined modifier docs",
	}
	if len(hits) != len(want) || len(docs) != len(hits) {
		t.Fatalf("hits=%+v docs=%v", hits, docs)
	}
	got := map[string]string{}
	for i, hit := range hits {
		got[hit.Name] = docs[i]
	}
	for name, doc := range want {
		if got[name] != doc {
			t.Fatalf("docstring %q = %q, want %q (all=%v)", name, got[name], doc, got)
		}
	}
}

func TestDeclarationsWithDocsClearsOnUnrelatedCommand(t *testing.T) {
	source := `/-- Doc before namespace -/
namespace N
theorem undocumentedNamespace (n : Nat) : n = n := rfl
/-- Doc before end -/
end N
theorem undocumentedAfterEnd (n : Nat) : n = n := rfl
/-- Doc before section -/
section
theorem undocumentedSection (n : Nat) : n = n := rfl
end
/-- Doc before variable -/
variable (n : Nat)
theorem undocumentedVariable (n : Nat) : n = n := rfl
/-- Doc before open -/
open Nat
theorem undocumentedOpen (n : Nat) : n = n := rfl
/-- Doc for theorem after clear -/
theorem afterClear (n : Nat) : n = n := rfl
`
	hits, docs := declarationsWithDocs("Mathlib.Test", []byte(source))
	want := map[string]string{
		"N.undocumentedNamespace": "",
		"undocumentedAfterEnd":    "",
		"undocumentedSection":     "",
		"undocumentedVariable":    "",
		"undocumentedOpen":        "",
		"afterClear":              "Doc for theorem after clear",
	}
	if len(hits) != len(want) || len(docs) != len(hits) {
		t.Fatalf("hits=%+v docs=%v", hits, docs)
	}
	got := map[string]string{}
	for i, hit := range hits {
		got[hit.Name] = docs[i]
	}
	for name, doc := range want {
		if got[name] != doc {
			t.Fatalf("docstring %q = %q, want %q (all=%v)", name, got[name], doc, got)
		}
	}
}

func TestDeclarationsWithDocsTruncatesUTF8Safely(t *testing.T) {
	source := "/-- U" + strings.Repeat("界", 300) + " -/\ntheorem trunc (n : Nat) : n = n := rfl\n"
	hits, docs := declarationsWithDocs("Mathlib.Test", []byte(source))
	if len(hits) != 1 || len(docs) != 1 {
		t.Fatalf("hits=%+v docs=%v", hits, docs)
	}
	if len(docs[0]) > 512 || len(docs[0]) != 511 || !utf8.ValidString(docs[0]) {
		t.Fatalf("docstring len=%d valid=%v", len(docs[0]), utf8.ValidString(docs[0]))
	}
	if !strings.HasPrefix(docs[0], "U界") || strings.Contains(docs[0], "\uFFFD") {
		t.Fatalf("unexpected truncated docstring %q", docs[0])
	}
}

func TestSortCanonicalDeclarationsKeepsDocstringsPaired(t *testing.T) {
	hits := []LoogleHit{
		{Name: "delta", Module: "M.B", Signature: "D", Line: 9},
		{Name: "beta", Module: "M.A", Signature: "B", Line: 20},
		{Name: "alpha", Module: "M.A", Signature: "A", Line: 5},
		{Name: "gamma", Module: "M.A", Signature: "G", Line: 7},
	}
	docs := []string{"doc-delta", "doc-beta", "doc-alpha", "doc-gamma"}
	want := []LoogleHit{
		{Name: "alpha", Module: "M.A", Signature: "A", Line: 5},
		{Name: "gamma", Module: "M.A", Signature: "G", Line: 7},
		{Name: "beta", Module: "M.A", Signature: "B", Line: 20},
		{Name: "delta", Module: "M.B", Signature: "D", Line: 9},
	}
	firstBefore := hits[0].Name
	sortCanonicalDeclarations(hits, docs)
	if hits[0].Name == firstBefore {
		t.Fatalf("expected non-identity sorting permutation, got %+v", hits)
	}
	for i := range want {
		if hits[i] != want[i] {
			t.Fatalf("hit[%d]=%+v, want %+v", i, hits[i], want[i])
		}
		if docs[i] != "doc-"+want[i].Name {
			t.Fatalf("doc[%d]=%q paired with %+v, want %q", i, docs[i], hits[i], "doc-"+want[i].Name)
		}
	}
}

func TestReadPinnedDeclarationsPairsDocstrings(t *testing.T) {
	_, lean, _ := indexFixture(t)
	decls, err := ReadPinnedDeclarations(t.Context(), lean)
	must(t, err)
	if len(decls.Docstrings) != len(decls.Hits) {
		t.Fatalf("docstrings=%d hits=%d", len(decls.Docstrings), len(decls.Hits))
	}
	for i := 1; i < len(decls.Hits); i++ {
		if canonicalHitLess(decls.Hits[i], decls.Hits[i-1]) {
			t.Fatalf("hits not in canonical order at %d: %+v then %+v", i, decls.Hits[i-1], decls.Hits[i])
		}
	}
	found := false
	for i, hit := range decls.Hits {
		switch hit.Name {
		case "Example.identity":
			found = true
			if decls.Docstrings[i] != "Identity keeps a list unchanged with bold and code docs." {
				t.Fatalf("Example.identity docstring = %q", decls.Docstrings[i])
			}
		case "Example.result", "List.map":
			if decls.Docstrings[i] != "" {
				t.Fatalf("%s unexpectedly paired with docstring %q", hit.Name, decls.Docstrings[i])
			}
		}
	}
	if !found {
		t.Fatalf("missing Example.identity in %+v", decls.Hits)
	}
}

func TestReadPinnedDeclarationsReapsGitBatchOnCancel(t *testing.T) {
	_, lean, _ := indexFixture(t)
	realGit, err := exec.LookPath("git")
	must(t, err)
	wrapperDir := t.TempDir()
	pidFile := filepath.Join(t.TempDir(), "cat.pid")
	wrapper := filepath.Join(wrapperDir, "git")
	script := fmt.Sprintf("#!/bin/sh\ncase \" $* \" in\n  *\" cat-file --batch \"*)\n    echo \"$$\" > %q\n    exec /bin/sleep 300\n    ;;\nesac\nexec %q \"$@\"\n", pidFile, realGit)
	writeTest(t, wrapper, []byte(script))
	must(t, os.Chmod(wrapper, 0700))
	t.Setenv("PATH", wrapperDir+":"+os.Getenv("PATH"))
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	done := make(chan error, 1)
	go func() {
		_, err := ReadPinnedDeclarations(ctx, lean)
		done <- err
	}()
	var pid int
	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		data, readErr := os.ReadFile(pidFile)
		if readErr == nil && len(bytes.TrimSpace(data)) > 0 {
			pid, err = strconv.Atoi(strings.TrimSpace(string(data)))
			must(t, err)
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if pid == 0 {
		cancel()
		t.Fatal("cat-file child never started")
	}
	cancel()
	select {
	case err = <-done:
	case <-time.After(5 * time.Second):
		t.Fatal("ReadPinnedDeclarations did not return after cancellation")
	}
	if !errors.Is(err, context.Canceled) {
		t.Fatalf("cancellation error = %v", err)
	}
	deadline = time.Now().Add(2 * time.Second)
	for {
		err = syscall.Kill(pid, 0)
		if errors.Is(err, syscall.ESRCH) {
			break
		}
		if time.Now().After(deadline) {
			stat, _ := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
			t.Fatalf("cat-file child leaked pid %d state=%s kill=%v", pid, string(stat), err)
		}
		time.Sleep(10 * time.Millisecond)
	}
}
