package paper

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"maps"
	"os"
	"path"
	"reflect"
	"slices"
	"strings"
	"testing"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
)

func proofHash(b []byte) string { return fmt.Sprintf("%x", sha256.Sum256(b)) }

func proofPut(t *testing.T, root *os.Root, name string, b []byte) {
	t.Helper()
	if err := root.MkdirAll(path.Dir(name), 0700); err != nil {
		t.Fatal(err)
	}
	if err := root.WriteFile(name, b, 0600); err != nil {
		t.Fatal(err)
	}
}

func putReceipt(t *testing.T, root *os.Root, r verifier.Receipt) string {
	t.Helper()
	// Match the v6 writer, not a re-marshalled canonical receipt.
	b, err := json.MarshalIndent(r, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	b = append(b, '\n')
	proofPut(t, root, auditFile, b)
	return proofHash(b)
}

func proofFixture(t *testing.T, challenge, target string, solutions map[string]string) (*os.Root, verifier.Receipt, string) {
	t.Helper()
	root, err := os.OpenRoot(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { root.Close() })
	proofPut(t, root, challengeFile, []byte(challenge))
	r := verifier.Receipt{SchemaVersion: "ar-v6.audit.v1", Status: "verified", ComparatorPass: true, LeancheckerPass: true,
		ChallengePath: "Challenge.lean", ChallengeSHA256: proofHash([]byte(challenge)), TargetDecl: target, ResolvedProofDecl: target, Axioms: []string{}}
	for _, name := range slices.Sorted(maps.Keys(solutions)) {
		b := []byte(solutions[name])
		proofPut(t, root, "04_proof/"+name, b)
		r.SolutionFiles = append(r.SolutionFiles, verifier.FileDigest{Path: name, SHA256: proofHash(b), LOC: bytes.Count(b, []byte{'\n'})})
	}
	return root, r, putReceipt(t, root, r)
}

func decl(t *testing.T, p ProofProfile, name string) LeanDecl {
	t.Helper()
	for _, d := range p.Declarations {
		if d.Name == name {
			return d
		}
	}
	t.Fatalf("missing declaration %s in %+v", name, p.Declarations)
	return LeanDecl{}
}

func goldenInventory(t *testing.T, p ProofProfile, want []LeanDecl) {
	t.Helper()
	if len(p.Declarations) != len(want) {
		t.Fatalf("got %d declarations, want %d: %+v", len(p.Declarations), len(want), p.Declarations)
	}
	for i, d := range want {
		if d.Dependencies == nil {
			d.Dependencies = []string{}
		}
		if d.RecursiveDependencies == nil {
			d.RecursiveDependencies = []string{}
		}
		if got := p.Declarations[i]; !reflect.DeepEqual(got, d) {
			t.Errorf("declaration %d:\n got %+v\nwant %+v", i, got, d)
		}
	}
}

const mainLean = "04_proof/Solution/Main.lean"
const simpleChallenge = "namespace Challenge\ndef goal : Prop := True\nend Challenge\n"

func TestSourcePreservingInventory(t *testing.T) {
	const source = `import Challenge
namespace Solution
/- fake theorem one : False := by omega
  /- end Solution -/ more -/
section Helpers
@[simp]
private lemma «aux. -- /-».{u} {α : Type u}
    : True := by
  exact True.intro -- decide

protected theorem ready : True := by
  exact «aux. -- /-» (α := Nat)

def literal : String := "ready -- /- theorem x := by omega \""
def char : Char := '-'

theorem target
    : Challenge.goal := by
  have h : True := by decide
  have hb : True := by bv_decide
  have hw : True := by native_decide
  have hsum : (0 : Nat) = 0 := by
    calc
      (0 : Nat) = 0 := by omega
  by_cases k : True
  · exact ready
  · exact h
end Helpers
end Solution
`
	root, r, hash := proofFixture(t, simpleChallenge, "Solution.target", map[string]string{"Solution/Main.lean": source})
	p, err := AnalyzeProof(root, r)
	if err != nil {
		t.Fatal(err)
	}
	if p.SchemaVersion != ProofProfileSchema || p.ModuleCount != 2 || p.TargetDecl != r.TargetDecl || p.AuditReceiptSHA256 != hash || p.ChallengeSHA256 != r.ChallengeSHA256 {
		t.Fatalf("wrong binding: %+v", p)
	}
	goldenInventory(t, p, []LeanDecl{
		{Name: "Challenge.goal", Kind: "def", Visibility: "public", File: challengeFile, LineStart: 2, LineEnd: 2, Signature: "def goal : Prop"},
		{Name: "Solution.char", Kind: "def", Visibility: "public", File: mainLean, LineStart: 15, LineEnd: 15, Signature: "def char : Char"},
		{Name: "Solution.literal", Kind: "def", Visibility: "public", File: mainLean, LineStart: 14, LineEnd: 14, Signature: "def literal : String"},
		{Name: "Solution.ready", Kind: "theorem", Visibility: "protected", File: mainLean, LineStart: 11, LineEnd: 12, Signature: "protected theorem ready : True", Dependencies: []string{"Solution.«aux. -- /-»"}, DepDepth: 1},
		{Name: "Solution.target", Kind: "theorem", Visibility: "public", File: mainLean, LineStart: 17, LineEnd: 27, Signature: "theorem target\n    : Challenge.goal", Dependencies: []string{"Challenge.goal", "Solution.ready"}, DepDepth: 2},
		{Name: "Solution.«aux. -- /-»", Kind: "lemma", Visibility: "private", File: mainLean, LineStart: 6, LineEnd: 9, Signature: "@[simp]\nprivate lemma «aux. -- /-».{u} {α : Type u}\n    : True"},
	})
	if want := (DeclarationCounts{Total: 6, Theorems: 2, Lemmas: 1, Definitions: 3, Private: 1, Protected: 1}); p.DeclarationCounts != want {
		t.Errorf("counts %+v, want %+v", p.DeclarationCounts, want)
	}
	if want := (DAGMetrics{NodeCount: 6, EdgeCount: 3, MaxDepDepth: 2, AvgBranchingFactor: 0.5, MaxBranchingFactor: 2, LeafLemmaCount: 1, TargetFanIn: 2}); p.DAGMetrics != want {
		t.Errorf("DAG %+v, want %+v", p.DAGMetrics, want)
	}
	if want := (TacticMetrics{TotalTacticSteps: 14, DecisionTacticSteps: 4, DecisionTacticRatio: 4.0 / 14, DecisionBreakdown: DecisionBreakdown{Decide: 1, Omega: 1, BVDecide: 1, NativeDecide: 1}, StructuredProofSteps: 10, CaseSplitCount: 1, CalcBlockCount: 1}); p.TacticMetrics != want {
		t.Errorf("tactics %+v, want %+v", p.TacticMetrics, want)
	}
	b, err := novelty.Canonical(p)
	if err != nil {
		t.Fatal(err)
	}
	var decoded ProofProfile
	if err := novelty.Decode(b, &decoded); err != nil || !reflect.DeepEqual(decoded, p) {
		t.Fatalf("profile round trip: %v", err)
	}
}

func TestSolutionOnlyMetrics(t *testing.T) {
	lemma := func(i int) []byte {
		return []byte(fmt.Sprintf(`lemma step%d (x%d : Nat) : True := by
  have h : True := by
    trivial
  have h' := h
  by_cases p : x%d = 0
  · exact h
  · have q := h'
    exact q
`, i, i, i))
	}
	files := map[string][]byte{"Challenge.lean": lemma(8), challengeFile: lemma(9), "README.md": lemma(10)}
	for i := range 4 {
		files[fmt.Sprintf("Solution/S%d.lean", i)] = lemma(i)
		want := SolutionMetrics{SolutionLOC: 8 * (i + 1), SolutionDeclCount: i + 1, CaseSplitCount: i + 1}
		if i >= 2 {
			want.RepetitionGroupCount = 1
		}
		if got := AnalyzeSolutionBytes(lemma(7), files); got != want {
			t.Errorf("count %d: %+v, want %+v", i+1, got, want)
		}
	}
	for _, name := range []string{"A", "B", "C"} {
		files["Solution/"+name+".lean"] = []byte("lemma " + name + " : True := by\n" + strings.Repeat("  -- have fake := by cases x\n", 7) + "  trivial")
	}
	if got := AnalyzeSolutionBytes(nil, files); got.RepetitionGroupCount != 1 || got.CaseSplitCount != 4 || got.SolutionDeclCount != 7 {
		t.Fatal(got)
	}
}

func TestSolutionFallbackAndIndex(t *testing.T) {
	files := map[string][]byte{
		"Solution/Main.lean":  []byte("import Solution.Facts\ntheorem goal : True := by\n  exact Facts.real\n"),
		"Solution/Facts.lean": []byte("namespace Facts\nlemma real : True := by trivial\nend Facts"),
	}
	decls, err := SolutionDeclarations(files)
	if err != nil || len(decls) != 2 || !slices.Equal(decls[1].Dependencies, []string{"Facts.real"}) {
		t.Fatal(decls, err)
	}
	files["Solution/Mixed.lean"] = []byte(`example : True := trivial
/- lemma fake : True := by cases h -/
private theorem aux : True := by
  by_cases h : True
  · trivial
  · contradiction
-- induction h
def name := "rcases h"
`)
	if got := AnalyzeSolutionBytes([]byte("invalid"), files); got != (SolutionMetrics{SolutionLOC: 14, SolutionDeclCount: 4, CaseSplitCount: 1}) {
		t.Fatal(got)
	}
	if _, err := SolutionDeclarations(files); err == nil {
		t.Fatal("routing fallback used for an authoritative dependency check")
	}
}

func TestSolutionDeclarationsModulePrivateNames(t *testing.T) {
	files := map[string][]byte{
		"Solution/A.lean":    []byte("namespace S\nprivate lemma aux : True := trivial\nlemma first : True := aux\n"),
		"Solution/B.lean":    []byte("import Solution.A\nnamespace S\nprivate lemma aux : True := first\nlemma second : True := aux\n"),
		"Solution/Main.lean": []byte("import Solution.B\ntheorem goal : True := S.second\n"),
	}
	decls, err := SolutionDeclarations(files)
	if err != nil || len(decls) != 5 {
		t.Fatal(decls, err)
	}
	byKey := map[string]LeanDecl{}
	for _, d := range decls {
		byKey[d.SolutionKey()] = d
	}
	for name, file := range map[string]string{"S.first": "Solution/A.lean", "S.second": "Solution/B.lean"} {
		deps := byKey[name].Dependencies
		if len(deps) != 1 || byKey[deps[0]].File != file || byKey[deps[0]].Name != "S.aux" {
			t.Fatalf("%s resolved the wrong private helper: %+v", name, decls)
		}
	}
	files["Solution/Main.lean"] = []byte("import Solution.B\ntheorem goal : True := S.aux\n")
	decls, err = SolutionDeclarations(files)
	if err != nil {
		t.Fatal(err)
	}
	for _, d := range decls {
		if d.Name == "goal" && len(d.Dependencies) != 0 {
			t.Fatal("private helper leaked across import", d)
		}
	}
	for _, file := range []string{"Solution/../A.lean", "Solution/A.txt", "Solution//A.lean"} {
		if _, err := SolutionDeclarations(map[string][]byte{file: files["Solution/A.lean"]}); err == nil {
			t.Fatal("accepted invalid module", file)
		}
	}
	files["Solution/Main.lean"] = files["Solution/A.lean"]
	if _, err := SolutionDeclarations(files); err == nil {
		t.Fatal("accepted duplicate public declaration")
	}
}

func TestBSUT1PrivateHelpers(t *testing.T) {
	// noiseFloor and transitionRatio are verbatim BSU T-1 proofs. Only the
	// challenge and final wrapper are narrowed to the transition-ratio claim.
	read := func(name string) string {
		b, err := os.ReadFile("testdata/bsu_t1/" + name)
		if err != nil {
			t.Fatal(err)
		}
		return string(b)
	}
	root, r, _ := proofFixture(t, read("Challenge.lean"), "Solution.transitionGoal", map[string]string{"Solution/Main.lean": read("Solution/Main.lean")})
	p, err := AnalyzeProof(root, r)
	if err != nil {
		t.Fatal(err)
	}
	goldenInventory(t, p, []LeanDecl{
		{Name: "Challenge.transitionGoal", Kind: "def", Visibility: "public", File: challengeFile, LineStart: 13, LineEnd: 14, Signature: "def transitionGoal : Prop", Dependencies: []string{"Challenge.vADR", "Challenge.vNoisyOpt"}, DepDepth: 2},
		{Name: "Challenge.vADR", Kind: "def", Visibility: "public", File: challengeFile, LineStart: 10, LineEnd: 11, Signature: "def vADR (ρ δ U : ℝ) : ℝ"},
		{Name: "Challenge.vNoisyOpt", Kind: "def", Visibility: "public", File: challengeFile, LineStart: 8, LineEnd: 8, Signature: "def vNoisyOpt (ρ δ U : ℝ) : ℝ", Dependencies: []string{"Challenge.vVertex"}, DepDepth: 1},
		{Name: "Challenge.vVertex", Kind: "def", Visibility: "public", File: challengeFile, LineStart: 6, LineEnd: 6, Signature: "def vVertex (ρ U : ℝ) : ℝ"},
		{Name: "Solution.noiseFloor", Kind: "theorem", Visibility: "private", File: mainLean, LineStart: 11, LineEnd: 14, Signature: "private theorem noiseFloor (hδ : 0 < δ) (hd : δ < ρ) (hcap : ρ - δ ≤ U) :\n    vNoisyOpt ρ δ U = δ", Dependencies: []string{"Challenge.vNoisyOpt", "Challenge.vVertex"}, DepDepth: 2},
		{Name: "Solution.transitionGoal", Kind: "theorem", Visibility: "public", File: mainLean, LineStart: 24, LineEnd: 26, Signature: "theorem transitionGoal : Challenge.transitionGoal", Dependencies: []string{"Challenge.transitionGoal", "Solution.transitionRatio"}, DepDepth: 4},
		{Name: "Solution.transitionRatio", Kind: "theorem", Visibility: "private", File: mainLean, LineStart: 16, LineEnd: 22, Signature: "private theorem transitionRatio (hρ : 0 < ρ) (hδ : 0 < δ) (hd : δ < ρ) :\n    vADR ρ δ (ρ - δ) / vNoisyOpt ρ δ (ρ - δ) = (3 * ρ - δ) / (ρ + δ)", Dependencies: []string{"Challenge.vADR", "Challenge.vNoisyOpt", "Solution.noiseFloor"}, DepDepth: 3},
	})
	if want := (DAGMetrics{NodeCount: 7, EdgeCount: 10, MaxDepDepth: 4, AvgBranchingFactor: 10.0 / 7, MaxBranchingFactor: 3, TargetFanIn: 2}); p.DAGMetrics != want {
		t.Errorf("DAG %+v, want %+v", p.DAGMetrics, want)
	}
	if want := (TacticMetrics{TotalTacticSteps: 11, AlgebraicTacticSteps: 4, StructuredProofSteps: 5}); p.TacticMetrics != want {
		t.Errorf("tactics %+v, want %+v", p.TacticMetrics, want)
	}
	if p.DeclarationCounts != (DeclarationCounts{Total: 7, Theorems: 3, Definitions: 4, Private: 2}) {
		t.Errorf("counts: %+v", p.DeclarationCounts)
	}
}

func TestLocalShadowing(t *testing.T) {
	for _, tc := range []struct {
		name, src  string
		usesGlobal bool
	}{
		{"parameter", "theorem test (h : True) : True := h", false},
		{"binder type", "theorem test (h : h = h) : True := by trivial", true},
		{"lambda", "def test := fun h => h", false},
		{"lambda tactic body", "theorem test : True → True := fun h => by\n  exact h", false},
		{"lambda within have", "theorem test : True := by\n  have id : True → True := fun h => by\n    exact h\n  exact h", true},
		{"universe parameter", "def test.{h} := Type h", false},
		{"universe application", "def test := id.{h}", false},
		{"named argument", "def test := f (h := True.intro)", false},
		{"typed lambda", "def test := fun (h : True) => h", false},
		{"forall", "def test := forall h : Nat, h = h", false},
		{"universal", "def test := ∀ (h : Nat), ∃ y, y = h", false},
		{"exists", "def test := exists h : Nat, h = h", false},
		{"existential", "def test := ∃ h : Nat, h = h", false},
		{"let", "theorem test : True := by\n  let h := True.intro\n  exact h", false},
		{"have", "theorem test : True := by\n  have h : True := by\n    trivial\n  exact h", false},
		{"intro", "theorem test : True → True := by intro h; exact h", false},
		{"obtain", "theorem test (p : True ∧ True) : True := by\n  obtain ⟨h, _⟩ := p\n  exact h", false},
		{"rcases", "theorem test (p : True ∧ True) : True := by\n  rcases p with ⟨h, _⟩\n  exact h", false},
		{"qualified", "theorem test (h : True) : True := S.h", true},
		{"let value", "theorem test : True := by let h := h; exact h", true},
		{"let term", "def test := let h := True.intro; h", false},
		{"inline have", "theorem test : True := by have h := True.intro; exact h", false},
		{"nested have", "theorem test : True := by\n  have other : True := by\n    have h := True.intro\n    exact h\n  exact h", true},
		{"inline nested intro", "theorem test : True := by\n  have a : True → True := by intro h; exact h\n  exact h", true},
		{"inline nested let", "theorem test : True := by\n  have a := by let h := True.intro; exact h\n  exact h", true},
		{"inline continuation", "theorem test : True → True := by intro h\n  exact h", false},
		{"dedented multiline parens", "theorem test : True := by\n  let h := (\n True.intro)\n  exact h", false},
		{"dedented closing paren", "theorem test : True := by\n  have h := (\n    True.intro\n)\n  exact h", false},
		{"have value", "theorem test : True := by have h := h; exact h", true},
		{"after lambda", "theorem test : True := (fun h => h) h", true},
		{"after forall", "theorem test : (∀ h : Nat, h = h) → True := by intro _; exact h", true},
		{"other branch", "theorem test : (True → True) ∧ True := by\n  constructor\n  · intro h\n    exact h\n  · exact h", true},
		{"projection", "def test (h : True ∧ True) := h.left", false},
		{"section variable", "section\nvariable (h : True)\ntheorem test : True := h\nend", false},
		{"restored scope", "section\nvariable (h : True)\nend\ntheorem test : True := h", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := "namespace S\nlemma h : True := True.intro\n" + tc.src + "\nend S\n"
			root, r, _ := proofFixture(t, simpleChallenge, "S.test", map[string]string{"Solution/Main.lean": src})
			p, err := AnalyzeProof(root, r)
			if err != nil {
				t.Fatal(err)
			}
			got := decl(t, p, "S.test").Dependencies
			if slices.Contains(got, "S.h") != tc.usesGlobal {
				t.Fatalf("%s: dependencies %v", tc.src, got)
			}
		})
	}
}

func TestImportsOpenMutualAndShortAlias(t *testing.T) {
	const helper = `namespace Helpers
lemma base : True := by trivial
protected lemma protectedName : True := base
private lemma privateName : True := base
end Helpers
`
	const main = `import Challenge
import Solution.Helper
namespace Solution.Main
section Local
open Helpers
lemma opened : True := base
lemma noProtected : True := protectedName
end Local
lemma closed : True := base
lemma noPrivate : True := Helpers.privateName
open Helpers (base) in
lemma one : True := base
lemma two : True := base
mutual
  def forward : True := later
  def later : True := opened
end
mutual
  def a : Nat → Nat
    | 0 => 0
    | n + 1 => b n
  def b : Nat → Nat
    | 0 => 0
    | n + 1 => a n
end
theorem goal : True := by
  have _ := Helpers.protectedName
  exact forward
end Solution.Main
`
	root, r, _ := proofFixture(t, simpleChallenge, "Solution.Main.goal", map[string]string{"Solution/Helper.lean": helper, "Solution/Main.lean": main})
	r.TargetDecl = "goal"
	r.ChallengePath = challengeFile
	slices.Reverse(r.SolutionFiles)
	putReceipt(t, root, r)
	p, err := AnalyzeProof(root, r)
	if err != nil {
		t.Fatal(err)
	}
	if p.ModuleCount != 3 || p.DAGMetrics.TargetFanIn != 2 || p.DAGMetrics.MaxDepDepth != 4 {
		t.Errorf("unexpected graph: %+v", p)
	}
	for name, want := range map[string][]string{
		"opened": {"Helpers.base"}, "noProtected": {}, "closed": {}, "noPrivate": {}, "one": {"Helpers.base"}, "two": {},
		"forward": {"Solution.Main.later"}, "later": {"Solution.Main.opened"}, "a": {}, "b": {}, "goal": {"Helpers.protectedName", "Solution.Main.forward"},
	} {
		d := decl(t, p, "Solution.Main."+name)
		if !slices.Equal(d.Dependencies, want) {
			t.Errorf("%s: %v, want %v", name, d.Dependencies, want)
		}
	}
	if got := decl(t, p, "Solution.Main.a").RecursiveDependencies; !slices.Equal(got, []string{"Solution.Main.b"}) {
		t.Errorf("lost recursive reference: %v", got)
	}
}

func TestLeanLexerLiteralsAndPositions(t *testing.T) {
	const src = "-- skip\n/- /- nested -/\n-/ @[attr [x]] Foo.«a.--».z.{u} \"/-\" 'λ' '\\'' r#\" -- \"#\nnext"
	ts, err := lexLean(src)
	if err != nil {
		t.Fatal(err)
	}
	var ids []string
	for _, tok := range ts {
		if tok.ident {
			ids = append(ids, tok.text)
		}
		if tok.text != src[tok.start:tok.end] || tok.line != 1+strings.Count(src[:tok.start], "\n") {
			t.Errorf("position: %+v", tok)
		}
	}
	if !slices.Equal(ids, []string{"attr", "x", "Foo.«a.--».z", "u", "next"}) {
		t.Fatalf("identifiers: %q", ids)
	}
}

func TestTacticPositionsNotWords(t *testing.T) {
	const src = `def marker := "by decide; exact native_decide"
def plain := decide True
theorem goal : True ∧ True := by
  constructor <;> (first | exact (by omega) | decide)
`
	root, r, _ := proofFixture(t, simpleChallenge, "goal", map[string]string{"Solution/Main.lean": src})
	p, err := AnalyzeProof(root, r)
	if err != nil {
		t.Fatal(err)
	}
	if got := p.TacticMetrics; got.TotalTacticSteps != 5 || got.DecisionTacticSteps != 2 || got.DecisionTacticRatio != 0.4 || got.DecisionBreakdown != (DecisionBreakdown{Omega: 1, Decide: 1}) {
		t.Errorf("unexpected tactic counts %+v", got)
	}
}

func TestTacticLayoutInWrappedHaveAndAbsoluteValues(t *testing.T) {
	const src = `set_option maxHeartbeats 400000 in
theorem goal (x : ℝ) (p : True ∨ True) : True := by
  have bound : |x| = |x| := by rfl
  have wrapped : ∀ y : ℝ,
      |y| = |y| := by
    intro y
    by_cases hy : y = 0
    · rfl
    · rfl
  rcases p with h | h
  · exact h
  · exact h
`
	root, r, _ := proofFixture(t, simpleChallenge, "goal", map[string]string{"Solution/Main.lean": src})
	p, err := AnalyzeProof(root, r)
	if err != nil {
		t.Fatal(err)
	}
	want := TacticMetrics{TotalTacticSteps: 10, StructuredProofSteps: 7, CaseSplitCount: 2}
	if p.TacticMetrics != want {
		t.Errorf("tactics %+v, want %+v", p.TacticMetrics, want)
	}
}

func TestEquationProofTactics(t *testing.T) {
	for _, kind := range []string{"lemma", "theorem"} {
		sig := kind + " goal (N : ℕ) :\n    ∀ k ≤ N, k ≤ N"
		src := sig + `
  | 0, _ => by simp
  | k + 1, hk => by
    have h := hk
    exact h
`
		root, r, _ := proofFixture(t, simpleChallenge, "goal", map[string]string{"Solution/Main.lean": src})
		p, err := AnalyzeProof(root, r)
		if err != nil {
			t.Fatal(err)
		}
		if d := decl(t, p, "goal"); d.Signature != sig || d.LineEnd != 6 {
			t.Errorf("%s: wrong equation boundary: %+v", kind, d)
		}
		if want := (TacticMetrics{TotalTacticSteps: 3, StructuredProofSteps: 2}); p.TacticMetrics != want {
			t.Errorf("%s: tactics %+v, want %+v", kind, p.TacticMetrics, want)
		}
	}
}

func TestEquationAndAbsoluteValueBoundaries(t *testing.T) {
	check := func(sig, body string) {
		t.Helper()
		decls, err := SolutionDeclarations(map[string][]byte{"Solution/Main.lean": []byte(sig + body)})
		if err != nil || len(decls) != 1 || decls[0].Signature != sig {
			t.Errorf("%q: got %+v, %v", sig+body, decls, err)
		}
	}
	for _, kind := range []string{"theorem", "lemma", "def"} {
		for _, wrap := range []string{" ", "\n    "} {
			sig := kind + " bound (x : ℝ) (h : |x| ≤ 1) :" + wrap + "|x| ≤ 1"
			check(sig, " := by exact h")
			check(sig+" → ∀ n : ℕ, n = n", "\n  | _, 0 => rfl\n  | _, k + 1 => rfl")
		}
	}
	check("lemma reflNat : ∀ n : ℕ, n = n", "\n  | 0 | 1 => rfl\n  | _ => rfl")
	check("theorem absRefl (x : ℝ) : ∀ _ : ℕ, |x| = |x|", "\n  | 0 => rfl\n  | _ => rfl")
	check("theorem absBound (x : ℝ) : ∀ _ : ℕ, |x| ≤ |x| + 1", "\n  | _ => by linarith")
	check("theorem absLower (x : ℝ) : ∀ _ : ℕ, 0 ≤ |x| - 1", "\n  | _ => by linarith")
	check("theorem absInv (x : ℝ) : ∀ _ : ℕ, 0 ≤ |x|⁻¹", "\n  | _ => by positivity")
	check("theorem absPred (x y : ℝ) : ∀ _ : ℕ, P |x| y", "\n  | _ => by trivial")
	check("theorem absIf (x : ℝ) : ∀ _ : ℕ, if P |x| then True else True", "\n  | _ => by trivial")
	for _, expr := range []string{" | x | y", "\n    | x | y", "\n  |x| y"} {
		check("theorem spaced (x y : ℝ) : ∀ _ : ℕ, P"+expr, "\n  | _ => by trivial")
	}
	for _, expr := range []string{"|x| + 1", "|x| - 1", "|x|⁻¹", "|x| ⊔ x"} {
		check("def absFn (x : ℝ) : ℕ → ℝ", "\n  | 0 => "+expr+"\n  | _ => |x|")
	}
	check("def alternatives : ℤ → ℕ", "\n  |0\n  | -1 => 1\n  | _ => 0")
	check("def unpack : List (Option ℕ) → ℕ", "\n  | .some n :: _ => n\n  | _ => 0")
	check("def pair : Char × String → Bool", "\n  | ('|', \"=>\") => true\n  | _ => false")
	check("def literals : Char → String → Bool", "\n  | '|', \"=>\" => true\n  | _, _ => false")
	check("instance inst : ∀ n : ℕ, Inhabited (Fin (n + 1))", "\n  | _ => ⟨0⟩")
	check("inductive Choice", "\n  | left\n  | right")
}

func TestInvalidLeanFailsClosed(t *testing.T) {
	for _, src := range []string{
		"/- missing -/ /-", "def bad (x : Nat] := x", "theorem bad {x : True : True := x", "@[simp lemma broken : True := by trivial",
		"theorem : True := by trivial", "theorem broken : True", "theorem broken True := by trivial", "theorem broken : := by trivial",
		"lemma broken : True := by", "def f :=", "def f (x :) := x", "def f (: Nat) := x", "def f.{,u} := 1", "def f.{ } := 1",
		"def f := \"unterminated", "def f := 'x", "def «bad := 0", "private", "private protected lemma bad : True := by trivial",
		"@[simp]", "namespace", "end", "section S\nend T", "mutual\ndef a := 1", "open", "open Foo in", "bad_command whatever",
		"def a := 1\nnot_a_declaration a", "def a := 1\n  axiom rogue : False", "syntax \"fake\" : command", "axiom rogue : False",
		"example : True := by trivial", "\xff",
		"theorem foo : ∀ n, P n | 0 =>", "lemma foo : ∀ n, P n | 0 => rfl | _ =>",
		"lemma foo : ∀ n, P n | 0 =>\n  | _ => rfl", "theorem foo : by simp",
		"theorem foo : True where trivial", "lemma foo : ∀ n, P n | => rfl",
		"lemma foo : ∀ n : ℕ, n = n\n  | 0 => by\n  | _ => rfl",
		"def f : ℕ → ℕ | n - 1 => n", "def f : ℕ → ℕ | n ⁻¹ => n", "def f : ℕ → ℕ | if p then x else y => x",
	} {
		if _, err := parseLean(mainLean, src); err == nil {
			t.Errorf("accepted %q", src)
		}
	}
}

func TestProofSourceLimits(t *testing.T) {
	const src = "theorem goal : True := by trivial"
	root, r, _ := proofFixture(t, simpleChallenge, "goal", map[string]string{"Solution/Main.lean": src})
	for _, path := range []string{"/", "/" + mainLean, "./" + mainLean, "04_proof/../" + mainLean} {
		if _, err := readProofFile(root, path, maxModuleBytes); err == nil {
			t.Errorf("accepted invalid path %q", path)
		}
	}
	// Exercise the same cumulative limit at a small boundary without a 64 MiB fixture.
	for _, delta := range []int64{-1, 0} {
		s := proofSources{root: root, modules: map[string]*leanModule{}, remaining: int64(len(simpleChallenge)+len(src)) + delta}
		if err := s.addModule(challengeFile, "Challenge", r.ChallengeSHA256); err != nil {
			t.Fatal(err)
		}
		err := s.addModule(mainLean, "Solution.Main", r.SolutionFiles[0].SHA256)
		if delta == 0 && (err != nil || s.remaining != 0) || delta < 0 && (err == nil || len(s.modules) != 1) {
			t.Errorf("byte budget delta %d: %d bytes remaining, %d modules, err=%v", delta, s.remaining, len(s.modules), err)
		}
	}
}

func TestProofFileCount(t *testing.T) {
	// The challenge and all solution modules share a 256-file allowance.
	solutions := map[string]string{"Solution/Main.lean": "theorem goal : True := by trivial"}
	for i := 0; i < 254; i++ {
		solutions[fmt.Sprintf("Solution/Helper%d.lean", i)] = "-- helper"
	}
	root, r, _ := proofFixture(t, simpleChallenge, "goal", solutions)
	if p, err := AnalyzeProof(root, r); err != nil || p.ModuleCount != 256 {
		t.Fatalf("at file limit: %d modules, %v", p.ModuleCount, err)
	}
	extra := verifier.FileDigest{Path: "Solution/Extra.lean", SHA256: proofHash([]byte("-- extra"))}
	proofPut(t, root, "04_proof/"+extra.Path, []byte("-- extra"))
	r.SolutionFiles = append(r.SolutionFiles, extra)
	putReceipt(t, root, r)
	if _, err := AnalyzeProof(root, r); err == nil {
		t.Fatal("accepted more than 256 Lean files")
	}
}

func TestProofBindingsFailClosed(t *testing.T) {
	const source = "theorem goal : True := by trivial\n"
	for name, mutate := range map[string]func(*os.Root, *verifier.Receipt){
		"challenge": func(root *os.Root, r *verifier.Receipt) { proofPut(t, root, challengeFile, []byte("def changed := 1")) },
		"solution":  func(root *os.Root, r *verifier.Receipt) { proofPut(t, root, mainLean, []byte(source+"-- changed")) },
		"helper": func(root *os.Root, r *verifier.Receipt) {
			proofPut(t, root, "04_proof/Solution/Helper.lean", []byte("def x := 1"))
		},
		"receipt": func(root *os.Root, r *verifier.Receipt) { r.ElapsedMS++ },
		"missing receipt": func(root *os.Root, r *verifier.Receipt) {
			if err := root.Remove(auditFile); err != nil {
				t.Fatal(err)
			}
		},
		"invalid receipt":    func(root *os.Root, r *verifier.Receipt) { proofPut(t, root, auditFile, []byte("{}")) },
		"unverified":         func(root *os.Root, r *verifier.Receipt) { r.Status = "rejected"; putReceipt(t, root, *r) },
		"failed comparator":  func(root *os.Root, r *verifier.Receipt) { r.ComparatorPass = false; putReceipt(t, root, *r) },
		"failed leanchecker": func(root *os.Root, r *verifier.Receipt) { r.LeancheckerPass = false; putReceipt(t, root, *r) },
		"sorry":              func(root *os.Root, r *verifier.Receipt) { r.SorryCount = 1; putReceipt(t, root, *r) },
		"empty helper": func(root *os.Root, r *verifier.Receipt) {
			f := &r.SolutionFiles[0]
			proofPut(t, root, "04_proof/"+f.Path, nil)
			f.SHA256, f.LOC = proofHash(nil), 0
			putReceipt(t, root, *r)
		},
		"hardlink": func(root *os.Root, r *verifier.Receipt) {
			if err := root.Link(mainLean, mainLean+".copy"); err != nil {
				t.Fatal(err)
			}
		},
		"directory symlink": func(root *os.Root, r *verifier.Receipt) {
			if err := root.Rename("04_proof/Solution", "04_proof/Original"); err != nil {
				t.Fatal(err)
			}
			if err := root.Symlink("Original", "04_proof/Solution"); err != nil {
				t.Fatal(err)
			}
		},
		"path escape": func(root *os.Root, r *verifier.Receipt) {
			r.SolutionFiles[0].Path = "Solution/../../Main.lean"
			putReceipt(t, root, *r)
		},
		"outside Solution": func(root *os.Root, r *verifier.Receipt) {
			r.SolutionFiles[0].Path = "Other.lean"
			putReceipt(t, root, *r)
		},
		"duplicate module": func(root *os.Root, r *verifier.Receipt) {
			r.SolutionFiles = append(r.SolutionFiles, r.SolutionFiles[0])
			putReceipt(t, root, *r)
		},
		"target": func(root *os.Root, r *verifier.Receipt) {
			r.ResolvedProofDecl = "Challenge.goal"
			putReceipt(t, root, *r)
		},
		"symlink": func(root *os.Root, r *verifier.Receipt) {
			if err := root.Rename(mainLean, mainLean+".orig"); err != nil {
				t.Fatal(err)
			}
			if err := root.Symlink("Main.lean.orig", mainLean); err != nil {
				t.Fatal(err)
			}
		},
	} {
		t.Run(name, func(t *testing.T) {
			root, r, _ := proofFixture(t, simpleChallenge, "goal", map[string]string{"Solution/Main.lean": source, "Solution/Helper.lean": "def y := 1"})
			mutate(root, &r)
			if p, err := AnalyzeProof(root, r); err == nil || len(p.Declarations) > 0 {
				t.Errorf("accepted corrupt %s: %+v %v", name, p, err)
			}
		})
	}
}
