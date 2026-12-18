//go:build host_lean

package proof

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/v6/verifier"
)

func TestHostVault(t *testing.T) {
	root, budget := t.TempDir(), testBudget(t, t.TempDir())
	c := testCandidate(t, root)
	for _, tc := range []struct{ name, src, want string }{
		{"wrong_true", "theorem fact : True := trivial", "STATEMENT_DRIFT"},
		// Lean 4.35 emits a fresh ._native.decide.ax_* axiom, not a static token.
		{"transitive_native", "theorem viaNative : 1 = 1 := by decide +native\ntheorem fact : 1 = 1 := viaNative", "UNAPPROVED_AXIOM"},
		{"verified", "theorem fact : 1 = 1 := rfl", ""},
		{"collision", "theorem fact : 1 = 1 := by rfl", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			writeTest(t, branchFile(root, c.BranchID, c.Slug), helperSource(tc.src))
			e, credit, err := HarvestVault(t.Context(), root, budget, c)
			if tc.want != "" {
				if err == nil || !strings.Contains(err.Error(), tc.want) || credit {
					t.Fatalf("want %s, got %v", tc.want, err)
				}
				return
			}
			if err != nil || !credit {
				t.Fatalf("missing verified credit: %v", err)
			}
			must(t, VendorVaultIntoBranch(root, "b02"))
			if digest(readTest(t, branchFile(root, "b02", e.Slug))) != e.SourceSHA256 {
				t.Fatal("vendor drift")
			}
		})
	}
}

func TestHostVaultMathHelpers(t *testing.T) {
	chal := filepath.Join(t.TempDir(), "Challenge.lean")
	challenge := []byte("import Mathlib.Data.Real.Basic\ndef target : Prop := ∀ x : ℝ, x + 0 = x\n")
	writeTest(t, chal, challenge)
	r := testkeys.Lean(t, chal, "target", "control")
	opts := verifier.Options{ChallengePath: chal, Clearance: r.Config, TargetDecl: r.TargetDecl, ProblemID: r.ProblemID, Track: r.Track, LeanRoot: os.Getenv("AR_V6_TEST_LEAN_ROOT")}
	for _, tc := range []struct{ name, statement, proof string }{
		{"Nat.add", "∀ n : Nat, n + 0 = n", "Nat.add_zero"},
		{"Mathlib.Real", "∀ x : ℝ, x + 0 = x", "fun x => add_zero x"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := t.TempDir()
			must(t, InitVault(root))
			c := VaultCandidate{BranchID: "b01", Slug: "base", Decl: "Solution.Vault.base.fact", Options: opts,
				ExpectedType: []byte("import Challenge\ndef V6Expected : Prop := " + tc.statement + "\n")}
			src := helperSource("theorem fact : " + tc.statement + " := " + tc.proof)
			rec, err := verifier.VerifyHelper(t.Context(), verifier.HelperOptions{Options: opts, Slug: c.Slug, Decl: c.Decl, Source: src, ExpectedType: c.ExpectedType})
			if err != nil || rec.Status != "verified" || !rec.ComparatorPass || !rec.LeancheckerPass || !rec.SandboxEnforced {
				t.Fatalf("VerifyHelper: %v: %+v", err, rec)
			}
			writeTest(t, branchFile(root, c.BranchID, c.Slug), src)
			e, credit, err := HarvestVault(t.Context(), root, testBudget(t, t.TempDir()), c)
			if err != nil || !credit || e.Decl != c.Decl || e.SourceSHA256 != digest(src) {
				t.Fatalf("HarvestVault: %v, credit=%t, entry=%+v", err, credit, e)
			}
			_, err = VerifyVault(root, digest(challenge))
			must(t, err)
		})
	}
}

func TestHostExpectedSourceWithOpenNamespace(t *testing.T) {
	root := t.TempDir()
	c := testCandidate(t, root)
	c.ExpectedType = append(c.ExpectedType, "namespace StillOpen\n"...)
	writeTest(t, branchFile(root, c.BranchID, c.Slug), helperSource("theorem fact : 1 = 1 := rfl"))
	_, credit, err := HarvestVault(t.Context(), root, testBudget(t, t.TempDir()), c)
	if err != nil || !credit {
		t.Fatalf("expected root marker despite open namespace: %v", err)
	}
}

func TestHostRejectStubLocalShadow(t *testing.T) {
	root, budget := t.TempDir(), testBudget(t, t.TempDir())
	c := testCandidate(t, root)
	c.ExpectedType = []byte("import Challenge\ndef Solution.Vault.base.P : Prop := False\ndef V6Expected : Prop := Solution.Vault.base.P\n")
	writeTest(t, branchFile(root, c.BranchID, c.Slug), helperSource("def P : Prop := True\ntheorem fact : P := trivial"))
	_, credit, err := HarvestVault(t.Context(), root, budget, c)
	if credit || err == nil || !strings.Contains(err.Error(), "STATEMENT_DRIFT") {
		t.Fatalf("stub shadow accepted or wrong diagnostic: %v", err)
	}
}

// This uses the installed toolchain, not a simulated stdout marker.
func TestHostHelperObligation(t *testing.T) {
	chal := filepath.Join(t.TempDir(), "Challenge.lean")
	if err := os.WriteFile(chal, []byte("def target : Prop := True\n"), 0600); err != nil {
		t.Fatal(err)
	}
	r := testkeys.Lean(t, chal, "target", "control")
	h := verifier.HelperOptions{Options: verifier.Options{ChallengePath: chal, Clearance: r.Config, TargetDecl: r.TargetDecl, ProblemID: r.ProblemID, Track: r.Track}, Slug: "base", Decl: "Solution.Vault.base.fact",
		ExpectedType: []byte("import Challenge\nuniverse u\ndef V6Expected : Prop := ∀ (α : Type u) (x : α), x = x\n")}
	for _, tc := range []struct{ name, src, code string }{
		{"alpha", "universe u\ntheorem fact (β : Type u) (y : β) : y = y := rfl", ""},
		{"wrong_type", "theorem fact : True := trivial", "STATEMENT_DRIFT"},
		{"level_drift", "universe v\ntheorem fact (β : Type v) (y : β) : y = y := rfl", "STATEMENT_DRIFT"},
		{"wrong_kind", "universe u\ndef fact (β : Type u) (y : β) : y = y := rfl", "STATEMENT_DRIFT"},
		{"other_origin", "universe u\ntheorem _root_.fact (β : Type u) (y : β) : y = y := rfl", "STATEMENT_DRIFT"},
		{"other_public_name", "theorem _root_.other : True := trivial\nuniverse u\ntheorem fact (β : Type u) (y : β) : y = y := rfl", "FORBIDDEN_CONSTRUCT"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			h.Source = []byte("import Challenge\nnamespace Solution.Vault.base\n" + tc.src + "\nend Solution.Vault.base\n")
			rec, err := verifier.VerifyHelper(t.Context(), h)
			if rec.FailureCode != tc.code || (err == nil) != (tc.code == "") || err == nil && (!rec.ComparatorPass || !rec.LeancheckerPass || !rec.SandboxEnforced || rec.ResolvedProofDecl != h.Decl) {
				t.Fatalf("%v: %+v", err, rec)
			}
		})
	}
}
