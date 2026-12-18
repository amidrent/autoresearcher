package proof

import (
	"bytes"
	"context"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"

	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/v6/verifier"
)

const testChallenge = "def target : Prop := True\n"

func testCandidate(t *testing.T, root string) VaultCandidate {
	t.Helper()
	must(t, InitVault(root))
	chal := filepath.Join(root, "01_intake", "Challenge.lean")
	writeTest(t, chal, []byte(testChallenge))
	r := testkeys.Lean(t, chal, "target", "control")
	return VaultCandidate{BranchID: "b01", Slug: "base", Decl: "Solution.Vault.base.fact", ExpectedType: []byte("import Challenge\ndef V6Expected : Prop := 1 = 1\n"),
		Options: verifier.Options{ChallengePath: chal, Clearance: r.Config, TargetDecl: r.TargetDecl, Track: r.Track, ProblemID: r.ProblemID}}
}
func branchFile(root, branch, slug string) string {
	return filepath.Join(root, proofDir, ".branches", branch, "Solution/Vault", slug+".lean")
}
func helperSource(body string) []byte {
	return []byte("import Challenge\nnamespace Solution.Vault.base\n" + body + "\nend Solution.Vault.base\n")
}
func mockHelper(_ context.Context, h verifier.HelperOptions) (verifier.Receipt, error) {
	return verifier.Receipt{SchemaVersion: "ar-v6.helper-audit.v1", Status: "verified", ComparatorPass: true, LeancheckerPass: true, SandboxEnforced: true, SandboxBackend: "bwrap-unshare-net", ChallengeSHA256: digest([]byte(testChallenge)), TargetDecl: h.Decl, ResolvedProofDecl: h.Decl, ResolvedGoalDecl: "V6Expected", SolutionFiles: []verifier.FileDigest{{Path: "Solution/Vault/" + h.Slug + ".lean", SHA256: digest(h.Source)}}}, nil
}

func TestRewriteNamespacePreservesIdentifierBoundaries(t *testing.T) {
	const refs = "Solution.Vault.base'.fact Solution.Vault.baseα.fact Solution.Vault.base_1.fact"
	src := "namespace Solution.Vault.base\n#check Solution.Vault.base.fact\n#check " + refs + "\nend Solution.Vault.base"
	want := "namespace Solution.Vault.base_12345678\n#check Solution.Vault.base_12345678.fact\n#check " + refs + "\nend Solution.Vault.base_12345678"
	got, err := rewriteNamespace([]byte(src), "base", "base_12345678")
	must(t, err)
	if string(got) != want {
		t.Fatalf("unexpected namespace rewrite: %q", got)
	}
}

func TestVaultCreditCollisionAndVendoring(t *testing.T) {
	root, b := t.TempDir(), testBudget(t, t.TempDir())
	c := testCandidate(t, root)
	src := helperSource("theorem fact : 1 = 1 := rfl")
	writeTest(t, branchFile(root, c.BranchID, c.Slug), src)
	calls := 0
	check := func(ctx context.Context, h verifier.HelperOptions) (verifier.Receipt, error) {
		calls++
		if _, err := b.try([]int{2}); !errors.Is(err, syscall.EWOULDBLOCK) {
			t.Fatal("verification outside slot 2", err)
		}
		if !strings.Contains(string(h.Source), "namespace Solution.Vault."+h.Slug+"\n") || !strings.Contains(string(h.Source), "end Solution.Vault."+h.Slug+"\n") || h.Decl != "Solution.Vault."+h.Slug+".fact" || !bytes.Equal(h.ExpectedType, c.ExpectedType) {
			t.Fatal("verification preceded namespace allocation")
		}
		return mockHelper(ctx, h)
	}
	first, credit, err := harvest(t.Context(), root, b, c, check)
	must(t, err)
	if !credit || first.Slug != "base" {
		t.Fatal(first)
	}
	c.BranchID = "b02"
	writeTest(t, branchFile(root, c.BranchID, c.Slug), src)
	prior, credit, err := harvest(t.Context(), root, b, c, check)
	must(t, err)
	if credit || first != prior || calls != 1 {
		t.Fatal("duplicate credit")
	}
	src2 := helperSource("theorem fact : 1 = 1 := by rfl")
	writeTest(t, branchFile(root, c.BranchID, c.Slug), src2)
	second, credit, err := harvest(t.Context(), root, b, c, check)
	must(t, err)
	if !credit || second.Slug != "base_"+digest(src2)[:8] || calls != 2 {
		t.Fatal("collision allocation", second)
	}
	idx, err := VerifyVault(root, digest([]byte(testChallenge)))
	must(t, err)
	if len(idx.Entries) != 2 {
		t.Fatal(idx)
	}
	if _, err := VerifyVault(root, digest(nil)); err == nil {
		t.Fatal("cross-challenge receipt")
	}
	must(t, VendorVaultIntoBranch(root, "b03"))
	must(t, VendorVaultIntoBranch(root, "b03"))
	for _, e := range idx.Entries {
		path := filepath.Join(root, proofDir, vaultDir, e.Slug+".lean")
		st, err := os.Stat(path)
		must(t, err)
		copyPath := branchFile(root, "b03", e.Slug)
		vendored, err := os.Stat(copyPath)
		must(t, err)
		if os.SameFile(st, vendored) || st.Mode() != 0444 || digest(readTest(t, copyPath)) != e.SourceSHA256 {
			t.Fatal("unverified vendor")
		}
	}
	writeTest(t, branchFile(root, "b04", "base"), []byte("conflict"))
	if VendorVaultIntoBranch(root, "b04") == nil || VendorVaultIntoBranch(root, "../bad") == nil {
		t.Fatal("branch alias or conflict accepted")
	}
	idx.Entries[1].Decl = first.Decl
	if idx.Validate() == nil {
		t.Fatal("conflicting declaration accepted")
	}
	receipt := filepath.Join(root, proofDir, vaultDir, first.receiptName())
	must(t, os.Chmod(receipt, 0600))
	writeTest(t, receipt, []byte("{}"))
	if VendorVaultIntoBranch(root, "b05") == nil {
		t.Fatal("tampered receipt")
	}
}

func TestVaultRejectsIncompleteEvidenceOrEditDuringVerify(t *testing.T) {
	root, b := t.TempDir(), testBudget(t, t.TempDir())
	c := testCandidate(t, root)
	path := branchFile(root, c.BranchID, c.Slug)
	src := helperSource("theorem fact : True := trivial")
	for _, mode := range []string{"wrong_type", "transitive", "no_checker", "no_sandbox", "wrong_hash", "edited", "replaced", "reject"} {
		t.Run(mode, func(t *testing.T) {
			writeTest(t, path, src)
			_, credit, err := harvest(t.Context(), root, b, c, func(ctx context.Context, h verifier.HelperOptions) (verifier.Receipt, error) {
				r, err := mockHelper(ctx, h)
				switch mode {
				case "wrong_type":
					r.ComparatorPass = false
				case "transitive":
					r.Axioms = []string{"Lean.ofReduceBool"}
				case "no_checker":
					r.LeancheckerPass = false
				case "no_sandbox":
					r.SandboxEnforced = false
				case "wrong_hash":
					r.SolutionFiles[0].SHA256 = digest(nil)
				case "edited":
					writeTest(t, path, []byte("different"))
				case "replaced":
					must(t, os.Rename(path, path+".old"))
					writeTest(t, path, src)
				case "reject":
					err = errors.New("verification rejected")
				}
				return r, err
			})
			if credit || err == nil {
				t.Fatal("promotion despite rejection")
			}
			idx, err := VerifyVault(root, digest([]byte(testChallenge)))
			if err != nil || len(idx.Entries) != 0 {
				t.Fatal(idx, err)
			}
		})
	}
}
