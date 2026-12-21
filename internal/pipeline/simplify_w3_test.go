package pipeline

import (
	"encoding/json"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
)

func w3ProofSource(lines int, promoted bool) []byte {
	var b strings.Builder
	b.WriteString("import Challenge\nnamespace Solution.Main\n")
	used := 2
	if !promoted {
		b.WriteString("private lemma helper : ∀ n : Nat, n = n := by intro n; rfl\n")
		used++
	}
	b.WriteString("theorem reflexive : ∀ n : Nat, n = n := by\n  intro n\n")
	used += 2
	haves := lines - used - 2
	for i := 0; i < haves; i++ {
		b.WriteString("  have _h : True := True.intro\n")
	}
	if promoted {
		b.WriteString("  rfl\n")
	} else {
		b.WriteString("  exact helper n\n")
	}
	b.WriteString("end Solution.Main\n")
	return []byte(b.String())
}

func TestW3SimplifiedGenerationStageFiveReplay(t *testing.T) {
	r := sample(t)
	admit(t, r)

	// Production-reachable large proof: Tier-2 entry LOC 520 -> pass-1 490
	// (30 lines, above 500 entry so pass 2 is eligible), then pass 2 rolls
	// back and retains the authenticated pass-1 generation.
	baselineSolution := w3ProofSource(520, false)
	promotedSolution := w3ProofSource(490, true)
	if len(strings.Split(strings.TrimSuffix(string(baselineSolution), "\n"), "\n")) != 520 ||
		len(strings.Split(strings.TrimSuffix(string(promotedSolution), "\n"), "\n")) != 490 {
		t.Fatal("fixture LOC mismatch")
	}

	baselineFiles := map[string][]byte{"Solution/Main.lean": baselineSolution}
	baselineAudit := verified(r)
	baselineAudit.SolutionFiles = []verifier.FileDigest{{Path: "Solution/Main.lean", SHA256: digest(baselineSolution), LOC: len(strings.Split(strings.TrimSuffix(string(baselineSolution), "\n"), "\n"))}}
	sealFixture(t, r, baselineAudit, baselineFiles, "", true)
	baselineAuditBytes := load(t, r.Path(auditPath))

	// Pass 1 promoted; pass 2 failed and recorded an authenticated rollback
	// while retaining the promoted pass-1 generation.
	signedEvent(t, r, proof.RunLedgerEntry{Event: "simplify_launch", Role: "compressor"})
	signedEvent(t, r, proof.RunLedgerEntry{Event: "simplify_launch", Role: "simplify-finder", Family: "google", ControllerTabID: "simplify-p1-finder"})
	signedEvent(t, r, proof.RunLedgerEntry{Event: "simplify_launch", Role: "simplify-editor", Family: "google", ControllerTabID: "simplify-p1-editor"})
	signedEvent(t, r, proof.RunLedgerEntry{Event: "simplify_launch", Role: "simplify-finder", Family: "google", ControllerTabID: "simplify-p2-finder"})
	signedEvent(t, r, proof.RunLedgerEntry{Event: "simplify_launch", Role: "simplify-editor", Family: "google", ControllerTabID: "simplify-p2-editor"})
	signedEvent(t, r, proof.RunLedgerEntry{Event: "simplify_rollback"})

	promotedFiles := map[string][]byte{"Solution/Main.lean": promotedSolution}
	promotedAudit := verified(r)
	promotedAudit.SolutionFiles = []verifier.FileDigest{{Path: "Solution/Main.lean", SHA256: digest(promotedSolution), LOC: len(strings.Split(strings.TrimSuffix(string(promotedSolution), "\n"), "\n"))}}
	promotedAuditBytes, err := json.MarshalIndent(promotedAudit, "", "  ")
	must(t, err)
	promotedAuditBytes = append(promotedAuditBytes, '\n')

	graph, err := importGraph(promotedFiles, promotedAudit.ResolvedProofDecl)
	must(t, err)
	graph.GraphVersion = 2
	graph.CheckpointEvent = "simplify_commit"

	meta := RunMeta{ProverFamily: r.P.ProverFamily, ContributingFamilies: []string{"google"}, Stage4Mode: "blueprint_portfolio",
		SimplifyOutcome: "promoted", WallMinutes: 2, WavesUsed: 1, Status: proved}
	gen, err := generationFor(meta, GuardState{WavesCompleted: 1, Status: proved}, graph, promotedFiles, promotedAuditBytes, r.P.RunID, r.P.ChallengeSHA256)
	must(t, err)
	state := proof.SimplifyState{SchemaVersion: proof.SimplifyStateSchema, Status: "promoted", Attempted: true}
	receipt := proof.SimplifyReceipt{SchemaVersion: proof.SimplifyReceiptSchema, Outcome: "promoted", Attempted: true,
		FindingsApplied: []string{"p1-f1"}, Tier1LOCBefore: 520, Tier1LOCAfter: 520,
		Tier2Triggered: true, Tier2Passes: 2, Tier2LOCBefore: 520, Tier2LOCAfter: 490,
		DeclsBefore: 2, DeclsAfter: 1, AntiGolfPass: true, ComparatorPass: true, LeancheckerPass: true, SandboxEnforced: true,
		BaselineAuditSHA256: digest(baselineAuditBytes), FinalAuditSHA256: digest(promotedAuditBytes), ElapsedMS: 77}
	must(t, receipt.Validate())
	gen.SimplifyState = v3Bytes(t, state)
	gen.SimplifyReceipt = v3Bytes(t, receipt)

	auth := proof.Authority{TrustDir: filepath.Dir(r.K.Config.PolicyPath), Policy: r.K.P}
	must(t, proof.CommitGeneration(r.Dir, auth, gen))

	stored := artifact[proof.SimplifyReceipt](t, r, simplifyPath)
	if stored.Outcome != "promoted" || !stored.AntiGolfPass || !slices.Equal(stored.FindingsApplied, []string{"p1-f1"}) ||
		stored.Tier2Passes != 2 || stored.Tier2LOCBefore != 520 || stored.Tier2LOCAfter != 490 {
		t.Fatal("promoted pass 1 was not sealed", stored)
	}
	entries := engineLedger(t, r)
	if entries[len(entries)-1].Event != "simplify_rollback" {
		t.Fatal("missing authenticated pass 2 rollback", entries)
	}

	out, err := Check(t.Context(), CheckOptions{RunDir: r.Dir, PolicyPath: r.K.Config.PolicyPath, ThroughStage: 5})
	must(t, err)
	if out.Status != "PASS" || out.ThroughStage != 5 || out.FailedStage != 0 || out.Mode != "live" {
		t.Fatal("stage 5 replay failed", out)
	}
}
