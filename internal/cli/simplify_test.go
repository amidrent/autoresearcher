package cli

import (
	"bytes"
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
)

func cliSimplifyInput(t *testing.T, authoritative bool) (*runfixture.Run, []string) {
	t.Helper()
	r := runfixture.New(t)
	check := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	encode := func(v any) []byte { b, err := novelty.Canonical(v); check(err); return b }
	card, err := admission.Admit(r.Dir, r.K.Config.PolicyPath)
	check(err)
	if !card.Admitted() {
		t.Fatal(card.Verdict)
	}
	trust := t.TempDir()
	check(os.Chmod(trust, 0700))
	check(os.Mkdir(filepath.Join(trust, "keys"), 0700))
	check(os.Rename(r.SweepKey, filepath.Join(trust, "keys", "sweep.ed25519")))
	auth := proof.Authority{Policy: r.K.P, TrustDir: trust}
	check(proof.InitVault(r.Dir))
	check(proof.InitProofLogs(r.Dir))
	_, err = proof.AppendRunLedger(r.Dir, auth, proof.RunLedgerEntry{RunID: r.P.RunID, Event: "import_event", Family: r.P.ProverFamily})
	check(err)
	body := []byte("theorem Example.square : True := trivial\n")
	const file = "Solution/Main.lean"
	family := r.P.ProverFamily
	const mode = "imported_verified"
	g := proof.Generation{
		Solution: map[string][]byte{file: body},
		Provenance: proof.ProofProvenance{SchemaVersion: proof.ProofProvenanceSchema, EngineVersion: "0.4.0.dev0", RunID: r.P.RunID,
			ChallengeSHA256: r.P.ChallengeSHA256, ProverFamily: family, ContributingFamilies: []string{family}, Stage4Mode: mode, Status: "proved", Authoritative: authoritative},
		AuditReceipt: encode(verifier.Receipt{SchemaVersion: "ar-v6.audit.v1", Status: "verified", ChallengePath: "Challenge.lean", ChallengeSHA256: r.P.ChallengeSHA256,
			TargetDecl: r.P.TargetDecl, ResolvedProofDecl: r.P.TargetDecl, ChallengeDecl: r.P.ChallengeDecl, ResolvedGoalDecl: r.P.ChallengeDecl,
			ComparatorPass: true, LeancheckerPass: true, SandboxEnforced: true, SandboxBackend: "bwrap-unshare-net",
			SolutionFiles: []verifier.FileDigest{{Path: file, SHA256: runfixture.Hash(body), LOC: 1}}}),
		RunMeta:         encode(map[string]any{"prover_family": family, "contributing_families": []string{family}, "stage_4_mode": mode, "status": "proved", "simplify_outcome": "pending", "wall_minutes": 0, "waves_used": 0}),
		GuardState:      encode(map[string]int{"waves_completed": 0, "consecutive_stall_waves": 0, "best_sorry_count": 0}),
		ProofGraph:      encode(proof.ProofGraph{SchemaVersion: proof.ProofGraphSchema, GraphVersion: 1, Phase: "verified", CheckpointEvent: "import"}),
		SimplifyState:   encode(proof.SimplifyState{SchemaVersion: proof.SimplifyStateSchema, Status: "pending", Attempted: true}),
		SimplifyReceipt: encode(proof.SimplifyReceipt{SchemaVersion: proof.SimplifyReceiptSchema, Outcome: "pending"}),
	}
	check(proof.CommitGeneration(r.Dir, auth, g))
	return r, []string{"--run-dir", r.Dir, "--clearance-policy", r.K.Config.PolicyPath, "--trust-dir", trust}
}

func TestBuildSimplifyRequestFinderCap(t *testing.T) {
	finder := proof.SimplifyTurn{Role: "simplify-finder", Pass: 1}
	full, cancel := context.WithTimeout(t.Context(), proof.Tier2Reserve)
	defer cancel()
	for _, ctx := range []context.Context{full, context.Background()} {
		req, err := buildSimplifyRequest(ctx, finder, "", "")
		if err != nil || req.TimeoutSec != 480 || !strings.Contains(req.Task, "Hard time limit: 480s (<= 8m)") {
			t.Fatal(req.TimeoutSec, req.Task, err)
		}
	}
	editor := proof.SimplifyTurn{Role: "simplify-editor", Pass: 1}
	req, err := buildSimplifyRequest(full, editor, "", "")
	if err != nil || req.TimeoutSec != 1500 || !strings.Contains(req.Task, "Hard time limit: 1500s (leave >= 5m for controller verification)") || len(req.EvidenceFiles["findings.json"]) == 0 {
		t.Fatal(req.TimeoutSec, req.Task, err)
	}
	short, stop := context.WithTimeout(t.Context(), 3500*time.Millisecond)
	defer stop()
	req, err = buildSimplifyRequest(short, finder, "", "")
	if err != nil || req.TimeoutSec != 4 || !strings.Contains(req.Task, "Hard time limit: 4s") {
		t.Fatal(req.TimeoutSec, req.Task, err)
	}
	expired, done := context.WithTimeout(t.Context(), -time.Second)
	defer done()
	if _, err := buildSimplifyRequest(expired, finder, "", ""); err != context.DeadlineExceeded {
		t.Fatal("expired request", err)
	}
}

func TestSimplifyDeepSeekShims(t *testing.T) {
	trust := t.TempDir()
	if err := os.Chmod(trust, 0700); err != nil {
		t.Fatal(err)
	}
	dir := filepath.Join(trust, "runners")
	if err := os.Mkdir(dir, 0700); err != nil {
		t.Fatal(err)
	}
	for _, role := range []string{"simplify-editor", "simplify-finder"} {
		if err := os.WriteFile(filepath.Join(dir, "proof-"+role+"-deepseek"), []byte("#!/bin/sh\n"), 0700); err != nil {
			t.Fatal(err)
		}
		f, err := simplifyShim(trust, role, "deepseek")
		if err != nil {
			t.Fatal(err)
		}
		f.Close()
	}
	if _, err := simplifyShim(trust, "critic", "deepseek"); err != proof.ErrInvalid {
		t.Fatal("critic is not a simplification role", err)
	}
}

func TestProofSimplifyCLIRecoveryAndClosedFlags(t *testing.T) {
	r, flags := cliSimplifyInput(t, true)
	var out, stderr bytes.Buffer
	cfg := runConfig{stdout: &out, stderr: &stderr}
	for _, args := range [][]string{{"--archive-manifest", "x"}, {"--worker-cmd", "true"}, {"--now", "0"}, {"--verify-timeout", "0"}, {"--verify-timeout", "481s"}, {"--verify-timeout", "9m"}, {"extra"}} {
		if code, err := cmdProofSimplify(t.Context(), append(flags, args...), cfg); code != 2 || err == nil {
			t.Fatal(args, err)
		}
	}
	flags[1] = r.Dir + "/"
	for _, timeout := range []string{"480", "480s", "8m"} {
		out.Reset()
		code, err := cmdProofSimplify(t.Context(), append(flags, "--json", "--verify-timeout", timeout), cfg)
		var receipt proof.SimplifyReceipt
		if err != nil || code != 0 || proof.Decode(out.Bytes(), &receipt) != nil || receipt.Outcome != "pending" {
			t.Fatal(code, err, out.String())
		}
	}
	entries, err := proof.VerifyRunLedger(r.Dir, r.K.P, r.P.RunID)
	if err != nil || len(entries) != 2 || entries[1].Event != "simplify_rollback" {
		t.Fatal("recovery repeated or launched compute", err)
	}
}

func TestProofSimplifyCLIRequiresLivePositiveAuthority(t *testing.T) {
	for _, name := range []string{"hold", "reject", "expired", "archive-only", "non-authoritative", "06_paper", "07_referee", "tampered", "unenrolled"} {
		t.Run(name, func(t *testing.T) {
			r, flags := cliSimplifyInput(t, name != "non-authoritative")
			switch name {
			case "hold":
				r.P.StructuredCriteria.ScientificImpact.Score = 5
				r.WriteProblem(t)
				if card, err := admission.Admit(r.Dir, r.K.Config.PolicyPath); err != nil || card.Verdict != admission.Hold || card.HardFail {
					t.Fatal("expected genuine HOLD", card, err)
				}
			case "reject":
				r.R.Signature[0] ^= 1
				testkeys.Write(t, r.Path(admission.ReceiptPath), r.R)
			case "expired":
				r.B.Sweep.CheckedAt = time.Now().UTC().Add(-24 * time.Hour).Format(time.RFC3339)
				r.B.Sweep.TTLHours = 24
				r.B.Vote.CheckedAt = r.B.Sweep.CheckedAt
				r.K.Sign(&r.B)
				testkeys.Write(t, r.K.Config.ClearancePath, r.B)
				if card, err := admission.EvaluateArchival(r.Dir, r.K.Config.PolicyPath); err != nil || !card.Admitted() {
					t.Fatal("expected archive-only admission", card, err)
				}
			case "archive-only":
				if err := os.Rename(r.Path("04_proof/proof_provenance.json"), r.Path("04_proof/legacy_run_attestation.json")); err != nil {
					t.Fatal(err)
				}
			case "06_paper", "07_referee":
				if err := os.Mkdir(r.Path(name), 0700); err != nil {
					t.Fatal(err)
				}
			case "tampered":
				r.Put(t, "04_proof/Solution/Main.lean", []byte("changed"))
			case "unenrolled":
				flags = append(flags, "--editor-family", "openai")
			}
			var out bytes.Buffer
			blocked := func(context.Context, proof.SimplifyTurn) ([]byte, error) {
				t.Fatal("model ran before admission")
				return nil, nil
			}
			code, err := proofSimplifyWithRunner(t.Context(), flags, runConfig{stdout: &out, stderr: &out}, blocked)
			if code != 2 || err == nil || !strings.Contains(err.Error(), "proof-simplify") || out.Len() != 0 {
				t.Fatal(code, err, out.String())
			}
			entries, err := proof.VerifyRunLedger(r.Dir, r.K.P, r.P.RunID)
			if err != nil || len(entries) != 1 {
				t.Fatal("blocked command wrote run ledger", err)
			}
		})
	}
}
