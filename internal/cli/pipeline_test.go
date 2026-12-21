package cli

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/pipeline"
	proofwire "autoresearcher/internal/proof"
)

func installProofTestKey(t *testing.T, r *runfixture.Run) string {
	t.Helper()
	trust := filepath.Dir(r.K.Config.PolicyPath)
	for _, err := range []error{os.Chmod(trust, 0700), os.Mkdir(filepath.Join(trust, "keys"), 0700), os.Rename(r.SweepKey, filepath.Join(trust, "keys", "sweep.ed25519"))} {
		if err != nil {
			t.Fatal(err)
		}
	}
	return trust
}

func TestProofGuardCLI(t *testing.T) {
	t.Parallel()
	r := runfixture.New(t)
	r.P.Mode = admission.Moonshot
	r.P.BudgetCap = admission.BudgetCap{MaxWallMinutes: 1, MaxWaves: 1, StallWaves: 1, RequireBarrierArtifactOnStop: true}
	r.WriteProblem(t)
	trust := installProofTestKey(t, r)
	flags := []string{"--run-dir", r.Dir, "--clearance-policy", r.K.Config.PolicyPath}
	admissionCommand(t, 0, append([]string{"admit"}, flags...)...)
	worker := `printf '{"waves_completed":1}' > marker && mv marker 04_proof/wave_state.json && exec sleep 5`
	proof := append([]string{"proof-run"}, flags...)
	out, stderr := admissionCommand(t, 3, append(proof, "--worker-cmd", worker, "--poll-interval", "5ms", "--json", "--fast-pass-minutes", "1", "--strategist-family", r.P.ProverFamily, "--max-midproof-queries", "3", "--credentials-env", filepath.Join(trust, "credentials.env"))...)
	var m pipeline.RunMeta
	if novelty.Decode([]byte(out), &m) != nil || m.Status != "barrier_documented" || m.WavesUsed != 1 || !strings.Contains(stderr, "PROOF_GUARD_STOP") {
		t.Fatal(out, stderr)
	}
	if b, err := os.ReadFile(r.Path("04_proof/BARRIER_REPORT.md")); err != nil || len(b) == 0 {
		t.Fatal("missing barrier report", err)
	}
	p, err := proofwire.VerifyProvenance(r.Dir, r.K.P)
	if err != nil || p.Authoritative || p.Status != m.Status {
		t.Fatal("worker override acquired authority", err)
	}
	checkCLIStoppedHandoff(t, flags)
	admissionCommand(t, 2, append(proof, "--recover")...)
}

func checkCLIStoppedHandoff(t *testing.T, flags []string) {
	t.Helper()
	check := append([]string{"pipeline-check"}, flags...)
	out, stderr := admissionCommand(t, 2, append(check, "--through-stage", "4", "--json")...)
	var report pipeline.Report
	if novelty.Decode([]byte(out), &report) != nil || report.Status != "FAIL" || report.ThroughStage != 4 || report.FailedStage != 4 || report.Mode != "live" || !strings.Contains(stderr, "unauthorized") {
		t.Fatal(out, stderr)
	}
	out, stderr = admissionCommand(t, 2, check...)
	if !strings.Contains(out, "through stage 7") || !strings.Contains(stderr, "stage 4") {
		t.Fatal(out, stderr)
	}
	admissionCommand(t, 2, append(check, "--legacy-attestation", "legacy.json")...)
}

func TestProofCLIOnlyTightens(t *testing.T) {
	t.Parallel()
	r := runfixture.New(t)
	installProofTestKey(t, r)
	flags := []string{"--run-dir", r.Dir, "--clearance-policy", r.K.Config.PolicyPath}
	admissionCommand(t, 0, append([]string{"admit"}, flags...)...)
	args := append([]string{"proof-run", "--worker-cmd", `echo '{"waves_completed":1}' > marker && mv marker 04_proof/wave_state.json`}, flags...)
	for _, flag := range []string{"--max-waves-override", "--max-wall-minutes-override"} {
		_, stderr := admissionCommand(t, 2, append([]string{"proof-run", "--recover", flag, "1"}, flags...)...)
		if !strings.Contains(stderr, "--recover cannot change proof budgets") {
			t.Fatal(stderr)
		}
		for _, val := range []string{"-1", "999"} {
			_, stderr := admissionCommand(t, 2, append(args, flag+"="+val)...)
			if val == "999" && !strings.Contains(stderr, "outside intake cap") {
				t.Fatal(stderr)
			}
		}
	}
	out, _ := admissionCommand(t, 3, append(args, "--max-waves-override", "1", "--max-wall-minutes-override", "1")...)
	if !strings.Contains(out, "budget_exhausted") {
		t.Fatal(out)
	}
	checkCLIStoppedHandoff(t, flags)
}

func scrubProofEnv(t *testing.T) {
	t.Helper()
	env := os.Environ()
	t.Cleanup(func() {
		os.Clearenv()
		for _, item := range env {
			key, value, _ := strings.Cut(item, "=")
			if err := os.Setenv(key, value); err != nil {
				t.Error(err)
			}
		}
	})
	if err := ScrubEnv(); err != nil {
		t.Fatal(err)
	}
}

func TestProofRunColabPrivacyFlags(t *testing.T) {
	r := runfixture.New(t)
	installProofTestKey(t, r)
	args := []string{"--run-dir", r.Dir, "--clearance-policy", r.K.Config.PolicyPath}
	admissionCommand(t, 0, append([]string{"admit"}, args...)...)
	cmd := append([]string{"proof-run", "--allow-colab-prover"}, args...)
	hashes := filepath.Join(t.TempDir(), "private-hashes")
	t.Setenv("AR_PRIVATE_HYGIENE_HASHES", hashes)
	scrubProofEnv(t)
	if os.Getenv("AR_PRIVATE_HYGIENE_HASHES") != hashes {
		t.Fatal("ScrubEnv lost denylist")
	}
	for _, tc := range []struct {
		name, data, want string
		mode             os.FileMode
	}{
		{"missing", "", "invalid private denylist", 0},
		{"unreadable", runfixture.Hash(nil), "invalid private denylist", 0200},
		{"malformed", "not-a-digest", "invalid private denylist", 0600},
		{"empty", "# no entries\n\n", "empty private denylist", 0600},
	} {
		if tc.mode != 0 {
			if err := os.WriteFile(hashes, []byte(tc.data), tc.mode); err != nil {
				t.Fatal(err)
			}
			if err := os.Chmod(hashes, tc.mode); err != nil {
				t.Fatal(err)
			}
		}
		_, stderr := admissionCommand(t, 2, cmd...)
		if !strings.Contains(stderr, tc.want) {
			t.Fatal(tc.name, stderr)
		}
	}
	_, stderr := admissionCommand(t, 2, append(cmd, "--private-hygiene-hashes", hashes+"-absent")...)
	if !strings.Contains(stderr, "invalid private denylist") {
		t.Fatal("explicit flag did not override empty environment file", stderr)
	}
	t.Run("unsafe-account-default", func(t *testing.T) {
		t.Setenv("HOME", t.TempDir())
		t.Setenv("AR_PRIVATE_HYGIENE_HASHES", "")
		if err := os.Unsetenv("AR_PRIVATE_HYGIENE_HASHES"); err != nil {
			t.Fatal(err)
		}
		path := filepath.Join(os.Getenv("HOME"), ".local/state/autoresearcher/private-hygiene-hashes.txt")
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(runfixture.Hash(nil)), 0600); err != nil {
			t.Fatal(err)
		}
		for _, mode := range []os.FileMode{0644, 0600} {
			if err := os.Chmod(path, mode); err != nil {
				t.Fatal(err)
			}
			if mode == 0600 {
				if err := os.Link(path, path+"-alias"); err != nil {
					t.Fatal(err)
				}
			}
			_, stderr := admissionCommand(t, 2, cmd...)
			if !strings.Contains(stderr, "invalid private denylist") {
				t.Fatal("unsafe account default reached worker", stderr)
			}
		}
	})
	if _, err := os.Stat(r.Path("04_proof")); !os.IsNotExist(err) {
		t.Fatal("privacy failure launched a worker")
	}
	valid := hashes + "-valid"
	if err := os.WriteFile(valid, []byte(runfixture.Hash(nil)+"\n"), 0600); err != nil {
		t.Fatal(err)
	}
	admissionCommand(t, 3, append(cmd, "--private-hygiene-hashes", valid, "--worker-cmd", `echo '{"waves_completed":1}' > 04_proof/wave_state.json`, "--max-waves-override=1")...)
}

func TestProofRunColabConsent(t *testing.T) {
	yes, no := true, false
	for _, tc := range []struct {
		private, allow *bool
		want           string
	}{
		{nil, &no, admission.ErrColabExplicitlyDenied.Error()},
		{&yes, nil, admission.ErrColabPrivateRequiresIntakeOptIn.Error()},
		{&yes, &yes, "invalid private denylist"},
	} {
		r := runfixture.New(t)
		r.P.PrivateSource, r.P.AllowColabProver = tc.private, tc.allow
		r.WriteProblem(t)
		args := []string{"--run-dir", r.Dir, "--clearance-policy", r.K.Config.PolicyPath}
		admissionCommand(t, 0, append([]string{"admit"}, args...)...)
		command := append([]string{"proof-run", "--private-hygiene-hashes", r.Path("missing")}, args...)
		if tc.allow != &yes {
			command = append(command, "--allow-colab-prover")
		}
		_, stderr := admissionCommand(t, 2, command...)
		if !strings.Contains(stderr, tc.want) {
			t.Fatal("wrong consent decision", stderr)
		}
	}
}

func TestProofRunExpiredAdmissionReconcilesOnce(t *testing.T) {
	r := runfixture.New(t)
	trust := installProofTestKey(t, r)
	auth := proofwire.Authority{TrustDir: trust, Policy: r.K.P}
	must := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	read := func(path string) []byte {
		t.Helper()
		raw, err := os.ReadFile(r.Path("04_proof/" + path))
		must(err)
		return raw
	}
	args := []string{"--run-dir", r.Dir, "--clearance-policy", r.K.Config.PolicyPath, "--json"}
	r.R.ExecutedAt = time.Now().Add(-25 * time.Hour).UTC().Format(time.RFC3339)
	r.SignReceipt(t)
	admissionCommand(t, 0, append([]string{"admit"}, args...)...)
	cmd := append([]string{"proof-run"}, args...)
	_, stderr := admissionCommand(t, 2, cmd...)
	if !strings.Contains(stderr, "fresh live falsification") {
		t.Fatal("expired admission reached live launch", stderr)
	}
	recoverCmd := append(cmd, "--recover")
	admissionCommand(t, 2, recoverCmd...)
	if _, err := os.Stat(r.Path("04_proof")); !os.IsNotExist(err) {
		t.Fatal("recovery initialized a new run")
	}
	lease, err := proofwire.AcquireRunMutationExclusive(r.Dir)
	must(err)
	must(proofwire.InitProofLogs(r.Dir))
	const tab = "ar-proof-review"
	for _, event := range []proofwire.RunLedgerEntry{
		{Event: "contributor_enrolled", Family: "google", Role: "formalizer"},
		{Event: "epoch_reserved", Epoch: 1, Role: "blueprint_portfolio"},
		{Event: "worker_launched", Epoch: 1, Role: "critic", Family: "google", ControllerTabID: tab},
		{Event: "worker_retired", Epoch: 1, Role: "critic", Family: "google", ControllerTabID: tab},
	} {
		event.RunID = r.P.RunID
		_, err := proofwire.AppendRunLedger(r.Dir, auth, event)
		must(err)
	}
	stage, err := proofwire.PinDir(r.Path("04_proof"))
	must(err)
	stamp := time.Now().UTC().Format(time.RFC3339Nano)
	sha := runfixture.Hash([]byte("fixture"))
	review := proofwire.CriticReviewRecord{SchemaVersion: proofwire.CriticReviewSchema, RunID: r.P.RunID, WaveEpoch: 1, LineageID: "l01", BranchID: "b01",
		BlueprintSHA256: sha, CriticFamily: "google", CriticModel: "gemini-4-neon", ControllerTabID: tab, Verdict: "PASS", Findings: []proofwire.CriticFinding{}, TimestampUTC: stamp}
	review.Signature, err = novelty.SignV3(trust, r.K.P, novelty.V4CriticReview, review)
	must(err)
	raw, err := novelty.Canonical(review)
	must(err)
	must(stage.WriteImmutable("critic_reviews/1_l01_r0.json", raw))
	r.Put(t, "04_proof/critic_reviews/.publish-interrupted", []byte("partial"))
	base := proofwire.ColabEgressRecord{SchemaVersion: proofwire.ColabEgressSchema, RunID: r.P.RunID, Epoch: 1, SessionName: "ar-leaf-run00001-call0001",
		AllowColabProver: true, AuthorizationSource: "cli_flag", ModelRepo: "Goedel-LM/Goedel-Prover-V2-8B", ModelRevisionSHA: "dfd02e6271a58375dfbf3ece0175277cf6b6a89a",
		GPU: "L4", EffectiveDtype: "fp8_per_tensor", TimestampUTC: stamp}
	var orphan string
	for _, id := range []string{"call0001", "call0002", "call0003"} {
		i := base
		i.Phase, i.CallID, i.BranchID, i.NodeID, i.NodeRevision = "intent", id, "b01", "target", 1
		i.LeafDecl, i.GoalSHA256, i.SanitizedOK, i.PromptSHA256, i.WorkerScriptSHA256 = "answer", sha, true, sha, proofwire.ColabWorkerScriptSHA256
		must(proofwire.AppendColabEgress(r.Dir, i))
		switch id {
		case "call0001": // durable unsuccessful completion, lost ledger append
			i.Phase = "complete"
			i.EgressEventSHA256 = i.EventDigest()
			must(proofwire.AppendColabEgress(r.Dir, i))
		case "call0003": // audit durable, completion not appended
			a := proofwire.LeafAuditReceipt{SchemaVersion: proofwire.LeafAuditReceiptSchema, RunID: i.RunID, CallID: id, BranchID: i.BranchID,
				NodeID: i.NodeID, NodeRevision: i.NodeRevision, LeafDecl: i.LeafDecl, GoalSHA256: sha, CandidateSHA256: sha, AssembledFile: "Solution/Main.lean",
				AssembledFileSHA256: sha, SorryBefore: 1, IsolatedPassed: true, AssembledPassed: true, Axioms: []string{}, ModelRepo: i.ModelRepo,
				ModelRevisionSHA: i.ModelRevisionSHA, GPU: i.GPU, EffectiveDtype: i.EffectiveDtype, VerifiedUTC: stamp}
			raw, err := novelty.Canonical(a)
			must(err)
			orphan = runfixture.Hash(raw)
			must(stage.WriteImmutable("leaf_audits/"+orphan+".json", raw))
		}
	}
	for _, dtype := range []string{"fp8_per_tensor", "uninitialized"} {
		s := base
		if dtype == "uninitialized" {
			s.SessionName = "ar-leaf-run00001-crash001"
		}
		s.Phase, s.EffectiveDtype, s.SessionStartedUTC, s.SessionStoppedUTC = "session_settled", dtype, stamp, stamp
		s.ConservativeRateMCUPerHr, s.SessionCUMilli = 3000, 7
		s.EgressEventSHA256 = s.EventDigest()
		must(proofwire.AppendColabEgress(r.Dir, s))
	}
	must(stage.Close())
	must(lease.Close())
	t.Setenv("AR_PRIVATE_HYGIENE_HASHES", r.Path("missing"))
	scrubProofEnv(t)
	// Withhold the Vault checkpoint for one invocation, forcing recovery to
	// stop after writing interrupted but before signing recovery_interrupted.
	admissionCommand(t, 2, recoverCmd...)
	egress := read("colab_egress.jsonl")
	if bytes.Count(egress, []byte(`"phase":"interrupted"`)) != 2 || !bytes.Contains(egress, []byte(`"orphan_receipt_sha256":"`+orphan+`"`)) {
		t.Fatal("lost interrupted intent or receipt")
	}
	must(proofwire.InitVault(r.Dir))
	var ledger []byte
	for attempt := range 2 {
		out, _ := admissionCommand(t, 0, recoverCmd...)
		var m pipeline.RunMeta
		must(novelty.Decode([]byte(out), &m))
		if m.Status != "interrupted" || m.WavesUsed != 1 || !bytes.Equal(egress, read("colab_egress.jsonl")) {
			t.Fatal("recovery resumed compute or duplicated a terminal event", m)
		}
		if attempt == 0 {
			ledger = read("run_ledger.jsonl")
		} else if !bytes.Equal(ledger, read("run_ledger.jsonl")) {
			t.Fatal("non-idempotent recovery ledger")
		}
	}
	entries, err := proofwire.VerifyRunLedger(r.Dir, r.K.P, r.P.RunID)
	must(err)
	counts := map[string]int{}
	for _, entry := range entries {
		counts[entry.Event]++
	}
	if counts["worker_launched"] != 1 || counts["critic_reviewed"] != 1 || counts["open_prover_attempt"] != 1 || counts["colab_session_settled"] != 2 || counts["recovery_interrupted"] != 1 {
		t.Fatal(counts)
	}
	p, err := proofwire.VerifyProvenance(r.Dir, r.K.P)
	must(err)
	if len(p.OpenProverModels) != 2 || p.OpenProverModels[0].Calls != 3 || p.OpenProverModels[0].VerifiedLeaves != 0 || p.OpenProverModels[1].EffectiveDtype != "uninitialized" || p.OpenProverModels[1].CumulativeCUMilli != 7 {
		t.Fatal("lost attribution or promoted orphan receipt", p.OpenProverModels)
	}
	for _, path := range []string{"critic_reviews/.publish-interrupted", "Solution", ".branches"} {
		if _, err := os.Lstat(r.Path("04_proof/" + path)); !os.IsNotExist(err) {
			t.Fatal("unexpected recovery artifact", path)
		}
	}
}

func TestPipelineCLIClosedFlags(t *testing.T) {
	t.Parallel()
	r := runfixture.New(t)
	flags := []string{"--run-dir", r.Dir, "--clearance-policy", r.K.Config.PolicyPath}
	for _, args := range [][]string{
		{"proof-run", "--archive-manifest", "unsigned.json"}, {"proof-run", "--now", "2000"},
		{"proof-run", "--poll-interval", "0s"}, {"proof-run", "--worker-cmd", "exit 0"},
		{"proof-run", "--max-midproof-queries", "0"}, {"proof-run", "--max-midproof-queries", "13"}, {"proof-run", "--recover", "--worker-cmd", "true"},
		{"pipeline-check", "--through-stage", "0"}, {"pipeline-check", "--through-stage", "8"},
		{"pipeline-check", "--through-stage", "2", "--archive-manifest", "missing"}, {"pipeline-check", "--worker-cmd", "true"},
	} {
		admissionCommand(t, 2, append(args, flags...)...)
	}
	for _, name := range []string{"proof-run", "pipeline-check"} {
		admissionCommand(t, 2, name)
		if !strings.Contains(UsageText(), name) {
			t.Fatal("missing command in help", name)
		}
	}
	if _, err := os.Stat(r.Path("04_proof")); !os.IsNotExist(err) {
		t.Fatal("blocked launch modified proof state")
	}
}
