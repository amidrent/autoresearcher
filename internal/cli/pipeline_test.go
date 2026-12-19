package cli

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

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
