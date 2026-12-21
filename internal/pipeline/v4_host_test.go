//go:build host_lean

package pipeline

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/tracks"
	"autoresearcher/internal/v6/verifier"
)

// Exercise the real CLI (including flag parsing and exit
// status) without importing cli back into pipeline or touching bin/.
type hostCLI struct{ bin, lean string }

func buildHostProofCLI(t *testing.T) string {
	t.Helper()
	repo, err := tracks.FindRepoRoot("")
	must(t, err)
	bin := filepath.Join(t.TempDir(), "autoresearcher")
	build := exec.CommandContext(t.Context(), "go", "build", "-mod=readonly", "-o", bin, "./cmd/autoresearcher")
	build.Dir = repo
	build.Env = append(os.Environ(), "GOPROXY=off")
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("build host CLI: %v: %s", err, out)
	}
	return bin
}

func TestHostV4Commands(t *testing.T) {
	lean, err := verifier.FindLeanRoot(os.Getenv("AR_V6_TEST_LEAN_ROOT"))
	must(t, err)
	cli := hostCLI{buildHostProofCLI(t), lean}
	t.Run("import-and-tier1", cli.importAndSimplify)
	t.Run("recover-pre-proof", cli.recoverBeforeCommit)
	t.Run("recover-post-proof", cli.recoverDuringPolish)
	t.Run("attested-bsu-t1", cli.historicalBSU)
}

func (c hostCLI) run(t *testing.T, r *runfixture.Run, want int, result any, verb string, extra ...string) string {
	t.Helper()
	args := []string{verb, "--run-dir", r.Dir}
	if verb != "proof-import" {
		args = append(args, "--clearance-policy", r.K.Config.PolicyPath, "--json")
	}
	if verb != "pipeline-check" {
		args = append(args, "--lean-root", c.lean)
	}
	cmd := exec.CommandContext(t.Context(), c.bin, append(args, extra...)...)
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != want {
		t.Fatalf("%s: want exit %d, got %v: %s %s", verb, want, err, out, &stderr)
	}
	if err := novelty.Decode(out, result); err != nil {
		t.Fatalf("%s: %v: %s %s", verb, err, out, &stderr)
	}
	return stderr.String()
}

func (c hostCLI) check(t *testing.T, r *runfixture.Run, through, failed int, manifest string) string {
	t.Helper()
	args := []string{"--through-stage", fmt.Sprint(through)}
	want := Report{Mode: "live", Status: "PASS", ThroughStage: through, FailedStage: failed}
	if manifest != "" {
		args = append(args, "--archive-manifest", manifest)
		want.Mode = "archival"
	}
	code := 0
	if failed > 0 {
		want.Status, code = "FAIL", 2
	}
	var got Report
	detail := c.run(t, r, code, &got, "pipeline-check", args...)
	if got != want {
		t.Fatalf("pipeline-check: got %+v, want %+v: %s", got, want, detail)
	}
	return detail
}

func hostAudit(t *testing.T, r *runfixture.Run) verifier.Receipt {
	t.Helper()
	a := artifact[verifier.Receipt](t, r, auditPath)
	if a.Status != "verified" || !a.SandboxEnforced || a.SandboxBackend != "bwrap-unshare-net" ||
		!a.ComparatorPass || !a.LeancheckerPass || a.SorryCount != 0 || a.ChallengeSHA256 != r.P.ChallengeSHA256 ||
		len(a.SolutionFiles) != 1 || a.SolutionFiles[0].SHA256 != digest(load(t, r.Path(mainPath))) {
		t.Fatalf("incomplete kernel audit: %+v", a)
	}
	return a
}

// Only the upstream registry/admission and PC histories use ephemeral test
// authorities. The old audit comes from the real kernel, not verified(r).
func (c hostCLI) legacy(t *testing.T, r *runfixture.Run, source []byte) verifier.Receipt {
	t.Helper()
	admit(t, r)
	must(t, os.MkdirAll(r.Path(solutionDir), 0700))
	must(t, os.Mkdir(r.Path(verifyDir), 0700))
	r.Put(t, mainPath, source)
	p := r.P
	a, err := verifyTestBatch(t.Context(), verifier.Options{
		ChallengePath: r.Path(admission.ChallengePath), SolutionPath: r.Path(solutionDir),
		TargetDecl: p.TargetDecl, ChallengeDecl: p.ChallengeDecl, Track: p.Track, ProblemID: p.ProblemID,
		Clearance: r.K.Config, LeanRoot: c.lean, ReceiptPath: r.Path(auditPath), Timeout: proof.Tier1Reserve,
	})
	if err != nil {
		t.Fatalf("legacy kernel: %v: %s: %s", err, a.FailureCode, a.FailureDetail)
	}
	testkeys.Write(t, r.Path(guardPath), GuardState{WavesCompleted: 1})
	testkeys.Write(t, r.Path(metaPath), RunMeta{ProverFamily: p.ProverFamily, Status: proved, WavesUsed: 1, WallMinutes: 2})
	attestFixture(t, r)
	return hostAudit(t, r)
}

func (c hostCLI) importAndSimplify(t *testing.T) {
	src := sample(t)
	body := strings.Replace(solution, "by intro n; rfl", "by\n  exact fun _ => rfl", 1)
	c.legacy(t, src, []byte(body))
	d, o, _ := importDestination(t, src)
	var meta RunMeta
	c.run(t, d, 0, &meta, "proof-import", "--source-run-dir", src.Dir, "--trust-dir", o.TrustDir)
	if meta.Status != proved || meta.Stage4Mode != "imported_verified" || meta.SimplifyOutcome != "pending" || meta.WavesUsed != 0 {
		t.Fatal(meta)
	}
	hostAudit(t, d)
	baseline := digest(load(t, d.Path(auditPath)))
	if baseline == digest(load(t, src.Path(auditPath))) || string(load(t, d.Path(mainPath))) != body {
		t.Fatal("copied the source receipt or changed the imported proof")
	}
	c.check(t, d, 5, 0, "")
	var polish proof.SimplifyReceipt
	c.run(t, d, 0, &polish, "proof-simplify", "--verify-timeout", "480s")
	final := hostAudit(t, d)
	if !polish.Attempted || polish.Outcome != "tier1_only" || polish.Tier2Triggered || !polish.AntiGolfPass ||
		polish.Tier1LOCAfter >= polish.Tier1LOCBefore || polish.BaselineAuditSHA256 != baseline ||
		polish.FinalAuditSHA256 == baseline || polish.FinalAuditSHA256 != digest(load(t, d.Path(auditPath))) ||
		!strings.Contains(string(load(t, d.Path(mainPath))), ":= fun _ => rfl") {
		t.Fatalf("expected a re-verified Tier 1 gain: %+v", polish)
	}
	ledger := engineLedger(t, d)
	if len(ledger) != 2 || ledger[0].Event != "import_event" || ledger[1].Event != "simplify_launch" {
		t.Fatal("unexpected compute history", ledger)
	}
	c.check(t, d, 5, 0, "")
	t.Logf("kernel=%s Tier 1 LOC=%d->%d", final.LeanVersion, polish.Tier1LOCBefore, polish.Tier1LOCAfter)
}

// Run the production binary and CU recovery journal against a disposable
// account in a networkless mount namespace. HOME alone cannot redirect the
// controller's account lock or its pinned Colab executable.
func TestHostW2ExpiredProvisioningRecovery(t *testing.T) {
	bin := buildHostProofCLI(t)
	r := sample(t)
	moonshot(t, r)
	e := reservedPortfolio(t, r)
	releasePortfolioLease(t, e)
	r.R.ExecutedAt = time.Now().Add(-25 * time.Hour).UTC().Format(time.RFC3339)
	r.SignReceipt(t)
	repo, err := tracks.FindRepoRoot("")
	must(t, err)
	// Host-root ancestors are unmapped in a rootless user namespace. Give
	// NSS a private account at a single, user-owned path in that namespace.
	passwd := filepath.Join(t.TempDir(), "passwd")
	must(t, os.WriteFile(passwd, []byte(fmt.Sprintf("test:x:%d:%d:Test:/account:/bin/sh\n", os.Geteuid(), os.Getegid())), 0600))
	account := t.TempDir()
	stateDir := filepath.Join(account, "state/autoresearcher")
	cli := filepath.Join(account, "share/uv/tools/google-colab-cli/bin/colab")
	must(t, os.MkdirAll(filepath.Dir(cli), 0700))
	must(t, os.MkdirAll(filepath.Join(stateDir, "colab-leases"), 0700))
	must(t, os.WriteFile(cli, []byte(`#!/bin/sh
set -eu
echo "$*" >> "$HOME/.local/trace"
case "$1" in
  stop) exit 1 ;;
  sessions) echo '[colab] No active sessions found on server.' ;;
  usage) printf 'Current balance: 120 compute units\nUsage rate: 0/hr\nActive assignments: 0\n' ;;
  *) exit 88 ;;
esac
`), 0700))
	name := "ar-leaf-" + digest([]byte(r.P.RunID))[:8] + "-crash001"
	start := time.Now().Add(-time.Minute).UTC().Format(time.RFC3339Nano)
	inflight := proof.InflightSession{SessionName: name, TierName: "tier_8b", GPU: "L4", ReservedMCU: 4000,
		StartBalanceMCU: 120000, StartedUTC: start, LastOKPollUTC: start, ConservativeRateMCUPerHr: 3000}
	const statePath = proofDir + "/.colab_cu_state.json"
	testkeys.Write(t, r.Path(statePath), proof.ColabCUState{SchemaVersion: "ar.colab_cu_state.v1", InflightSession: &inflight})
	lease := filepath.Join(stateDir, "colab-leases", name+".json")
	testkeys.Write(t, lease, map[string]any{"state": "creating", "pid": 2147483647, "pid_start_ticks": 1, "run_id": r.P.RunID,
		"session_name": name, "epoch": 1, "authorization_source": "cli_flag", "gpu_cascade_reason": "tier_32b_unverified_preflight",
		"effective_dtype": "uninitialized", "completed_before_mcu": 0, "reservation": inflight})
	var before []byte
	for attempt := range 2 {
		cmd := exec.CommandContext(t.Context(), "bwrap", "--unshare-all", "--die-with-parent", "--proc", "/proc", "--dev", "/dev",
			"--ro-bind", "/usr", "/usr", "--symlink", "usr/bin", "/bin", "--symlink", "usr/lib", "/lib", "--symlink", "usr/lib64", "/lib64",
			"--ro-bind", passwd, "/etc/passwd", "--ro-bind", repo, "/repo", "--chdir", "/repo", "--ro-bind", bin, "/ar",
			"--tmpfs", "/tmp", "--dir", "/account", "--bind", account, "/account/.local", "--setenv", "HOME", "/account",
			"--bind", r.Dir, "/work", "--ro-bind", filepath.Dir(r.K.Config.PolicyPath), "/trust",
			"--", "/ar", "proof-run", "--run-dir", "/work", "--clearance-policy", "/trust/"+filepath.Base(r.K.Config.PolicyPath), "--recover", "--json")
		out, err := cmd.CombinedOutput()
		var meta RunMeta
		if err != nil || novelty.Decode(out, &meta) != nil || meta.Status != interrupted || meta.WavesUsed != 1 {
			t.Fatalf("teardown-only recovery: %v: %s", err, out)
		}
		if got := string(load(t, filepath.Join(account, "trace"))); got != "stop -s "+name+"\nsessions\nusage\n" {
			t.Fatal("unexpected compute or duplicate teardown", got)
		}
		after := load(t, r.Path(ledgerPath))
		if attempt != 0 && !bytes.Equal(before, after) {
			t.Fatal("second recovery repeated settlement")
		}
		before = after
	}
	assertAbsent(t, lease, r.Path(solutionDir), r.Path(proofDir+"/leaf_audits"))
	state := artifact[proof.ColabCUState](t, r, statePath)
	var lag []proof.AccountLagEntry
	must(t, novelty.Decode(load(t, filepath.Join(stateDir, "colab_account_lag.json")), &lag))
	p, err := proof.VerifyProvenance(r.Dir, r.K.P)
	must(t, err)
	if state.InflightSession != nil || state.CompletedSessionsMCU <= 0 || state.HighWaterTotalMCU != state.CompletedSessionsMCU ||
		len(lag) != 1 || lag[0].SessionName != name || lag[0].SettledUnbilledMCU != state.CompletedSessionsMCU ||
		len(p.OpenProverModels) != 1 || p.OpenProverModels[0].EffectiveDtype != "uninitialized" || p.OpenProverModels[0].Calls != 0 || p.OpenProverModels[0].CumulativeCUMilli != state.CompletedSessionsMCU {
		t.Fatal("inconsistent pre-inference accounting", state, lag, p.OpenProverModels)
	}
}

func (c hostCLI) recoverBeforeCommit(t *testing.T) {
	r := sample(t)
	admit(t, r)
	o := proofOptions(r, "")
	crash := errors.New("power cut before first commit")
	// Drive a real Fast Pass to the precise kernel/commit boundary. No live
	// provider or Herdr tab is needed to supply the deterministic source.
	svc := engineServices{
		actor: func(ctx context.Context, req runnerRequest) ([]byte, error) {
			if req.Role != "formalizer" {
				return nil, errors.New("unexpected Fast Pass role")
			}
			return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600)
		},
		published: func(event string) error {
			if event == "kernel_pass:fast_pass" {
				return crash
			}
			return nil
		},
	}
	useHostTools(t, &o, &svc)
	o.LeanRoot = c.lean
	if _, err := runEngine(t.Context(), o, svc, time.Minute); !errors.Is(err, crash) {
		t.Fatal("did not reach real kernel boundary", err)
	}
	assertAbsent(t, r.Path(auditPath), r.Path(provenancePath), r.Path(solutionDir))
	var meta RunMeta
	c.run(t, r, 0, &meta, "proof-run", "--recover")
	entries := engineLedger(t, r)
	if meta.Status != interrupted || meta.WavesUsed != 1 || artifact[GuardState](t, r, guardPath).Status != interrupted ||
		len(entries) == 0 || entries[len(entries)-1].Event != "recovery_interrupted" {
		t.Fatal(meta, entries)
	}
	c.check(t, r, 4, 0, "")
	c.check(t, r, 5, 5, "")
}

func (c hostCLI) recoverDuringPolish(t *testing.T) {
	src := sample(t)
	c.legacy(t, src, []byte(solution))
	r, o, _ := importDestination(t, src)
	var baseline RunMeta
	c.run(t, r, 0, &baseline, "proof-import", "--source-run-dir", src.Dir, "--trust-dir", o.TrustDir)
	hostAudit(t, r)
	testkeys.Write(t, r.Path(proofDir+"/simplify_state.json"), proof.SimplifyState{SchemaVersion: proof.SimplifyStateSchema, Status: "pending", Attempted: true})
	signedEvent(t, r, proof.RunLedgerEntry{Event: "simplify_launch", Role: "compressor"})
	before := generationHashes(t, r)
	prefix := load(t, r.Path(ledgerPath))
	prepareInterruptedPolish(t, r)
	c.check(t, r, 5, 4, "") // readers must not accept the torn swap
	var meta RunMeta
	c.run(t, r, 0, &meta, "proof-run", "--recover")
	if meta.Status != proved || meta.WavesUsed != baseline.WavesUsed || !maps.Equal(before, generationHashes(t, r)) {
		t.Fatal("recovery did not preserve the exact proved generation", meta)
	}
	log := load(t, r.Path(ledgerPath))
	entries := engineLedger(t, r)
	if !bytes.HasPrefix(log, prefix) || len(entries) != 4 || entries[2].Event != "simplify_rollback" || entries[3].Event != "recovery_preserved_proved" {
		t.Fatal("wrong recovery suffix", entries)
	}
	assertAbsent(t, r.Path(proofDir+"/.commit_prev"), r.Path(proofDir+"/.commit_staged"), r.Path(proofDir+"/.commit_journal.json"))
	c.run(t, r, 0, &meta, "proof-run", "--recover")
	if !bytes.Equal(log, load(t, r.Path(ledgerPath))) {
		t.Fatal("recovery repeated work")
	}
	c.check(t, r, 5, 0, "")
}

func (c hostCLI) historicalBSU(t *testing.T) {
	r := sample(t)
	const dir = "../paper/testdata/bsu_t1/"
	goal := load(t, dir+"Challenge.lean")
	r.Put(t, admission.ChallengePath, goal)
	r.P.RunID, r.P.ProblemID = "historical-bsu-t1", "bsu-t1-noisy-adr"
	r.P.Title, r.P.Statement = "BSU T-1", "Transition ratio for the noisy affine decision rule."
	r.P.TargetDecl, r.P.ChallengeDecl = "Solution.transitionGoal", "Challenge.transitionGoal"
	r.P.CanonicalParams = map[string]any{"challenge_decl": r.P.ChallengeDecl}
	r.P.ChallengeSHA256 = digest(goal)
	extracts := fmt.Sprintf("canonical_id: doi:10.1234/one\nsource_pdf_sha256: %s\nverified_pages: [3, 4]\n%s\n\n- DOI `10.1234/two`. Physical pp. 8–10, SHA-256 `%s`. Other evidence.\n", digest([]byte("one")), v3Quote, digest([]byte("two")))
	r.Put(t, admission.ExtractsPath, []byte(extracts))
	r.Rebind(t)
	rec := c.legacy(t, r, load(t, dir+"Solution/Main.lean"))
	manifest := archive(t, r, r.P.TargetDecl)
	c.check(t, r, 5, 0, manifest)
	publishBSUHistory(t, r, rec)
	c.check(t, r, 7, 0, manifest)
	c.check(t, r, 7, 4, "")

	// Same owner, run ID, frozen challenge and Solution. Even when every v4
	// marker is stripped and historical metadata restored, the fresh kernel
	// receipt is not the historical receipt signed by the owner.
	other := *r
	other.Dir = t.TempDir()
	for _, dir := range []string{"01_intake", "02_novelty", "03_falsify"} {
		must(t, os.Mkdir(other.Path(dir), 0700))
		must(t, os.CopyFS(other.Path(dir), os.DirFS(r.Path(dir))))
	}
	trust := filepath.Dir(r.K.Config.PolicyPath)
	testkeys.Write(t, filepath.Join(trust, "clearance-policy.json"), r.K.P)
	var meta RunMeta
	c.run(t, &other, 0, &meta, "proof-import", "--source-run-dir", r.Dir, "--trust-dir", trust)
	c.check(t, &other, 5, 0, manifest)
	hostAudit(t, &other)
	if bytes.Equal(load(t, other.Path(auditPath)), load(t, r.Path(auditPath))) {
		t.Fatal("missing distinct fresh audit")
	}
	other.Put(t, legacyPath, load(t, r.Path(legacyPath)))
	must(t, os.Remove(other.Path(provenancePath)))
	c.check(t, &other, 7, 4, manifest)
	for _, name := range []string{ledgerPath, graphPath, falsifyPath, warningPath, obstructionPath, vaultPath, simplifyPath, proofDir + "/simplify_state.json"} {
		must(t, os.Remove(other.Path(name)))
	}
	for _, name := range []string{metaPath, guardPath} {
		other.Put(t, name, load(t, r.Path(name)))
	}
	if detail := c.check(t, &other, 7, 4, manifest); !strings.Contains(detail, "legacy source identity mismatch") {
		t.Fatal("expected rejection of borrowed audit binding", detail)
	}
	c.check(t, &other, 7, 4, "")
}

// Build historical v0.3-format signed C0 and PC records for these exact BSU
// bytes. The paper, page renderings and votes are fixtures, not live reviews.
func publishBSUHistory(t *testing.T, r *runfixture.Run, rec verifier.Receipt) {
	root, err := openDir(r.Dir)
	must(t, err)
	defer root.Close()
	profile, err := paper.AnalyzeProof(root, rec)
	must(t, err)
	f := &paperFixture{Run: r, t: t, profile: profile, n: 1}
	f.mode = paper.ModeDecision{SchemaVersion: paper.ModeDecisionSchema, VenueProfile: "math-optimization", ProofProfileSHA256: f.json(v3Profile, profile),
		Family: "openai", Model: v3OpenAI, SessionID: "router", Mode: paper.FullProof, Rationale: "Show the transition calculation in full.", ProofAllocation: paper.ProofAllocation{MainText: []string{rec.ResolvedProofDecl}}}
	q := fixtureRound{paperFixture: f, last: true, dir: roundDir(1)}
	q.changeStatement = func(a *paper.StatementAudit) {
		for _, decl := range profile.Declarations {
			if decl.Name == rec.ResolvedProofDecl {
				e := &a.Entries[0]
				e.LeanLineStart, e.LeanLineEnd = decl.LineStart, decl.LineEnd
				e.VacuousnessWitness = "Take rho=2, delta=1."
			}
		}
	}
	q.build()
	tex := bytes.Replace(load(t, r.Path(texPath)), []byte("Every natural number equals itself."),
		[]byte(`For $0<\delta<\rho$, the noisy ADR ratio at $U=\rho-\delta$ is $(3\rho-\delta)/(\rho+\delta)$.`), 1)
	lint := artifact[paper.PDFVisualLint](t, r, v3Lint)
	lint.PaperTeXSHA256 = q.put(texPath, tex)
	q.json(v3Lint, lint)
	q.seal(lint, nil, nil)
	q.reviewed = q.bindings
	for _, path := range []string{texPath, v3Lint, v3Bib, buildPath, v3Contour} {
		q.put(q.dir+"snapshot/"+filepath.Base(path), load(t, r.Path(path)))
	}
	q.publishRound()
}
