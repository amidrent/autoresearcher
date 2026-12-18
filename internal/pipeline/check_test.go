package pipeline

import (
	"bytes"
	"context"
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/v6/verifier"
)

func TestAcyclicHandoffs(t *testing.T) {
	t.Parallel()
	r := v3Fixture(t, roundCase{})
	runCheck(t, r, 7, 0, "")
	// Check the exact frontier: a bad artifact matters only at its handoff.
	for _, path := range []string{decisionPath, buildPath, auditPath, guardPath} {
		r.Put(t, path, nil)
	}
	runCheck(t, r, 3, 0, "")
	runCheck(t, r, 4, 4, "")
	r.Put(t, admission.ReceiptPath, nil)
	runCheck(t, r, 2, 0, "")
	r.Put(t, admission.ClearancePath, nil)
	runCheck(t, r, 2, 2, "")
	runCheck(t, r, 1, 0, "")
	r.Put(t, admission.ExtractsPath, nil)
	runCheck(t, r, 1, 1, "")
}

func TestHoldsAndForgedAdmission(t *testing.T) {
	t.Parallel()
	r := proofFixture(t)
	r.P.StructuredCriteria.MathlibReadiness.Score--
	r.WriteProblem(t)
	card, err := admission.Admit(r.Dir, r.K.Config.PolicyPath)
	must(t, err)
	if card.Verdict != admission.Hold {
		t.Fatal(card)
	}
	runCheck(t, r, 3, 0, "")
	runCheck(t, r, 4, 3, "")
	card.Verdict = admission.Admitted
	testkeys.Write(t, r.Path(admission.ScorecardPath), card)
	runCheck(t, r, 4, 3, "")
	r.R.Signature[0] ^= 1
	testkeys.Write(t, r.Path(admission.ReceiptPath), r.R)
	_, err = admission.Admit(r.Dir, r.K.Config.PolicyPath)
	must(t, err)
	runCheck(t, r, 3, 3, "")
}

func TestArchiveIsNotAdmission(t *testing.T) {
	t.Parallel()
	r := legacyComplete(t)
	before := load(t, r.Path(admission.ScorecardPath))
	valid := archive(t, r, r.P.TargetDecl)
	var env novelty.ArchiveEnvelope
	must(t, novelty.Decode(load(t, valid), &env))
	pinArchive(t, r, env.Manifest)
	launch := checkedProof(t, r)
	must(t, launch.freshClearance())
	// The receipt timestamp now appears to be inside the expired signed TTL.
	forged := artifact[verifier.Receipt](t, r, auditPath)
	old := time.Now().UTC().Add(-48 * time.Hour)
	forged.TimestampUTC = old.Add(time.Minute).Format(time.RFC3339)
	r.B.Sweep.CheckedAt, r.B.Vote.CheckedAt = old.Format(time.RFC3339), old.Format(time.RFC3339)
	r.K.Sign(&r.B)
	testkeys.Write(t, r.Path(admission.ClearancePath), r.B)
	if launch.freshClearance() == nil {
		t.Fatal("clearance expired during setup but launch remained enabled")
	}
	original := load(t, r.Path(auditPath))
	testkeys.Write(t, r.Path(auditPath), forged)
	runCheck(t, r, 7, 2, "")
	runCheck(t, r, 5, 4, valid) // stale historical receipt commitment
	attestFixture(t, r)
	runCheck(t, r, 5, 0, valid)
	r.Put(t, auditPath, original)
	attestFixture(t, r)
	runCheck(t, r, 7, 0, valid)
	runCheck(t, r, 3, 2, archive(t, r, "other"))
	env.Signature[0] ^= 1
	testkeys.Write(t, valid, env)
	runCheck(t, r, 3, 2, valid)
	testkeys.Write(t, valid, env.Manifest)
	runCheck(t, r, 3, 2, valid)
	if !bytes.Equal(load(t, r.Path(admission.ScorecardPath)), before) {
		t.Fatal("historical replay rewrote live admission")
	}
	card, err := admission.Evaluate(r.Dir, r.K.Config.PolicyPath)
	must(t, err)
	if card.Admitted() {
		t.Fatal("expired live admission")
	}
	if err := os.RemoveAll(r.Path(proofDir)); err != nil {
		t.Fatal(err)
	}
	must(t, os.RemoveAll(r.Path(verifyDir)))
	_, err = ProofRun(t.Context(), proofOptions(r, "touch started"))
	if err == nil || !strings.Contains(err.Error(), "expired") {
		t.Fatalf("expired proof error = %v", err)
	}
	assertAbsent(t, r.Path("started"), r.Path(proofDir))
}

// Prove that novelty's legacy policy-pinned branch really accepts these bare
// bytes, so Stage 2's stronger signed-envelope precheck is the rejecting gate.
func pinArchive(t *testing.T, r *runfixture.Run, manifest novelty.ArchiveManifest) {
	t.Helper()
	bare := filepath.Join(t.TempDir(), "bare.json")
	testkeys.Write(t, bare, manifest)
	r.K.P.ArchiveManifestSHA256 = digest(load(t, bare))
	testkeys.Write(t, r.K.Config.PolicyPath, r.K.P)
	r.B.Sweep.PolicySHA256, r.B.Vote.PolicySHA256 = r.K.P.Digest(), r.K.P.Digest()
	r.K.Sign(&r.B)
	testkeys.Write(t, r.Path(admission.ClearancePath), r.B)
	cfg := novelty.Config{PolicyPath: r.K.Config.PolicyPath, Domain: r.P.DomainProfile, ReplayArchive: true, ArchiveManifest: bare}
	auth, err := novelty.RequireClearance(t.Context(), novelty.Request{Config: cfg, Track: r.P.Track, Kind: novelty.Lean,
		Path: r.Path(admission.ChallengePath), TargetDecl: r.P.TargetDecl, VerifyOnly: true})
	must(t, err)
	if !auth.Archive() {
		t.Fatal("policy pin control was not authorized")
	}
	runCheck(t, r, 2, 2, bare)
}

func assertAbsent(t testing.TB, names ...string) {
	t.Helper()
	for _, name := range names {
		if _, err := os.Lstat(name); !errors.Is(err, fs.ErrNotExist) {
			t.Fatalf("unexpected output %s: %v", name, err)
		}
	}
}

func TestEarlyGateTampering(t *testing.T) {
	t.Parallel()
	r := sample(t)
	r.P.BudgetCap.MaxWallMinutes++
	r.WriteProblem(t)
	runCheck(t, r, 1, 1, "")
	r.P.BudgetCap.MaxWallMinutes--
	r.P.Title += " changed"
	r.WriteProblem(t)
	runCheck(t, r, 2, 2, "")
	r.P.Title = r.B.Manifest.Title
	r.WriteProblem(t)
	r.B.SweepSignature[0] ^= 1
	testkeys.Write(t, r.Path(admission.ClearancePath), r.B)
	runCheck(t, r, 2, 2, "")
	r.K.P.AllowedRedTeamFamilies = []string{"google"}
	testkeys.Write(t, r.K.Config.PolicyPath, r.K.P)
	r.Rebind(t)
	runCheck(t, r, 2, 2, "")
	r.K.P.AllowedRedTeamFamilies = []string{"google", "openai"}
	testkeys.Write(t, r.K.Config.PolicyPath, r.K.P)
	blocked := []byte(challenge + "\nlemma D1 : True := trivial\n")
	r.Put(t, admission.ChallengePath, blocked)
	r.P.ChallengeSHA256 = digest(blocked)
	r.Rebind(t)
	runCheck(t, r, 2, 2, "")
}

func TestGuardEvidence(t *testing.T) {
	t.Parallel()
	r := proofFixture(t)
	stage := checkedProof(t, r)
	m := artifact[RunMeta](t, r, metaPath)
	for _, update := range []func(*RunMeta){
		func(m *RunMeta) { m.Status = barrier }, func(m *RunMeta) { m.Status = "unknown" },
		func(m *RunMeta) { m.ProverFamily = "openai" }, func(m *RunMeta) { m.WavesUsed++ },
		func(m *RunMeta) { m.WallMinutes = 241 }, func(m *RunMeta) { m.WallMinutes = -1 },
	} {
		changed := m
		update(&changed)
		testkeys.Write(t, r.Path(metaPath), changed)
		if stage.proof() == nil {
			t.Fatal("invalid run metadata accepted", changed)
		}
	}
	testkeys.Write(t, r.Path(metaPath), m)
	must(t, os.Remove(r.Path(mainPath)))
	if stage.proof() == nil {
		t.Fatal("proved without solutions")
	}
	m.Status = exhausted
	testkeys.Write(t, r.Path(metaPath), m)
	if stage.proof() == nil {
		t.Fatal("changed a signed proved run to exhausted")
	}
	// Exercise the existing controller's stopped-run contract on a fresh,
	// independent run, not by overwriting a signed verified generation.
	r = sample(t)
	must(t, os.Mkdir(r.Path(proofDir), 0700))
	m = RunMeta{Status: exhausted, ProverFamily: r.P.ProverFamily, WavesUsed: 1}
	testkeys.Write(t, r.Path(guardPath), GuardState{WavesCompleted: 1})
	testkeys.Write(t, r.Path(metaPath), m)
	stage = checkedProof(t, r)
	must(t, stage.proof())
	if stage.audit() == nil {
		t.Fatal("exhausted proof passed stage 5")
	}
	moonshot(t, r)
	stage.problem = r.P
	m.Status, m.WallMinutes = barrier, 1
	testkeys.Write(t, r.Path(metaPath), m)
	r.Put(t, barrierPath, []byte("\t "))
	if stage.proof() == nil {
		t.Fatal("empty barrier accepted")
	}
	r.Put(t, barrierPath, []byte("A measured barrier."))
	runCheck(t, r, 5, 5, "")
}

func TestRealReceiptContract(t *testing.T) {
	t.Parallel()
	f := proofFixture(t)
	r := checkedProof(t, f)
	must(t, r.audit())
	for name, mutate := range map[string]func(*verifier.Receipt){
		"schema":        func(v *verifier.Receipt) { v.SchemaVersion = "ar-v6.audit.v2" },
		"rejected":      func(v *verifier.Receipt) { v.Status = "rejected" },
		"failed":        func(v *verifier.Receipt) { v.FailureCode = "COMPILE_ERROR" },
		"archival":      func(v *verifier.Receipt) { v.Outcome = "archive_replay" },
		"other outcome": func(v *verifier.Receipt) { v.Outcome = "self_verified" },
		"sandbox":       func(v *verifier.Receipt) { v.SandboxEnforced = false },
		"backend":       func(v *verifier.Receipt) { v.SandboxBackend = "bwrap" },
		"comparator":    func(v *verifier.Receipt) { v.ComparatorPass = false },
		"checker":       func(v *verifier.Receipt) { v.LeancheckerPass = false },
		"sorry":         func(v *verifier.Receipt) { v.SorryCount++ },
		"axiom":         func(v *verifier.Receipt) { v.Axioms = []string{"sorryAx"} },
		"challenge":     func(v *verifier.Receipt) { v.ChallengeSHA256 = strings.Repeat("0", 64) },
		"path":          func(v *verifier.Receipt) { v.ChallengePath = "../Challenge.lean" },
		"goal":          func(v *verifier.Receipt) { v.ResolvedGoalDecl = "" },
		"challengeDecl": func(v *verifier.Receipt) { v.ChallengeDecl = "Other.reflexive" },
		"target":        func(v *verifier.Receipt) { v.TargetDecl = "other" },
		"namespace":     func(v *verifier.Receipt) { v.ResolvedProofDecl = "Main.reflexive" },
		"declaration":   func(v *verifier.Receipt) { v.ResolvedProofDecl = "Solution.Wrong.reflexive" },
		"empty":         func(v *verifier.Receipt) { v.SolutionFiles = nil },
		"duplicate":     func(v *verifier.Receipt) { v.SolutionFiles = append(v.SolutionFiles, v.SolutionFiles[0]) },
		"loc":           func(v *verifier.Receipt) { v.SolutionFiles[0].LOC++ },
		"escape":        func(v *verifier.Receipt) { v.SolutionFiles[0].Path = "Solution/../Main.lean" },
	} {
		t.Run(name, func(t *testing.T) {
			v := verified(f)
			mutate(&v)
			testkeys.Write(t, f.Path(auditPath), v)
			if err := r.audit(); err == nil {
				t.Fatal("accepted altered receipt")
			}
		})
	}
	v := verified(f)
	v.Axioms = []string{"propext", "Classical.choice", "Quot.sound"}
	valid, err := novelty.Canonical(v)
	must(t, err)
	for _, field := range []string{`"unknown":1,`, `"sorry_count":0,`} {
		f.Put(t, auditPath, append([]byte("{"+field), valid[1:]...))
		if r.audit() == nil {
			t.Fatal("open or ambiguous receipt schema")
		}
	}
	f.Put(t, auditPath, valid)
	must(t, r.audit())
	f.Put(t, mainPath, []byte(solution+"-- changed"))
	if err := r.audit(); err == nil || !strings.Contains(err.Error(), "solution hash mismatch") {
		t.Fatal("altered source not detected", err)
	}
	f.Put(t, mainPath, []byte(solution))
	must(t, os.Mkdir(f.Path(solutionDir+"/.hidden"), 0700))
	f.Put(t, solutionDir+"/.hidden/Extra.lean", []byte("def extra := 1"))
	if err := r.audit(); err == nil || !strings.Contains(err.Error(), "unexpected solution file") {
		t.Fatal("extra Lean file not detected", err)
	}
}

func checkedProof(t testing.TB, f *runfixture.Run) *run {
	t.Helper()
	root, err := openDir(f.Dir)
	must(t, err)
	t.Cleanup(func() { root.Close() })
	r := &run{root: root, policyPath: f.K.Config.PolicyPath}
	must(t, r.intake())
	must(t, r.proof())
	return r
}

func TestNoAliases(t *testing.T) {
	t.Parallel()
	f := legacyComplete(t)
	r := checkedArchiveProof(t, f)
	must(t, r.audit())
	must(t, r.paper())
	for name, check := range map[string]func() error{
		admission.ChallengePath: r.intake, admission.ClearancePath: func() error { return r.clearance(t.Context(), "") },
		admission.ReceiptPath: func() error { return r.scorecard(true) }, mainPath: r.proof,
		auditPath: r.audit, metric: r.paper, refereeReport: r.referee,
	} {
		t.Run(name, func(t *testing.T) {
			outside := filepath.Join(t.TempDir(), "elsewhere")
			must(t, os.Rename(f.Path(name), outside))
			must(t, os.Symlink(outside, f.Path(name)))
			if check() == nil {
				t.Fatal("accepted artifact symlink")
			}
			must(t, os.Rename(outside, f.Path(name)))
		})
	}
	must(t, os.Link(f.Path(auditPath), filepath.Join(t.TempDir(), "alias")))
	if r.audit() == nil {
		t.Fatal("accepted hardlinked receipt")
	}
	must(t, os.Rename(f.Path(solutionDir), f.Path("moved")))
	must(t, os.Symlink(f.Path("moved"), f.Path(solutionDir)))
	if r.proof() == nil {
		t.Fatal("accepted in-run directory symlink")
	}
	link := filepath.Join(t.TempDir(), "run-link")
	must(t, os.Symlink(f.Dir, link))
	if root, err := openDir(link); err == nil {
		root.Close()
		t.Fatal("symlinked run accepted")
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := Check(ctx, CheckOptions{RunDir: f.Dir, ThroughStage: 1}); !errors.Is(err, context.Canceled) {
		t.Fatal(err)
	}
}
