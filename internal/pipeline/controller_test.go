package pipeline

import (
	"context"
	"database/sql"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"strconv"
	"strings"
	"sync/atomic"
	"syscall"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
)

func proofOptions(r *runfixture.Run, command string) ProofOptions {
	o := ProofOptions{RunDir: r.Dir, PolicyPath: r.K.Config.PolicyPath, WorkerCmd: command, PollInterval: 5 * time.Millisecond}
	if r.P.Mode == admission.Moonshot {
		o.StrategistFamily = "google"
	}
	return o
}

const runaway = `set -eu
trap '' TERM
echo $$ > leader
sleep 120 & echo $! > child
wave() {
    printf '{"waves_completed":%d}' "$1" > wave.tmp
    mv wave.tmp 04_proof/wave_state.json
}
`

func dead(t *testing.T, r *runfixture.Run) {
	t.Helper()
	for _, file := range []string{"leader", "child"} {
		pid, err := strconv.Atoi(strings.TrimSpace(string(load(t, r.Path(file)))))
		must(t, err)
		deadline := time.Now().Add(time.Second)
		for !errors.Is(syscall.Kill(pid, 0), syscall.ESRCH) {
			// A sandbox PID 1 need not reap a killed grandchild immediately.
			stat, _ := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
			if strings.Contains(string(stat), ") Z ") {
				break
			}
			if time.Now().After(deadline) {
				t.Fatalf("%s process %d still live", file, pid)
			}
			time.Sleep(time.Millisecond)
		}
	}
}

func expectStop(t *testing.T, r *runfixture.Run, meta RunMeta, err error) GuardState {
	t.Helper()
	want := exhausted
	if r.P.Mode == admission.Moonshot {
		want = barrier
	}
	if !errors.Is(err, ErrGuardStop) || meta.Status != want || !reflect.DeepEqual(meta, artifact[RunMeta](t, r, metaPath)) {
		t.Fatalf("incorrect guard result: %+v, %v", meta, err)
	}
	dead(t, r)
	checkTestProvenance(t, r, want)
	assertAbsent(t, r.Path(auditPath))
	return artifact[GuardState](t, r, guardPath)
}

func checkTestProvenance(t *testing.T, r *runfixture.Run, status string) {
	t.Helper()
	p, err := proof.VerifyProvenance(r.Dir, r.K.P)
	must(t, err)
	if p.Authoritative || p.Status != status || p.RunID != r.P.RunID {
		t.Fatal("invalid test authority", p)
	}
	runCheck(t, r, 5, 4, "")
	if status == proved {
		root, err := openDir(r.Dir)
		must(t, err)
		defer root.Close()
		stage := &run{root: root, policyPath: r.K.Config.PolicyPath, meta: artifact[RunMeta](t, r, metaPath)}
		must(t, stage.intake())
		must(t, stage.audit())
	} else {
		must(t, checkBarrier(load(t, r.Path(barrierPath))))
	}
}

func TestPollTicksNeverChargeAndWallKillsGroup(t *testing.T) {
	t.Parallel()
	r := sample(t)
	moonshot(t, r)
	cmd := runaway + `echo 'theorem unfinished : True := by sorry' > 04_proof/Solution/Main.lean
sleep 0.1
grep -q '"waves_completed":0' 04_proof/guard_state.json
grep -q '"consecutive_stall_waves":0' 04_proof/guard_state.json
touch survived_polls
wait`
	o := proofOptions(r, cmd)
	o.TelemetryDB = filepath.Join(t.TempDir(), "guard.db")
	start := time.Now()
	m, err := proofRun(t.Context(), o, verifier.Verify, 400*time.Millisecond)
	if time.Since(start) < 400*time.Millisecond {
		t.Fatal("wall limit charged prematurely")
	}
	g := expectStop(t, r, m, err)
	if g.WavesCompleted != 0 || g.ConsecutiveStallWaves != 0 || m.WavesUsed != 0 {
		t.Fatal(g)
	}
	must(t, fileExists(r.Path("survived_polls")))
	assertAbsent(t, strings.TrimSuffix(o.TelemetryDB, ".db")+".jsonl")
	report := string(load(t, r.Path(barrierPath)))
	for _, want := range []string{"elapsed:", "waves_used: 0", "sorry_count: 1", "forbidden:", "last_verifier_failure_code:", "last_verifier_failure_detail:"} {
		if !strings.Contains(report, want) {
			t.Fatal(report)
		}
	}
}

func fileExists(path string) error {
	_, err := os.Stat(path)
	return err
}

func TestConfirmedWavesResetStallAndStreamTelemetry(t *testing.T) {
	t.Parallel()
	r := sample(t)
	r.P.BudgetCap.MaxWaves = 3
	admit(t, r)
	must(t, os.MkdirAll(r.Path(solutionDir), 0700))
	r.Put(t, mainPath, []byte("sorry sorry sorry"))
	cmd := runaway + `wave 1
until grep -q '"waves_completed":1' 04_proof/guard_state.json; do sleep 0.01; done
wave 1
sleep 0.1
grep -q '"consecutive_stall_waves":1' 04_proof/guard_state.json
echo 'sorry sorry' > main.tmp
mv main.tmp 04_proof/Solution/Main.lean
wave 2
until grep -q '"waves_completed":2' 04_proof/guard_state.json; do sleep 0.01; done
grep -q '"consecutive_stall_waves":0' 04_proof/guard_state.json
wave 3
wait`
	o := proofOptions(r, cmd)
	o.TelemetryDB = filepath.Join(t.TempDir(), "guard.db")
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	m, err := ProofRun(ctx, o)
	g := expectStop(t, r, m, err)
	if g != (GuardState{WavesCompleted: 3, ConsecutiveStallWaves: 1, BestSorryCount: 2}) {
		t.Fatalf("wrong wave accounting %+v", g)
	}
	must(t, checkBarrier(load(t, r.Path(barrierPath))))
	db, err := sql.Open("sqlite", o.TelemetryDB)
	must(t, err)
	defer db.Close()
	var events string
	must(t, db.QueryRow(`SELECT group_concat(source || ':' || wave || ':' || sorry_before || '>' || sorry_after, ',' ORDER BY id) FROM lemma_events`).Scan(&events))
	if events != "proof_guard:1:3>3,proof_guard:2:3>2,proof_guard:3:2>2" {
		t.Fatal(events)
	}
}

func TestStallPreservesAgentBarrier(t *testing.T) {
	t.Parallel()
	r := sample(t)
	moonshot(t, r)
	cmd := runaway + `echo 'Unresolved dependency.' > 04_proof/BARRIER_REPORT.md
wave 1
wait`
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	m, err := ProofRun(ctx, proofOptions(r, cmd))
	g := expectStop(t, r, m, err)
	if g.ConsecutiveStallWaves != 1 || g.WavesCompleted != 1 || !strings.HasSuffix(string(load(t, r.Path(barrierPath))), "\n> Unresolved dependency.\n") {
		t.Fatal(g)
	}
}

func TestVerifierCannotBlockEnforcement(t *testing.T) {
	t.Parallel()
	for _, limit := range []string{"waves", "wall"} {
		t.Run(limit, func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			cmd := runaway + "printf %s " + shellArg(solution) + " > " + mainPath + "\n"
			if limit == "waves" {
				r.P.BudgetCap.MaxWaves = 1
				admit(t, r)
				cmd += "until test -f checking; do sleep 0.01; done\nwave 1\n"
			}
			var called atomic.Bool
			verify := func(ctx context.Context, opts verifier.Options) (verifier.Receipt, error) {
				called.Store(true)
				if err := os.WriteFile(r.Path("checking"), nil, 0600); err != nil {
					return verifier.Receipt{}, err
				}
				<-ctx.Done()
				return verifier.Receipt{}, ctx.Err()
			}
			m, err := proofRun(t.Context(), proofOptions(r, cmd+"wait"), verify, 450*time.Millisecond)
			g := expectStop(t, r, m, err)
			if !called.Load() || (limit == "waves") != (g.WavesCompleted == 1) {
				t.Fatal(g)
			}
		})
	}
}

func TestEarlyProofUsesVerifierAndTerminates(t *testing.T) {
	t.Parallel()
	r := sample(t)
	admit(t, r)
	o := proofOptions(r, runaway+"printf %s "+shellArg(solution)+" > "+mainPath+"\nwait")
	o.LeanRoot = t.TempDir()
	var calls atomic.Int32
	verify := func(ctx context.Context, opts verifier.Options) (verifier.Receipt, error) {
		calls.Add(1)
		if opts.LeanRoot != o.LeanRoot || opts.SolutionPath != r.Path(solutionDir) || opts.Clearance.ReplayArchive || opts.TargetDecl != r.P.TargetDecl {
			return verifier.Receipt{}, errors.New("bad options")
		}
		_, err := opts.Preflight(ctx)
		return verified(r), err
	}
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	m, err := proofRun(ctx, o, verify, time.Minute)
	must(t, err)
	if m.Status != proved || m.WavesUsed != 0 || calls.Load() != 1 {
		t.Fatal(m, calls.Load())
	}
	dead(t, r)
	checkTestProvenance(t, r, proved)
	if _, err := ProofRun(ctx, o); err == nil {
		t.Fatal("reused a finished run")
	}
}

func TestVerifierFailureIsNotProof(t *testing.T) {
	t.Parallel()
	r := sample(t)
	moonshot(t, r)
	cmd := runaway + `echo 'def stub := 0' > 04_proof/Solution/Main.lean
wait`
	var calls atomic.Int32
	verify := func(context.Context, verifier.Options) (verifier.Receipt, error) {
		calls.Add(1)
		return verifier.Receipt{Status: "rejected", FailureCode: "STATEMENT_DRIFT", FailureDetail: "missing theorem"}, errors.New("reject")
	}
	m, err := proofRun(t.Context(), proofOptions(r, cmd), verify, 300*time.Millisecond)
	expectStop(t, r, m, err)
	text := string(load(t, r.Path(barrierPath)))
	if calls.Load() != 1 || !strings.Contains(text, "STATEMENT_DRIFT") || !strings.Contains(text, "missing theorem") {
		t.Fatal(calls.Load(), text)
	}
}

func TestWorkerFailuresAndAdmissionFence(t *testing.T) {
	t.Parallel()
	r := sample(t)
	o := proofOptions(r, "touch started")
	r.P.StructuredCriteria.PublicationFit.Score--
	r.WriteProblem(t)
	card, err := admission.Admit(r.Dir, r.K.Config.PolicyPath)
	must(t, err)
	if _, err := ProofRun(t.Context(), o); err == nil {
		t.Fatal("HOLD launched")
	}
	card.Verdict = admission.Admitted
	testkeys.Write(t, r.Path(admission.ScorecardPath), card)
	if _, err := ProofRun(t.Context(), o); err == nil {
		t.Fatal("forged admission launched")
	}
	assertAbsent(t, r.Path("started"), r.Path(proofDir))
	r.P.StructuredCriteria.PublicationFit.Score++
	admit(t, r)
	must(t, os.Symlink(t.TempDir(), r.Path(proofDir)))
	if _, err := ProofRun(t.Context(), o); err == nil {
		t.Fatal("unsafe output path")
	}
	assertAbsent(t, r.Path("started"))
	for _, cmd := range []string{"exit 1", `echo '{"waves_completed":-1}' > 04_proof/wave_state.json; exec sleep 30`} {
		f := sample(t)
		admit(t, f)
		ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
		_, err := ProofRun(ctx, proofOptions(f, cmd))
		cancel()
		if err == nil || errors.Is(err, ErrGuardStop) || errors.Is(err, context.DeadlineExceeded) {
			t.Fatal(err)
		}
		assertAbsent(t, f.Path(metaPath))
	}
}

func TestTighteningFinalizesGuardAndSyncsHints(t *testing.T) {
	t.Parallel()
	r := sample(t)
	admit(t, r)
	r.Put(t, hintLog, []byte(`{"hint_id":"H1","status":"queued","body":"use compactness"}`+"\n"))
	// The launch inbox is delivered at wave 0, before the first completion.
	cmd := runaway + `umask 077
grep -q compactness 04_proof/hints_inbox.json
printf '%s\n' '{"hint_id":"H1","wave":0,"ts_utc":"2026-12-01T01:00:00Z"}' >> 04_proof/hints_ack.jsonl
until grep -q acknowledged hints.jsonl; do sleep 0.01; done
wave 1
wait`
	o := proofOptions(r, cmd)
	o.MaxWavesOverride = 1
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()
	m, err := ProofRun(ctx, o)
	g := expectStop(t, r, m, err)
	if g.WavesCompleted != 1 || m.WavesUsed != 1 || string(load(t, r.Path(hintInbox))) != "[]" {
		t.Fatal(g, m)
	}
}

func TestStudioLimitsAndContextReachFastPass(t *testing.T) {
	r := sample(t)
	admit(t, r)
	root, err := openDir(r.Dir)
	must(t, err)
	defer root.Close()
	h := HintEvent{HintID: "h1", Status: "queued", Body: "Use reflexivity", ActorLogin: "advisor",
		Context: &HintContext{Anchor: "Challenge.lean#L1", RevisionSHA256: r.P.ChallengeSHA256}}
	must(t, AppendHint(root, h))
	h.Status = "delivered"
	svc := testServices(t, r)
	svc.actor = func(_ context.Context, req runnerRequest) ([]byte, error) {
		var got []HintEvent
		if req.Role != "formalizer" || req.TimeoutSec < 1 || req.TimeoutSec > 60 ||
			novelty.Decode(req.Evidence[hintInbox], &got) != nil || !reflect.DeepEqual(got, []HintEvent{h}) {
			return nil, errors.New("incorrect Fast Pass limits or Studio snapshot")
		}
		return []byte(`{}`), nil
	}
	o := proofOptions(r, "")
	o.MaxWavesOverride, o.MaxWallMinutesOverride = 1, 1
	m, err := runEngine(t.Context(), o, svc, time.Minute)
	if !errors.Is(err, ErrGuardStop) || m.Status != exhausted || m.Stage4Mode != fastPass {
		t.Fatal(m, err)
	}
	assertEpochs(t, r, 1, 1)
	assertACK(t, r, h.HintID, fastPassSource)
	if got := artifact[admission.Problem](t, r, admission.ProblemPath); got.BudgetCap != r.P.BudgetCap {
		t.Fatal("override changed intake")
	}
	runCheck(t, r, 4, 0, "")
}

func TestStudioOverrideCannotMaskReadmission(t *testing.T) {
	r := sample(t)
	admit(t, r)
	o := proofOptions(r, "")
	o.MaxWavesOverride = 1
	svc := testServices(t, r)
	svc.published = func(event string) error {
		if event == "intake" {
			r.P.BudgetCap.MaxWaves-- // different valid intake, same effective cap
			admit(t, r)
		}
		return nil
	}
	if _, err := runEngine(t.Context(), o, svc, time.Minute); err == nil || !strings.Contains(err.Error(), "proof admission changed") {
		t.Fatal("did not reject changed intake before worker launch", err)
	}
	assertAbsent(t, r.Path(fastPassHints), r.Path(provenancePath))
}

func TestNegativeBudgetOverridesRejected(t *testing.T) {
	for _, o := range []ProofOptions{{MaxWallMinutesOverride: -1}, {MaxWavesOverride: -1}} {
		if _, err := (run{}).tighten(o); err == nil {
			t.Fatal("accepted negative budget")
		}
	}
}

func TestTightenedMoonshotStopsWithBarrier(t *testing.T) {
	t.Parallel()
	r := sample(t)
	moonshot(t, r)
	o := proofOptions(r, runaway+"echo 'sorry' > 04_proof/Solution/Main.lean\nwave 1\nwait")
	o.MaxWavesOverride = 1
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()
	m, err := ProofRun(ctx, o)
	g := expectStop(t, r, m, err)
	if g.ConsecutiveStallWaves != 0 || m.Status != barrier || m.WavesUsed != 1 {
		t.Fatal(m, g)
	}
	must(t, fileExists(r.Path(barrierPath)))
}

func TestTightenedWallStop(t *testing.T) {
	t.Parallel()
	r := sample(t)
	admit(t, r)
	o := proofOptions(r, runaway+"wait")
	o.MaxWallMinutesOverride = 1
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()
	m, err := proofRun(ctx, o, verifier.Verify, 350*time.Millisecond)
	g := expectStop(t, r, m, err)
	if g.WavesCompleted != 0 || m.WallMinutes != 1 {
		t.Fatal(g, m)
	}
}

func TestHerdrTransport(t *testing.T) {
	// Exercise launch, standalone delivery, session rotation and cleanup without
	// contacting real Herdr or a model. The terminal's turn never advances.
	for _, family := range []string{"google", "openai"} {
		t.Run(family, func(t *testing.T) {
			r := sample(t)
			if family == "openai" {
				r.P.ProverFamily, r.P.ProverModel, r.P.ReviewerFamily = family, "gpt-6.3-astra-persistent", "google"
				r.Rebind(t)
			}
			admitMoonshot(t, r)
			bin := fakeHerdr(t, r.Dir, family == "openai")
			o := proofOptions(r, "")
			o.LeanRoot = filepath.Join(t.TempDir(), `Lean "root" ' \ $(printf wrong); end`)
			ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
			defer cancel()
			// Exercise the legacy goal journal transport in isolation. The live
			// controller may only invoke the installed Domain A shims.
			c := testController(t, r)
			c.limit = time.Minute
			c.opts.LeanRoot = o.LeanRoot
			m, err := executeJournalFixture(ctx, c, o)
			if !errors.Is(err, ErrGuardStop) || m.Status != barrier || m.WavesUsed != 1 {
				t.Fatal(m, err)
			}
			checkDelivery(t, r, bin, o.LeanRoot)
			goal := string(load(t, filepath.Join(bin, "goal")))
			if !strings.Contains(goal, hintInbox) || !strings.Contains(goal, hintACK) {
				t.Fatal("missing boundary instructions")
			}
		})
	}
}
