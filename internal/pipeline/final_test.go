package pipeline

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/v6/verifier"
)

func TestStaleOutputBlocksLaunch(t *testing.T) {
	for _, stale := range []string{wavePath, auditPath, metaPath} {
		t.Run(stale, func(t *testing.T) {
			f := sample(t)
			must(t, os.Mkdir(f.Path(proofDir), 0700))
			must(t, os.Mkdir(f.Path(verifyDir), 0700))
			f.Put(t, stale, []byte(`{}`))
			root, err := openDir(f.Dir)
			must(t, err)
			defer root.Close()
			c := &controller{run: &run{root: root}}
			if c.freshForLaunch() == nil || c.prepare() == nil {
				t.Fatal("inherited a previous worker's output", stale)
			}
			assertAbsent(t, f.Path(guardPath))
		})
	}
}

func moonController(t *testing.T, maxWaves int) (*runfixture.Run, *controller) {
	t.Helper()
	f := sample(t)
	f.P.Mode = admission.Moonshot
	f.P.BudgetCap = admission.BudgetCap{MaxWallMinutes: 1, MaxWaves: maxWaves, StallWaves: 1, RequireBarrierArtifactOnStop: true}
	c := testController(t, f)
	c.limit = time.Minute
	c.verify = func(context.Context, verifier.Options) (verifier.Receipt, error) { return verified(f), nil }
	c.worker.stop = func() error { return nil }
	return f, c
}

func TestMoonshotThreeWaves(t *testing.T) {
	f, c := moonController(t, 3)
	wave := 0
	var stopped atomic.Bool
	c.worker.completed = func(context.Context) (int, error) { return wave, nil }
	c.worker.stop = func() error { stopped.Store(true); return nil }
	c.verify = func(context.Context, verifier.Options) (verifier.Receipt, error) {
		if !stopped.Load() {
			return verifier.Receipt{}, errors.New("model not stopped before kernel replay")
		}
		return verified(f), nil
	}
	for i, remaining := range []int{5, 2, 0} {
		wave++
		f.Put(t, mainPath, []byte(solution+strings.Repeat("sorry ", remaining)))
		done, err := c.observe(t.Context(), nil)
		must(t, err)
		if done != (i == 2) || stopped.Load() != done {
			t.Fatal(wave, done, stopped.Load())
		}
		want := GuardState{WavesCompleted: wave, BestSorryCount: remaining}
		if got := artifact[GuardState](t, f, guardPath); got != want {
			t.Fatal(got, want)
		}
	}
	assertProved(t, f, c, 3)
}

func assertProved(t *testing.T, f *runfixture.Run, c *controller, waves int) {
	t.Helper()
	m, err := c.success(time.Second)
	must(t, err)
	if m.Status != proved || m.WavesUsed != waves {
		t.Fatal(m)
	}
	if err := c.proof(); err == nil || !strings.Contains(err.Error(), "missing proof provenance") {
		t.Fatal("unsigned controller evidence acquired authority", err)
	}
	must(t, c.audit())
	assertAbsent(t, f.Path(barrierPath))
}

func TestMoonshotWaveTwoStall(t *testing.T) {
	t.Parallel()
	f := sample(t)
	moonshot(t, f)
	cmd := runaway + `echo 'sorry sorry sorry sorry sorry' > 04_proof/Solution/Main.lean
wave 1
until grep -q '"waves_completed":1' 04_proof/guard_state.json; do sleep 0.01; done
grep -q '"consecutive_stall_waves":0' 04_proof/guard_state.json
wave 2
wait`
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	meta, err := ProofRun(ctx, proofOptions(f, cmd))
	g := expectStop(t, f, meta, err)
	if g != (GuardState{WavesCompleted: 2, BestSorryCount: 5, ConsecutiveStallWaves: 1}) {
		t.Fatal(g)
	}
}

func TestWaveOneReadyBeforeFirstPoll(t *testing.T) {
	for _, maxWaves := range []int{1, 3} {
		f, c := moonController(t, maxWaves)
		f.Put(t, mainPath, []byte(solution))
		c.worker.completed = func(context.Context) (int, error) { return 1, nil }
		ctx, cancel := context.WithTimeout(t.Context(), 2*time.Second)
		err := c.monitor(ctx, time.Hour)
		cancel()
		must(t, err)
		if c.guard.ConsecutiveStallWaves != 0 {
			t.Fatal("wave 1 was a false stall")
		}
		assertProved(t, f, c, 1)
	}
}

func TestRejectedFinalWaveStopsAndReports(t *testing.T) {
	f, c := moonController(t, 1)
	c.verify = func(context.Context, verifier.Options) (verifier.Receipt, error) {
		return verifier.Receipt{Status: "rejected", FailureCode: "STATEMENT_DRIFT"}, errors.New("wrong type")
	}
	worker := runaway + "printf %s " + shellArg(solution) + " > " + mainPath + "\nwave 1\nwait"
	ctx, cancel := context.WithTimeout(t.Context(), 3*time.Second)
	defer cancel()
	meta, err := c.execute(ctx, proofOptions(f, worker))
	if !errors.Is(err, ErrGuardStop) || meta.Status != barrier || !strings.Contains(string(load(t, f.Path(barrierPath))), "STATEMENT_DRIFT") {
		t.Fatal(meta, err)
	}
	dead(t, f)
	assertAbsent(t, f.Path(auditPath))
}

// The very first observation sees a finished worker and a statically clean
// stub, so verification starts in finishAttempt, never in the polling loop.
func uncappedExit(t *testing.T) (*runfixture.Run, *controller) {
	t.Helper()
	f := sample(t)
	bin := fakeHerdr(t, f.Dir, false)
	t.Setenv("HC_REPLY", `{"state":"finished"}`)
	must(t, os.WriteFile(filepath.Join(bin, "proof"), []byte("def stub := 0\n"), 0600))
	c := testController(t, f)
	c.limit = 10 * time.Second
	return f, c
}

func TestUncappedExitRejectedStub(t *testing.T) {
	f, c := uncappedExit(t)
	c.verify = func(context.Context, verifier.Options) (verifier.Receipt, error) {
		return verifier.Receipt{Status: "rejected", FailureCode: "STATEMENT_DRIFT"}, errors.New("missing target")
	}
	meta, err := executeJournalFixture(t.Context(), c, ProofOptions{PollInterval: time.Hour})
	if err == nil || errors.Is(err, ErrGuardStop) || c.last.FailureCode != "STATEMENT_DRIFT" || !reflect.DeepEqual(meta, RunMeta{}) {
		t.Fatal("uncapped rejection misclassified", meta, err)
	}
	assertAbsent(t, f.Path(metaPath), f.Path(auditPath), f.Path(barrierPath))
}

func TestUncappedExitParentCanceledDuringVerification(t *testing.T) {
	f, c := uncappedExit(t)
	parent, cancel := context.WithCancel(t.Context())
	defer cancel()
	c.verify = func(ctx context.Context, _ verifier.Options) (verifier.Receipt, error) {
		cancel()
		<-ctx.Done()
		return verifier.Receipt{}, ctx.Err()
	}
	meta, err := executeJournalFixture(parent, c, ProofOptions{PollInterval: time.Hour})
	if !errors.Is(err, context.Canceled) || errors.Is(err, ErrGuardStop) || !reflect.DeepEqual(meta, RunMeta{}) {
		t.Fatal("uncapped cancellation misclassified", meta, err)
	}
	assertAbsent(t, f.Path(metaPath), f.Path(auditPath), f.Path(barrierPath))
}

func TestLocalExitReapsGroupBeforeVerification(t *testing.T) {
	f, c := moonController(t, 3)
	w, err := localWorker(c.root, runaway+"exit 0")
	must(t, err)
	select {
	case <-w.exited:
		dead(t, f) // before a later stop(), the descendant must already be gone
	case <-time.After(3 * time.Second):
		t.Fatal("worker did not exit")
	}
	must(t, w.stop())
	must(t, w.stop())
}

func TestWaveOneConcurrentKernelResult(t *testing.T) {
	for _, scenario := range []string{"queued result", "in flight", "stall", "worker exit"} {
		t.Run(scenario, func(t *testing.T) {
			f, c := moonController(t, 1)
			if scenario == "stall" {
				c.problem.BudgetCap.MaxWaves, c.baseline = 3, true
			}
			gate := make(chan struct{})
			release := sync.OnceFunc(func() { close(gate) })
			defer release()
			c.worker.stop = func() error { release(); return nil }
			var calls atomic.Int32
			c.verify = func(ctx context.Context, _ verifier.Options) (verifier.Receipt, error) {
				calls.Add(1)
				select {
				case <-gate:
					return verified(f), nil
				case <-ctx.Done():
					return verifier.Receipt{}, ctx.Err()
				}
			}
			ctx, cancel := context.WithTimeout(t.Context(), 3*time.Second)
			defer cancel()
			startAttempt(t, f, c, ctx)
			var result *verification
			if scenario == "queued result" {
				release()
				v := <-c.checking
				c.checking, result = nil, &v
			}
			wave := 1
			if scenario == "worker exit" {
				exit := make(chan struct{})
				close(exit)
				c.worker.exited, wave = exit, 0
			}
			c.worker.completed = func(context.Context) (int, error) { return wave, nil }
			done, err := c.observe(ctx, result)
			must(t, err)
			if !done || calls.Load() != 1 {
				t.Fatal(done, calls.Load())
			}
			assertProved(t, f, c, wave)
		})
	}
}

func startAttempt(t *testing.T, f *runfixture.Run, c *controller, ctx context.Context) {
	t.Helper()
	f.Put(t, mainPath, []byte(solution))
	initial, err := scan(c.root)
	must(t, err)
	c.update(initial)
	c.tryVerify(ctx)
	if c.checking == nil {
		t.Fatal("missing kernel attempt")
	}
}

func TestInFlightEditInvalidatesReceiptAndRetryCache(t *testing.T) {
	for _, revert := range []bool{false, true} {
		f, c := moonController(t, 3)
		c.worker.completed = func(context.Context) (int, error) { return 0, nil }
		started, release := make(chan struct{}), make(chan struct{})
		c.verify = func(context.Context, verifier.Options) (verifier.Receipt, error) {
			close(started)
			<-release
			if revert {
				return verifier.Receipt{Status: "rejected"}, errors.New("intermediate revision failed")
			}
			return verified(f), nil
		}
		startAttempt(t, f, c, t.Context())
		<-started
		f.Put(t, mainPath, []byte(solution+"-- intermediate\n"))
		if revert {
			_, err := c.observe(t.Context(), nil)
			must(t, err)
			f.Put(t, mainPath, []byte(solution))
		}
		close(release)
		v := <-c.checking
		c.checking = nil
		done, err := c.observe(t.Context(), &v)
		must(t, err)
		if done || !c.current.ready() {
			t.Fatal("stale verified receipt accepted")
		}
		assertAbsent(t, f.Path(auditPath))
		c.verify = func(context.Context, verifier.Options) (verifier.Receipt, error) { return verified(f), nil }
		c.tryVerify(t.Context())
		if c.checking == nil {
			t.Fatal("fingerprint permanently locked out", revert)
		}
		<-c.checking
	}
}
