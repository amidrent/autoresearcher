package pipeline

import (
	"context"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"syscall"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/telemetry"
	"autoresearcher/internal/v6/verifier"
)

// ProofOptions deliberately has no archive, clock or verifier override.
type ProofOptions struct {
	RunDir, PolicyPath, TelemetryDB, LeanRoot, WorkerCmd string
	RepoRoot, StrategistFamily, CredentialsEnv           string
	FastPassMinutes, MaxMidproofQueries                  int
	Recover, AllowColabProver                            bool
	PrivateHygieneHashesPath                             string
	PollInterval                                         time.Duration
	MaxWavesOverride, MaxWallMinutesOverride             int
}

var ErrGuardStop = errors.New("PROOF_GUARD_STOP")

type verifyFunc func(context.Context, verifier.Options) (verifier.Receipt, error)

type verification struct {
	receipt verifier.Receipt
	err     error
}

type controller struct {
	*run
	intakeCap admission.BudgetCap // original admission, before Studio execution limits
	store     *telemetry.Store
	worker    worker
	verify    verifyFunc
	opts      verifier.Options
	started   time.Time
	limit     time.Duration
	guard     GuardState
	baseline  bool
	current   screen
	last      verifier.Receipt
	attempt   string
	checking  <-chan verification
}

// ProofRun requires fresh, live admission for compute. Recovery can only
// tear down and seal an existing authenticated history, even after expiry.
func ProofRun(ctx context.Context, opts ProofOptions) (RunMeta, error) {
	verify := verifier.Verify
	if opts.WorkerCmd != "" {
		verify = verifyTestBatch
	}
	return proofRun(ctx, opts, verify, time.Minute)
}

// Even a non-authoritative local stress run must lease the real kernel.
func verifyTestBatch(ctx context.Context, o verifier.Options) (verifier.Receipt, error) {
	budget, err := proof.NewBudget()
	if err != nil {
		return verifier.Receipt{}, err
	}
	defer budget.Close()
	permit, err := budget.AcquireBatch(ctx)
	if err != nil {
		return verifier.Receipt{}, err
	}
	defer permit.Close()
	return verifier.Verify(ctx, o)
}

// The clock unit is injectable only by in-package tests. Production uses an
// actual monotonic deadline independent of poll frequency and verifier latency.
func proofRun(ctx context.Context, opts ProofOptions, verify verifyFunc, minute time.Duration) (RunMeta, error) {
	return runEngine(ctx, opts, engineServices{verify: verify}, minute)
}

func runEngine(ctx context.Context, opts ProofOptions, services engineServices, minute time.Duration) (RunMeta, error) {
	if opts.PollInterval <= 0 {
		return RunMeta{}, errors.New("positive --poll-interval required")
	}
	root, err := openDir(opts.RunDir)
	if err != nil {
		return RunMeta{}, err
	}
	defer root.Close()
	r := &run{root: root, policyPath: opts.PolicyPath}
	if err := r.proofInputs(ctx, opts.Recover); err != nil {
		return RunMeta{}, err
	}
	e, err := r.newProofEngine(opts, services, minute)
	if err != nil {
		return RunMeta{}, err
	}
	var priorLock os.FileInfo
	if opts.Recover {
		// Exclusive acquisition can create a lock. Never mistake that new
		// inode for the permanent lock of an existing generation.
		priorLock, err = inspect(root, proofDir+"/.run_mutation.lock")
		ledger, ledgerErr := inspect(root, ledgerPath)
		if err != nil || ledgerErr != nil || ledger.Size() == 0 {
			return RunMeta{}, errors.New("recovery requires an existing v4 run")
		}
	} else {
		decision, err := admission.ResolveColabAuth(r.problem, opts.AllowColabProver)
		if err != nil {
			return RunMeta{}, err
		}
		if decision.Allowed {
			// Fail before launching even the first worker. NewLeafProver will
			// reopen and validate the denylist at the actual egress boundary.
			if _, err := proof.LoadPrivateHygieneHashes(opts.PrivateHygieneHashesPath); err != nil {
				return RunMeta{}, err
			}
		}
	}
	e.lease, err = proof.AcquireRunMutationExclusive(root.Name())
	if err != nil {
		return RunMeta{}, err
	}
	defer e.lease.Close()
	e.pin, err = proof.PinDir(root.Name())
	if err != nil {
		return RunMeta{}, err
	}
	defer e.pin.Close()
	e.leaseInfo, err = inspect(root, proofDir+"/.run_mutation.lock")
	if err != nil {
		return RunMeta{}, err
	}
	// A lock wait may outlast the admission or a policy generation.
	if err := e.recheck(ctx); err != nil {
		return RunMeta{}, err
	}
	if opts.Recover {
		if !os.SameFile(priorLock, e.leaseInfo) {
			return RunMeta{}, errRotated
		}
		return e.recoverRun(ctx)
	}
	if err := e.freshStart(); err != nil {
		return RunMeta{}, err
	}
	c := e.controller
	if opts.TelemetryDB != "" {
		c.store, err = openLedger(root.Name(), opts.TelemetryDB)
		if err != nil {
			return RunMeta{}, err
		}
		defer c.store.Close()
	}
	if opts.WorkerCmd != "" {
		return e.localTest(ctx)
	}
	if e.tools.budget == nil {
		e.tools.budget, err = proof.NewBudget()
		if err != nil {
			return RunMeta{}, err
		}
		defer e.tools.budget.Close()
	}
	e.falsifier.Budget = e.tools.budget
	e.falsifier.Authority = e.auth
	return e.executeProof(ctx)
}

// Use a private execution copy: neither the admitted problem on disk nor its
// clearance is rewritten. The worker and the guard see the same tighter cap.
func (r run) tighten(opts ProofOptions) (*run, error) {
	cap := &r.problem.BudgetCap
	waves, wall := opts.MaxWavesOverride, opts.MaxWallMinutesOverride
	if waves < 0 || waves > cap.MaxWaves || wall < 0 || wall > cap.MaxWallMinutes {
		return nil, errors.New("proof budget override outside intake cap")
	}
	if opts.Recover && (waves != 0 || wall != 0) {
		return nil, errors.New("--recover cannot change proof budgets")
	}
	if waves > 0 {
		cap.MaxWaves = waves
	}
	if wall > 0 {
		cap.MaxWallMinutes = wall
	}
	return &r, nil
}

func (r *run) newProofEngine(o ProofOptions, tools engineServices, minute time.Duration) (*proofEngine, error) {
	execution, err := r.tighten(o)
	if err != nil {
		return nil, err
	}
	authorize := liveProofFamilies
	if o.Recover || o.WorkerCmd != "" {
		// Neither teardown nor an explicitly non-authoritative local guard
		// exercise launches a cloud proof worker.
		authorize = verifyProofFamilies
	}
	families, err := authorize(r.problem, o.StrategistFamily, r.policy)
	if err != nil {
		return nil, err
	}
	if o.Recover && o.WorkerCmd != "" {
		return nil, errors.New("--recover cannot launch a worker")
	}
	if o.MaxMidproofQueries == 0 {
		o.MaxMidproofQueries = 12
	}
	if o.MaxMidproofQueries < 1 || o.MaxMidproofQueries > 12 {
		return nil, errors.New("--max-midproof-queries must be 1..12")
	}
	if o.FastPassMinutes == 0 {
		o.FastPassMinutes = 8
	}
	o.FastPassMinutes = min(8, max(1, o.FastPassMinutes), execution.problem.BudgetCap.MaxWallMinutes)
	o.RunDir = r.root.Name()
	o.PolicyPath, err = filepath.Abs(o.PolicyPath)
	if err != nil {
		return nil, err
	}
	trust := filepath.Dir(o.PolicyPath)
	for _, path := range []string{trust, o.CredentialsEnv} {
		if path == "" {
			continue
		}
		abs, err := filepath.Abs(path)
		rel, relErr := filepath.Rel(o.RunDir, abs)
		if err != nil || relErr != nil || filepath.IsLocal(rel) {
			return nil, errors.New("proof trust material must be outside the run")
		}
	}
	runtime := proof.ToolRuntime{RepoRoot: o.RepoRoot, RunnerDir: filepath.Join(trust, "runners")}
	if o.LeanRoot != "" {
		o.LeanRoot, err = filepath.Abs(o.LeanRoot)
		if err != nil {
			return nil, err
		}
		runtime.RuntimeRoot = filepath.Dir(filepath.Dir(o.LeanRoot))
	}
	if tools.verify == nil {
		tools.verify = verifier.Verify
	}
	c := &controller{run: execution, intakeCap: r.problem.BudgetCap, verify: tools.verify,
		opts: r.verifierOptions(o.LeanRoot), limit: time.Duration(execution.problem.BudgetCap.MaxWallMinutes) * minute}
	e := &proofEngine{controller: c, options: o, tools: tools, minute: minute, auth: proof.Authority{TrustDir: trust, Policy: r.policy}, falsifier: proof.Falsifier{Runtime: runtime}, families: families, mode: portfolio, schedule: newScheduler(r.problem.Mode)}
	if r.problem.Mode == admission.Standard {
		e.mode = fastPass
	}
	return e, nil
}

func (e *proofEngine) pinned() error {
	if err := e.pin.Verify(); err != nil {
		return err
	}
	st, err := inspect(e.root, proofDir+"/.run_mutation.lock")
	if err != nil || !os.SameFile(e.leaseInfo, st) {
		return errRotated
	}
	return nil
}

func (r *run) proofInputs(ctx context.Context, recovery bool) error {
	if recovery {
		return r.intake()
	}
	return r.liveAdmission(ctx)
}

func (e *proofEngine) recheck(ctx context.Context) error {
	if err := e.pinned(); err != nil {
		return err
	}
	r := &run{root: e.root, policyPath: e.policyPath}
	if err := r.proofInputs(ctx, e.options.Recover); err != nil {
		return err
	}
	// Comparing only tightened caps would hide a change in the signed intake.
	execution, err := r.tighten(e.options)
	if err != nil || r.problem.BudgetCap != e.intakeCap || !reflect.DeepEqual(execution.problem, e.problem) || r.policy.Digest() != e.auth.Policy.Digest() {
		return errors.New("proof admission changed")
	}
	return nil
}

func (e *proofEngine) freshStart() error {
	if present(e.root, "06_paper") || present(e.root, "07_referee") {
		return errors.New("proof-run cannot replace manuscript evidence")
	}
	for _, dir := range []string{proofDir, verifyDir} {
		if err := checkDir(e.root, dir); errors.Is(err, fs.ErrNotExist) {
			continue
		} else if err != nil {
			return err
		}
		entries, err := fs.ReadDir(e.root.FS(), dir)
		if err != nil {
			return err
		}
		for _, entry := range entries {
			if dir == proofDir && entry.Name() == ".run_mutation.lock" {
				continue
			}
			if dir == proofDir && entry.IsDir() && entry.Name() == "Solution" {
				files, err := fs.ReadDir(e.root.FS(), solutionDir)
				if err != nil {
					return err
				}
				if e.options.WorkerCmd != "" {
					continue
				}
				if len(files) == 0 {
					continue
				}
			}
			return errors.New("proof run already contains worker output; use --recover after interruption")
		}
	}
	// Check the external key before initializing any append-only evidence.
	_, err := novelty.SignV3(e.auth.TrustDir, e.policy, novelty.V4RunLedger, proof.RunLedgerEntry{SchemaVersion: proof.RunLedgerSchema, RunID: e.problem.RunID, Event: "contributor_enrolled", Family: e.problem.ProverFamily})
	return err
}

// The shell seam retains the cumulative-wave and process-group stress
// protocol. Its output is never an authority, even when the real kernel ran.
func (e *proofEngine) localTest(ctx context.Context) (RunMeta, error) {
	if err := e.prepare(); err != nil {
		return RunMeta{}, err
	}
	if err := e.bootstrap(); err != nil {
		return RunMeta{}, err
	}
	if err := syncHintsAtBoundary(e.root, 0); err != nil {
		return RunMeta{}, err
	}
	// Opening SQLite, scanning or syncing hints can outlast the last
	// seconds of a valid TTL. Recheck the signed bundle at the launch edge.
	if err := e.freshClearance(); err != nil {
		return RunMeta{}, err
	}
	if err := e.appendEvent(proof.RunLedgerEntry{Event: "epoch_reserved", Epoch: 1, Role: "local_test"}); err != nil {
		return RunMeta{}, err
	}
	meta, err := e.execute(ctx, e.options)
	if err != nil && !errors.Is(err, ErrGuardStop) {
		return meta, err
	}
	for w := 2; w <= meta.WavesUsed; w++ {
		if logErr := e.appendEvent(proof.RunLedgerEntry{Event: "epoch_reserved", Epoch: w, Role: "local_test"}); logErr != nil {
			return meta, logErr
		}
	}
	meta.ContributingFamilies, meta.Stage4Mode, meta.StrategistFamily = e.families, e.mode, e.options.StrategistFamily
	if meta.Status == proved {
		meta.SimplifyOutcome = "pending"
	}
	if sealErr := e.sealLocal(meta); sealErr != nil {
		return RunMeta{}, sealErr
	}
	return meta, err
}

func (e *proofEngine) sealLocal(m RunMeta) error {
	stash := proofDir + "/.branches/local_test"
	if err := e.root.MkdirAll(stash, 0700); err != nil {
		return err
	}
	files := map[string][]byte{}
	if m.Status == proved {
		var err error
		files, err = snapshotImport(e.root, e.pin, e.last)
		if err != nil {
			return err
		}
	}
	if err := e.root.Rename(solutionDir, stash+"/Solution"); err != nil {
		return err
	}
	if m.Status != proved {
		note, err := e.pin.ReadFile(barrierPath, maxDocument)
		if err != nil {
			return err
		}
		if err = e.writeBarrier(time.Since(e.started)); err != nil {
			return err
		}
		report, err := e.pin.ReadFile(barrierPath, maxDocument)
		if err != nil {
			return err
		}
		report = fmt.Appendf(report, "\n> %s\n", strings.ReplaceAll(strings.TrimSuffix(string(note), "\n"), "\n", "\n> "))
		if err = e.pin.WriteAtomic(barrierPath, report); err != nil {
			return err
		}
		if err = e.writeJSON(metaPath, m); err != nil {
			return err
		}
		return e.lease.SealStoppedRun(e.auth, e.provenance(m))
	}
	audit, err := e.pin.ReadFile(auditPath, maxDocument)
	if err != nil {
		return err
	}
	graph, err := importGraph(files, e.last.ResolvedProofDecl)
	if err != nil {
		return err
	}
	graph.GraphVersion, graph.CheckpointEvent = e.graph.GraphVersion+1, "local_test"
	gen, err := generationFor(m, e.guard, graph, files, audit, e.problem.RunID, e.problem.ChallengeSHA256)
	if err != nil {
		return err
	}
	gen.Provenance.Authoritative = false
	return e.lease.CommitGeneration(e.auth, gen)
}

func (r *run) liveAdmission(ctx context.Context) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if err := r.intake(); err != nil {
		return err
	}
	// Evaluate itself checks the live signed clearance, exact manifest, local
	// Layer 1, signed falsification and all intake gates. Unlike Check, the
	// controller never enters archival Stage 2 or accepts a HOLD prefix.
	if err := r.scorecard(true); err != nil {
		return err
	}
	var rec admission.Receipt
	if err := decode(r.root, admission.ReceiptPath, &rec); err != nil {
		return err
	}
	at, err := time.Parse(time.RFC3339, rec.ExecutedAt)
	if age := time.Since(at); err != nil || age >= 24*time.Hour || age < -time.Duration(r.policy.Skew)*time.Second {
		return errors.New("fresh live falsification required")
	}
	return nil
}

func (r *run) freshClearance() error {
	b, err := r.boundBundle()
	if err != nil {
		return err
	}
	return novelty.VerifyClearance(b, r.policy, r.problem.ProverFamily, time.Now())
}

func (r *run) freshForLaunch() error {
	for _, name := range []string{wavePath, metaPath, auditPath} {
		if _, err := inspect(r.root, name); !errors.Is(err, fs.ErrNotExist) {
			return errors.New("proof run already contains worker output")
		}
	}
	return nil
}

func (c *controller) prepare() error {
	for _, dir := range []string{proofDir, solutionDir, verifyDir} {
		if err := c.root.Mkdir(dir, 0700); err != nil && !errors.Is(err, fs.ErrExist) {
			return err
		}
		if err := checkDir(c.root, dir); err != nil {
			return err
		}
	}
	// One controller per run: stale wave records or concurrent launches must
	// not reset an already consumed budget or inherit someone else's proof.
	if err := c.freshForLaunch(); err != nil {
		return err
	}
	initial, err := scan(c.root)
	if err != nil {
		return err
	}
	c.current, c.guard.BestSorryCount = initial, initial.sorry
	c.baseline = initial.fingerprint != ""
	f, err := c.root.OpenFile(guardPath, os.O_CREATE|os.O_EXCL|os.O_WRONLY|syscall.O_NOFOLLOW, 0600)
	if err != nil {
		return errors.New("cannot claim proof guard for this run")
	}
	if err := f.Close(); err != nil {
		return err
	}
	return publish(c.root, guardPath, c.guard)
}

func (c *controller) execute(parent context.Context, opts ProofOptions) (RunMeta, error) {
	if err := parent.Err(); err != nil {
		return RunMeta{}, err
	}
	c.started = time.Now()
	ctx, cancel := context.WithDeadline(parent, c.started.Add(c.limit))
	defer cancel()
	var err error
	if opts.WorkerCmd != "" {
		c.worker, err = localWorker(c.root, opts.WorkerCmd)
		if err != nil {
			// Transport startup itself may consume a tightened wall budget.
			return c.finish(time.Since(c.started), err, nil)
		}
	} else if c.worker.stop == nil {
		return RunMeta{}, errors.New("local worker command required")
	}
	// Even a slow disk, SQLite lock or blocking verifier cannot delay the kill.
	stopTimer := context.AfterFunc(ctx, func() { _ = c.worker.stop() })
	defer stopTimer()
	err = c.monitor(ctx, opts.PollInterval)
	elapsed := time.Since(c.started)
	cancel()
	stopErr := c.worker.stop()
	if c.checking != nil {
		// Verify honours cancellation; reap its sandbox before returning.
		<-c.checking
	}
	return c.finish(elapsed, err, stopErr)
}

func (c *controller) finish(elapsed time.Duration, err, stopErr error) (RunMeta, error) {
	if elapsed >= c.limit || errors.Is(err, ErrGuardStop) {
		if err == context.DeadlineExceeded {
			err = nil
		}
		return c.stopped(elapsed, errors.Join(stopErr, err))
	}
	if err != nil || stopErr != nil {
		return RunMeta{}, errors.Join(err, stopErr)
	}
	return c.success(elapsed)
}

func (c *controller) monitor(ctx context.Context, poll time.Duration) error {
	ticker := time.NewTicker(poll)
	defer ticker.Stop()
	var result *verification
	for {
		done, err := c.observe(ctx, result)
		if done || err != nil {
			return err
		}
		result = nil
		c.tryVerify(ctx)
		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-ticker.C:
		case <-c.worker.exited: // final observation, even for short-lived workers
		case v := <-c.checking:
			c.checking, result = nil, &v
		}
	}
}

func (c *controller) observe(ctx context.Context, result *verification) (bool, error) {
	if err := ctx.Err(); err != nil {
		return false, err
	}
	completed, err := c.worker.completed(ctx)
	if err != nil {
		return false, err
	}
	ended := c.worker.ended()
	if err := c.refresh(completed, ended); err != nil {
		return false, err
	}
	// Decide receipt freshness before charging a simultaneous final wave.
	// Even a winning wave must be counted and logged exactly once.
	accepted := c.accept(result)
	if err := c.charge(ctx, completed); err != nil {
		return false, err
	}
	if err := syncHintsAtBoundary(c.root, c.guard.WavesCompleted); err != nil {
		if c.capped() {
			return false, errors.Join(ErrGuardStop, err)
		}
		return false, err
	}
	if accepted {
		return true, nil
	}
	if c.capped() || ended {
		return true, c.finishAttempt(ctx)
	}
	return false, ctx.Err()
}

func (c *controller) refresh(completed int, ended bool) error {
	if completed < c.guard.WavesCompleted {
		return errors.New("worker wave counter regressed")
	}
	cap := c.problem.BudgetCap
	atLimit := completed >= cap.MaxWaves
	if atLimit || ended {
		_ = c.worker.stop() // idempotent; execute collects the error
	}
	current, err := scan(c.root)
	if err != nil {
		remaining := cap.StallWaves - c.guard.ConsecutiveStallWaves
		if !atLimit && completed-c.guard.WavesCompleted < remaining {
			return err
		}
		// Unsafe worker output must not veto a stop or fake progress.
		current = screen{sorry: c.guard.BestSorryCount, forbidden: []string{"unsafe_solution"}}
	}
	c.update(current)
	return nil
}

func (c *controller) update(s screen) {
	// An observed edit invalidates the attempt, even if the worker later
	// restores the original bytes before an in-flight verifier returns.
	if s.fingerprint != c.current.fingerprint {
		c.attempt = ""
	}
	c.current = s
}

func (c *controller) charge(ctx context.Context, completed int) error {
	var err error
	for c.guard.WavesCompleted < completed && !c.capped() {
		err = errors.Join(err, c.boundary(ctx))
	}
	if err != nil && c.capped() {
		return errors.Join(ErrGuardStop, err)
	}
	return err
}

func (c *controller) stopCause(ctx context.Context) error {
	if c.capped() {
		return ErrGuardStop
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	return errors.New("worker exited without a verified proof")
}

// No further model compute is allowed. Re-scan after termination (a stall
// decision may have raced a final write), then await the matching kernel
// check or start one last check of the frozen bytes under the same deadline.
func (c *controller) finishAttempt(ctx context.Context) error {
	_ = c.worker.stop()
	frozen, err := scan(c.root)
	if err != nil || !frozen.ready() {
		return c.stopCause(ctx)
	}
	c.update(frozen)
	if c.checking != nil {
		if c.await(ctx) {
			return nil
		}
		if c.attempt == frozen.fingerprint || ctx.Err() != nil {
			return c.stopCause(ctx)
		}
	}
	c.attempt = ""
	c.tryVerify(ctx)
	if !c.await(ctx) {
		return c.stopCause(ctx)
	}
	return nil
}

func (c *controller) await(ctx context.Context) bool {
	select {
	case <-ctx.Done():
		return false
	case v := <-c.checking:
		c.checking = nil
		return c.accept(&v)
	}
}

func (c *controller) tryVerify(ctx context.Context) {
	if ctx.Err() != nil || c.checking != nil || !c.current.ready() || c.current.fingerprint == c.attempt {
		return
	}
	c.attempt = c.current.fingerprint
	ch := make(chan verification, 1)
	c.checking = ch
	go func() {
		receipt, err := c.verify(ctx, c.opts)
		ch <- verification{receipt, err}
	}()
}

func (c *controller) accept(v *verification) bool {
	if v == nil {
		return false
	}
	c.last = v.receipt
	if v.err != nil || v.receipt.Status != "verified" {
		return false
	}
	// Never claim success for a previous revision of a changing solution.
	return c.current.ready() && c.current.fingerprint == c.attempt
}

func (c *controller) success(elapsed time.Duration) (RunMeta, error) {
	if err := c.verifyReceipt(c.last); err != nil {
		return RunMeta{}, err
	}
	if err := publish(c.root, auditPath, c.last); err != nil {
		return RunMeta{}, err
	}
	return c.finalize(elapsed, proved)
}
