package pipeline

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io/fs"
	"math"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/telemetry"
)

// SQLite and its JSONL mirror reopen names, so validate the entire output
// family, including pre-existing sidecars, before opening the store.
func openLedger(runDir, name string) (*telemetry.Store, error) {
	abs, err := filepath.Abs(name)
	if err != nil {
		return nil, err
	}
	rel, err := filepath.Rel(runDir, abs)
	if err != nil || filepath.IsLocal(rel) {
		return nil, errors.New("--telemetry-db must be outside the worker run directory")
	}
	if err := checkLedgerFiles(abs); err != nil {
		return nil, err
	}
	return telemetry.Open(name)
}

func checkLedgerFiles(abs string) error {
	for dir := filepath.Dir(abs); dir != filepath.Dir(dir); dir = filepath.Dir(dir) {
		st, err := os.Lstat(dir)
		if errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil || !st.IsDir() {
			return errUnsafe
		}
	}
	base := strings.TrimSuffix(abs, ".db")
	if filepath.Base(abs) == ".db" {
		base = abs
	}
	for _, path := range []string{abs, abs + "-wal", abs + "-shm", abs + "-journal", base + ".jsonl"} {
		st, err := os.Lstat(path)
		if errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil || !regular(st) {
			return errUnsafe
		}
	}
	return nil
}

func (c *controller) capped() bool {
	cap := c.problem.BudgetCap
	return c.guard.WavesCompleted >= cap.MaxWaves || c.guard.ConsecutiveStallWaves >= cap.StallWaves
}

// Only a confirmed boundary changes the counters. The first real source
// establishes a baseline; an empty initial wave, in contrast, is a stall.
func (c *controller) boundary(ctx context.Context) error {
	g := &c.guard
	before := g.BestSorryCount
	g.WavesCompleted++
	switch {
	case c.current.fingerprint == "":
		g.ConsecutiveStallWaves++
	case !c.baseline:
		before, c.baseline = c.current.sorry, true
		g.BestSorryCount, g.ConsecutiveStallWaves = before, 0
	case c.current.sorry < before:
		g.BestSorryCount, g.ConsecutiveStallWaves = c.current.sorry, 0
	default:
		g.ConsecutiveStallWaves++
	}
	if c.capped() {
		// Kill before any I/O. A clean final snapshot still gets kernel time.
		_ = c.worker.stop()
	}
	stateErr := publish(c.root, guardPath, *g)
	return errors.Join(stateErr, c.logWave(ctx, before))
}

func (c *controller) logWave(ctx context.Context, before int) error {
	if c.store == nil {
		return nil
	}
	if err := checkLedgerFiles(c.store.DBPath); err != nil {
		return err
	}
	if c.capped() || c.worker.ended() || c.worker.stop == nil {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(context.WithoutCancel(ctx), 3*time.Second)
		defer cancel()
	}
	_, err := c.store.LogEvent(ctx, telemetry.Event{
		Source: "proof_guard", Stage: "04_proof", RunID: c.problem.RunID,
		Track: c.problem.Track, ProblemID: c.problem.ProblemID, LemmaName: c.problem.TargetDecl,
		Wave: c.guard.WavesCompleted, SorryBefore: before, SorryAfter: c.current.sorry,
	})
	return err
}

func (c *controller) stopped(elapsed time.Duration, cause error) (RunMeta, error) {
	status := exhausted
	if c.problem.Mode == admission.Moonshot {
		status = barrier
	}
	reportErr := c.barrierReport(elapsed)
	meta, err := c.finalize(elapsed, status)
	if !errors.Is(cause, ErrGuardStop) {
		cause = errors.Join(ErrGuardStop, cause)
	}
	return meta, errors.Join(cause, reportErr, err)
}

func (c *controller) finalize(elapsed time.Duration, status string) (RunMeta, error) {
	// Report charged time, excluding cleanup after the hardware deadline.
	minutes := int((min(elapsed, c.limit) + time.Minute - 1) / time.Minute)
	m := RunMeta{ProverFamily: c.problem.ProverFamily, WallMinutes: minutes, WavesUsed: c.guard.WavesCompleted, Status: status}
	// Re-publish the controller's own state, not mutable worker assertions.
	return m, errors.Join(publish(c.root, guardPath, c.guard), publish(c.root, metaPath, m))
}

func (c *controller) barrierReport(elapsed time.Duration) error {
	b, err := read(c.root, barrierPath, maxDocument)
	if err == nil && len(bytes.TrimSpace(b)) > 0 {
		return nil
	}
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	// Refresh after termination, even when the timer fired between polls.
	if last, err := scan(c.root); err == nil {
		c.current = last
	}
	text := fmt.Sprintf(`# Proof barrier

- elapsed: %s
- waves_used: %d
- consecutive_stall_waves: %d
- sorry_count: %d
- forbidden: %q
- last_verifier_failure_code: %q
- last_verifier_failure_detail: %q
`, elapsed, c.guard.WavesCompleted, c.guard.ConsecutiveStallWaves, c.current.sorry,
		strings.Join(c.current.forbidden, ", "), c.last.FailureCode, c.last.FailureDetail)
	return write(c.root, barrierPath, []byte(text))
}

// Reservations are durable before any model turn. Split, lookup and triage
// are substeps of an epoch, not waves of their own.
func (e *proofEngine) reserveEpoch() error {
	if e.capped() {
		return ErrGuardStop
	}
	wave := e.guard.WavesCompleted + 1
	if err := e.appendEvent(proof.RunLedgerEntry{Event: "epoch_reserved", Epoch: wave, Role: e.mode}); err != nil {
		return err
	}
	e.guard.WavesCompleted = wave
	e.refined = false
	return e.writeJSON(guardPath, e.guard)
}

func (e *proofEngine) finishEpoch(ctx context.Context, results epochResults) error {
	before := e.guard.BestSorryCount
	progress, err := e.vaultProgress()
	if err != nil {
		return err
	}
	var attempts []string
	for b, result := range results {
		o := result.observation
		if b.observe(o) {
			progress = true
		}
		current := "empty"
		if b.current != math.MaxInt {
			current = fmt.Sprint(b.current)
		}
		attempts = append(attempts, fmt.Sprintf("- epoch %d, %s: sorry=%s, Vault credit=%d, score=%d, stalled checks=%d\n", e.guard.WavesCompleted, b.id(), current, o.newCredit, b.score, b.stalled))
		if b.best != math.MaxInt && (!e.baseline || b.best < e.guard.BestSorryCount) {
			e.baseline = true
			e.guard.BestSorryCount = b.best
		}
	}
	slices.Sort(attempts)
	e.attempts = append(e.attempts, attempts...)
	if progress || e.mode == fastPass && e.problem.BudgetCap.MaxWaves >= 2 {
		e.guard.ConsecutiveStallWaves = 0
	} else {
		e.guard.ConsecutiveStallWaves++
	}
	e.current.sorry = e.guard.BestSorryCount
	if err := e.writeJSON(guardPath, e.guard); err != nil {
		return err
	}
	return e.logWave(ctx, before)
}

// A wall deadline can land just after index publication, before HarvestVault
// returns. Count that lemma once and make sure its Studio projection exists.
func (e *proofEngine) vaultProgress() (bool, error) {
	idx, err := proof.VerifyVault(e.root.Name(), e.problem.ChallengeSHA256)
	if err != nil {
		return false, err
	}
	if len(idx.Entries) < e.vaultSize {
		return false, errors.New("Vault index regressed")
	}
	progress := len(idx.Entries) > e.vaultSize
	for _, v := range idx.Entries[e.vaultSize:] {
		if graphNode(&e.graph, "vault:"+v.Decl) == nil {
			if err := e.showVault(v); err != nil {
				return false, err
			}
			if err := e.checkpoint("vault_verify:" + v.BranchID); err != nil {
				return false, err
			}
		}
	}
	e.vaultSize = len(idx.Entries)
	return progress, nil
}

var barrierSections = []string{"Budget and stopping condition", "Strategies attempted", "Obstructions", "Verified partial results", "Remaining goal and next steps"}

func checkBarrier(raw []byte) error {
	sections := strings.Split(string(raw), "\n## ")
	if len(sections) != len(barrierSections)+1 {
		return errors.New("five barrier sections required")
	}
	for i, title := range barrierSections {
		header, body, ok := strings.Cut(sections[i+1], "\n")
		if !ok || header != title || strings.TrimSpace(body) == "" {
			return errors.New("invalid or empty barrier section")
		}
	}
	return nil
}

func graphSummary(g proof.ProofGraph) string {
	verified, falsified, pruned, remaining := 0, 0, 0, 0
	for _, n := range g.Nodes {
		switch n.Status {
		case "verified":
			verified++
		case "falsified":
			falsified++
		case "pruned":
			pruned++
		}
		remaining += n.SorryCount
	}
	return fmt.Sprintf("nodes: %d; verified: %d; falsified: %d; pruned: %d; sorry: %d", len(g.Nodes), verified, falsified, pruned, remaining)
}

func (r *run) checkBarrierSummary(g proof.ProofGraph, guard GuardState) error {
	data, err := document(r.root, barrierPath, maxDocument)
	if err != nil {
		return err
	}
	for _, line := range []string{graphSummary(g), fmt.Sprintf("waves_used: %d", guard.WavesCompleted), fmt.Sprintf("consecutive_stall_waves: %d", guard.ConsecutiveStallWaves)} {
		if !bytes.Contains(data, []byte("\n- "+line+"\n")) {
			return errors.New("barrier summary does not match graph or guard")
		}
	}
	return nil
}

func (e *proofEngine) writeBarrier(elapsed time.Duration) error {
	vault, err := proof.VerifyVault(e.root.Name(), e.problem.ChallengeSHA256)
	if err != nil {
		return err
	}
	events, err := readEvidenceLog[proof.ObstructionEvent](e.root, obstructionPath, "")
	if err != nil {
		return err
	}
	var report strings.Builder
	section := func(i int) { fmt.Fprintf(&report, "\n## %s\n", barrierSections[i]) }
	report.WriteString("# Proof barrier\n")
	section(0)
	fmt.Fprintf(&report, "- elapsed: %s\n- waves_used: %d\n- consecutive_stall_waves: %d\n- %s\n", min(elapsed, e.limit), e.guard.WavesCompleted, e.guard.ConsecutiveStallWaves, graphSummary(e.graph))
	cap := e.problem.BudgetCap
	fmt.Fprintf(&report, "- limits: %d minutes, %d waves, %d consecutive stalls\n", cap.MaxWallMinutes, cap.MaxWaves, cap.StallWaves)
	section(1)
	fmt.Fprintf(&report, "- route: %s; allocated portfolio branches: %d\n", e.mode, e.schedule.allocated)
	for _, attempt := range e.attempts {
		report.WriteString(attempt)
	}
	for _, n := range e.graph.Nodes {
		if n.BlueprintID != "" {
			fmt.Fprintf(&report, "- %s (revision %d): %s\n", n.ID, n.NodeRevision, n.Status)
		}
	}
	section(2)
	fmt.Fprintf(&report, "- recorded obstructions: %d; last verifier failure: %q\n", len(events), e.last.FailureCode)
	for _, o := range events {
		fmt.Fprintf(&report, "- %s: %s (%s)\n", o.StatementRef.NodeID, o.Reason, o.ObstructionID)
	}
	section(3)
	fmt.Fprintf(&report, "- kernel-verified Vault modules: %d\n", len(vault.Entries))
	for _, v := range vault.Entries {
		fmt.Fprintf(&report, "- %s (%s)\n", v.Decl, v.SourceSHA256)
	}
	section(4)
	fmt.Fprintf(&report, "No verified proof of `%s`. Inspect the remaining obligations in proof_graph.json and replay the recorded screens before proposing a new split.\n", e.problem.TargetDecl)
	if report.Len() > maxDocument {
		return proof.ErrInvalid
	}
	return e.pin.WriteAtomic(barrierPath, []byte(report.String()))
}
