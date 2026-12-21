package pipeline

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"net/http"
	"os"
	"slices"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
	"autoresearcher/internal/version"
)

// Dependencies are private and per invocation. Neither a run nor a CLI flag
// can substitute a planner, verifier, tool transport or proof authority.
type engineServices struct {
	budget    *proof.Budget
	openRPC   func(proof.ToolProxyOptions) (turnProxy, error)
	verify    verifyFunc
	actor     func(context.Context, runnerRequest) ([]byte, error)
	retire    func(string) error
	screen    func(context.Context, proof.HelperScreenOptions) (proof.ScreenedSolution, error)
	check     func(context.Context, string, string, proof.SubLemmaCheckSpec) (proof.SubLemmaScreenRecord, error)
	repair    func(context.Context, proof.BranchRepairOptions) (proof.BranchRepairResult, error)
	harvest   func(context.Context, string, *proof.Budget, proof.VaultCandidate) (proof.VaultEntry, bool, error)
	goal      func(context.Context, proof.HelperScreenOptions, *splitRequest) error
	leaf      func(context.Context, proof.ColabOptions, proof.ToolRuntime, string) (waveLeafProver, error)
	transport http.RoundTripper
	published func(string) error
}

type proofEngine struct {
	*controller
	options      ProofOptions
	minute       time.Duration
	auth         proof.Authority
	pin          *proof.PinnedDir
	leaseInfo    os.FileInfo
	branchPins   map[string]*proof.PinnedDir
	tools        engineServices
	falsifier    proof.Falsifier
	families     []string
	mode         string
	schedule     scheduler
	graph        proof.ProofGraph
	peak         atomic.Int32
	rpcMu        sync.Mutex // one portfolio RPC or plan-screen commit at a time
	observed     int
	vaultSize    int
	attempts     []string
	refined      bool
	dispositions []proof.QueryDisposition
	inbox        []HintEvent
	screened     map[screenKey]proof.SubLemmaScreenRecord
}

func (e *proofEngine) writeJSON(name string, value any) error {
	raw, err := novelty.Canonical(value)
	if err != nil {
		return err
	}
	return e.pin.WriteAtomic(name, raw)
}

func (e *proofEngine) appendEvent(event proof.RunLedgerEntry) error {
	if err := e.pinned(); err != nil {
		return err
	}
	event.RunID = e.problem.RunID
	_, err := proof.AppendRunLedger(e.root.Name(), e.auth, event)
	return err
}

func (e *proofEngine) bootstrap() error {
	if err := proof.InitProofLogs(e.root.Name()); err != nil {
		return err
	}
	if err := proof.InitVault(e.root.Name()); err != nil {
		return err
	}
	// Prover first: even a crash between the two enrollment records must
	// leave a recoverable (and never under-attributed) family set.
	order := slices.Clone(e.families)
	if order[0] != e.problem.ProverFamily {
		slices.Reverse(order)
	}
	for _, f := range order {
		role := "formalizer"
		if f != e.problem.ProverFamily {
			role = "strategist"
		}
		if e.options.WorkerCmd != "" {
			role = "local_test"
		}
		if err := e.appendEvent(proof.RunLedgerEntry{Event: "contributor_enrolled", Role: role, Family: f}); err != nil {
			return err
		}
	}
	e.screened = map[screenKey]proof.SubLemmaScreenRecord{}
	e.graph = e.newGraph()
	return e.checkpoint("intake")
}

func (e *proofEngine) metaFor(status string, elapsed time.Duration) RunMeta {
	minutes := int((min(elapsed, e.limit) + e.minute - 1) / e.minute)
	return RunMeta{ProverFamily: e.problem.ProverFamily, ContributingFamilies: e.families, StrategistFamily: e.options.StrategistFamily, Stage4Mode: e.mode, WallMinutes: minutes, WavesUsed: e.guard.WavesCompleted, Status: status}
}

// The pre-critic planner commits lineage-free portfolio plans. Keep those
// snapshots on the v1 wire rather than certify an unreviewed branch as v2.
// v1 sealing independently rejects any critic/Colab ledger or disk evidence.
func (e *proofEngine) publicationSchema() string {
	if !e.options.Recover || e.mode != portfolio || !present(e.root, blueprintPath) ||
		present(e.root, candidateBlueprintPath) || present(e.root, criticReviewDir) || present(e.root, colabEgressPath) {
		return proof.ProofProvenanceSchema
	}
	var plan proof.BlueprintPlan
	raw, err := e.pin.ReadFile(blueprintPath, 64<<20)
	if err != nil || proof.Decode(raw, &plan) != nil || len(plan.Branches) == 0 {
		return proof.ProofProvenanceSchema
	}
	for _, b := range plan.Branches {
		if b.LineageID != "" || b.BranchID == fastPass {
			return proof.ProofProvenanceSchema
		}
	}
	return proof.ProofProvenanceSchemaV1
}

const colabEgressPath = proofDir + "/colab_egress.jsonl"

func (e *proofEngine) colabOptions(epoch int) proof.ColabOptions {
	return proof.ColabOptions{RunRoot: e.root.Name(), RepoRoot: e.options.RepoRoot, Stage4Mode: e.mode,
		Problem: e.problem, Authority: e.auth, AllowColabProver: e.options.AllowColabProver, Epoch: epoch}
}

func (e *proofEngine) checkEgress() error {
	if !present(e.root, colabEgressPath) {
		return nil
	}
	rows, err := readEvidenceLog[proof.ColabEgressRecord](e.root, colabEgressPath, "")
	if err != nil {
		return err
	}
	return checkColabAuthorization(e.problem, rows)
}

func (e *proofEngine) openModels() ([]proof.OpenProverAttribution, error) {
	if err := e.checkEgress(); err != nil {
		return nil, err
	}
	return proof.ColabAttributions(e.root.Name(), e.auth, e.problem.RunID)
}

func (e *proofEngine) provenance(m RunMeta) proof.ProofProvenance {
	return e.provenanceWithOpenProver(m, nil)
}

func (e *proofEngine) provenanceWithOpenProver(m RunMeta, models []proof.OpenProverAttribution) proof.ProofProvenance {
	return proof.ProofProvenance{SchemaVersion: e.publicationSchema(), OpenProverModels: models, EngineVersion: version.BaseVersion(), RunID: e.problem.RunID, ChallengeSHA256: e.problem.ChallengeSHA256,
		ProverFamily: m.ProverFamily, ContributingFamilies: m.ContributingFamilies, StrategistFamily: m.StrategistFamily, Stage4Mode: m.Stage4Mode, Status: m.Status, Authoritative: e.options.WorkerCmd == ""}
}

func (e *proofEngine) executeProof(parent context.Context) (result RunMeta, err error) {
	if err = e.recheck(parent); err != nil {
		return result, err
	}
	// An explicitly empty intake Solution is not a previous generation.
	// Park the empty directory rather than deleting or replacing any source.
	if present(e.root, solutionDir) {
		if err = e.root.Rename(solutionDir, proofDir+"/.empty_intake"); err != nil {
			return result, err
		}
	}
	if err = e.bootstrap(); err != nil {
		return result, err
	}
	e.branchPins = map[string]*proof.PinnedDir{}
	defer func() {
		for _, pin := range e.branchPins {
			pin.Close()
		}
	}()
	e.started = time.Now()
	ctx, cancel := context.WithDeadline(parent, e.started.Add(e.limit))
	defer cancel()
	stopMonitor := e.monitorLean(ctx)
	defer stopMonitor()
	defer func() { err = errors.Join(err, syncHintsAtBoundary(e.root, e.guard.WavesCompleted)) }()
	for !e.capped() && ctx.Err() == nil {
		win, err := e.executeEpoch(ctx)
		if err != nil {
			return result, err
		}
		if win != nil {
			// Do not inherit the proof deadline in the post-proof reserve.
			cancel()
			stopMonitor()
			return e.publishWin(parent, win)
		}
	}
	if parent.Err() != nil {
		return result, parent.Err()
	}
	return e.exhausted(time.Since(e.started))
}

type epochResults map[*branch]*branchResult

func (e *proofEngine) executeEpoch(ctx context.Context) (*winner, error) {
	if err := e.reserveEpoch(); err != nil {
		return nil, err
	}
	var err error
	e.inbox, err = e.syncInbox()
	if err != nil {
		return nil, err
	}
	results := epochResults{}
	var win *winner
	if e.mode == fastPass {
		win, err = e.fastEpoch(ctx, results)
	} else {
		win, err = e.portfolioEpoch(ctx, results)
	}
	if win != nil {
		return win, nil
	}
	// Count the reserved epoch even if a later branch hit the hard wall.
	// Preserve every previous branch's progress and every durable Vault entry.
	if err != nil && (errors.Is(err, errLeafTeardown) || ctx.Err() != context.DeadlineExceeded || !errors.Is(err, context.DeadlineExceeded)) {
		return nil, err
	}
	if err := e.finishEpoch(ctx, results); err != nil {
		return nil, err
	}
	return nil, e.transition(ctx, results)
}

func (e *proofEngine) fastEpoch(parent context.Context, results epochResults) (*winner, error) {
	ctx, cancel := context.WithDeadline(parent, e.started.Add(time.Duration(e.options.FastPassMinutes)*e.minute))
	defer cancel()
	b := newBranch(fastPass)
	e.graph.Nodes[0].Status = "active"
	e.graph.Nodes[0].UpdatedUTC = timestamp()
	if err := e.checkpoint("fast_pass_start"); err != nil {
		return nil, err
	}
	delivered := hintIDs(e.inbox)
	err := e.runBranches(ctx, []*branch{b})
	if err == nil {
		// Recovery treats this marker as ACK authority. Publish only after
		// confirmed completion and retirement, never on a launch or timeout.
		if err := e.writeJSON(fastPassHints, delivered); err != nil {
			return nil, err
		}
		if err := syncHintsAtBoundary(e.root, 1); err != nil {
			return nil, err
		}
	} else if !errors.Is(err, context.DeadlineExceeded) {
		return nil, err
	}
	result, err := e.fastBatch(parent, ctx, b, err != nil)
	results[b] = &result
	if endErr := e.checkpoint("fast_pass_end"); endErr != nil {
		return nil, endErr
	}
	if err != nil || !result.scan.ready() {
		return nil, err
	}
	// One final frozen check, never a new worker, when Wave 1 is the cap.
	if e.capped() && ctx.Err() != nil {
		ctx = parent
	}
	if ctx.Err() != nil {
		return nil, parent.Err()
	}
	win, err := e.verifyBranch(ctx, b, &result)
	if errors.Is(err, context.DeadlineExceeded) {
		return nil, parent.Err()
	}
	return win, err
}

func (e *proofEngine) fastBatch(parent, ctx context.Context, b *branch, timedOut bool) (branchResult, error) {
	if parent.Err() != nil {
		return branchResult{}, parent.Err()
	}
	if !timedOut && ctx.Err() == nil {
		r, err := e.batch(ctx, b, false)
		if !errors.Is(err, context.DeadlineExceeded) || parent.Err() != nil {
			return r, err
		}
	}
	// The Fast Pass cap forbids further model compute. Only recover partial
	// helpers using the remaining proof wall, before portfolio allocation.
	return e.batch(parent, b, true)
}

func (e *proofEngine) portfolioEpoch(ctx context.Context, results epochResults) (*winner, error) {
	if err := e.strategize(ctx, "blueprint", nil); err != nil {
		return nil, err
	}
	if len(e.schedule.active) == 0 {
		// A critical refutation before dispatch frees one replacement slot.
		if err := e.strategize(ctx, "replacement", nil); err != nil {
			return nil, err
		}
	}
	if err := e.triage(ctx); err != nil {
		return nil, err
	}
	branches, err := e.runPortfolioTurns(ctx)
	if err != nil {
		return nil, err
	}
	if err := e.collectBranches(ctx, branches, results); err != nil {
		return nil, err
	}
	win, err := e.pickWinner(ctx, branches, results)
	if win != nil || err != nil {
		return win, err
	}
	// The batch owns the paid session. It must have joined teardown before
	// we can verify a winner, request cloud work, or advance the epoch.
	changed, err := e.proveLeaves(ctx, branches, results)
	if err != nil {
		return nil, err
	}
	if len(changed) != 0 {
		if err := e.collectBranches(ctx, changed, results); err != nil {
			return nil, err
		}
		if win, err = e.pickWinner(ctx, changed, results); win != nil || err != nil {
			return win, err
		}
	}
	if err := e.decompose(ctx, branches, results); err != nil {
		return nil, err
	}
	return nil, e.triage(ctx)
}

func (e *proofEngine) collectBranches(ctx context.Context, branches []*branch, results epochResults) error {
	return adjudicate(branches, func(b *branch) error {
		if e.schedule.active[b.id()] != b {
			return nil
		}
		result, err := e.batch(ctx, b, false)
		if prior := results[b]; prior != nil {
			result.newCredit += prior.newCredit
			result.messages = append(prior.messages, result.messages...)
		}
		results[b] = &result
		if err != nil {
			return err
		}
		return e.triage(ctx)
	})
}

func (e *proofEngine) pickWinner(ctx context.Context, branches []*branch, results epochResults) (*winner, error) {
	var win *winner
	err := adjudicate(branches, func(b *branch) error {
		if win != nil || results[b] == nil || b.pruneReason != "" || e.schedule.active[b.id()] != b || !results[b].scan.ready() {
			return nil
		}
		var err error
		win, err = e.verifyBranch(ctx, b, results[b])
		return err
	})
	return win, err
}

func (e *proofEngine) transition(ctx context.Context, results epochResults) error {
	if e.mode == fastPass {
		if e.capped() || ctx.Err() != nil {
			return nil
		}
		e.mode, e.graph.Phase = portfolio, portfolio
		e.hideBranchSources()
		return e.checkpoint("portfolio_start")
	}
	if err := adjudicate(slices.Collect(maps.Keys(results)), func(b *branch) error {
		if b.pruneReason != "" && e.schedule.active[b.id()] == b {
			return e.prune(b, b.pruneReason)
		}
		return nil
	}); err != nil {
		return err
	}
	event := "replacement_required"
	if ranked := e.schedule.ranked(); len(ranked) > 0 {
		event = "reallocate:" + ranked[0].id()
	}
	return e.checkpoint(event)
}

// A hint can allocate an unused slot mid-turn. Dispatch that branch in the
// same epoch without ever exceeding the cap or giving any branch two turns.
func (e *proofEngine) runPortfolioTurns(ctx context.Context) ([]*branch, error) {
	var branches []*branch
	for len(branches) < e.schedule.capacity {
		var fresh []*branch
		for _, b := range e.schedule.ranked() {
			if !slices.Contains(branches, b) {
				fresh = append(fresh, b)
			}
			if len(branches)+len(fresh) == e.schedule.capacity {
				break
			}
		}
		if len(fresh) == 0 {
			break
		}
		if err := e.runBranches(ctx, fresh); err != nil {
			return nil, err
		}
		branches = append(branches, fresh...)
		if err := e.triage(ctx); err != nil {
			return nil, err
		}
	}
	return branches, nil
}

// Bind every sibling consequence to the exact direct obstruction, including
// helper revisions that differ from the Strategist's planned statement.
func (e *proofEngine) pruneCause(b *branch) (string, error) {
	events, err := readEvidenceLog[proof.ObstructionEvent](e.root, obstructionPath, "")
	if err != nil {
		return "", err
	}
	for _, event := range slices.Backward(events) {
		if event.BranchID != b.id() || event.Reason != "falsified" {
			continue
		}
		n := graphNode(&e.graph, event.NodeID)
		if n != nil && n.Critical && n.Status == "falsified" && n.StatementRef() == event.StatementRef && slices.Contains(n.ObstructionIDs, event.ObstructionID) {
			if _, ok := nodeByID(b.plan.Nodes, n.BlueprintID); ok {
				return event.ObstructionID, nil
			}
		}
	}
	return "", errors.New("missing critical refutation")
}

func (e *proofEngine) prune(b *branch, reason string) error {
	var cause string
	if derivedRefutation(reason) {
		var err error
		cause, err = e.pruneCause(b)
		if err != nil {
			return err
		}
	}
	b.pruneReason = reason
	delete(e.schedule.active, b.id())
	for _, n := range b.plan.Nodes {
		ref := plannedCheck(b.id(), n).StatementRef
		if _, ok := e.screened[screenKey{b.id(), ref}]; !ok {
			continue
		}
		node := graphNode(&e.graph, ref.NodeID)
		if node == nil || node.StatementRef() != ref {
			continue
		}
		obs := proof.ObstructionEvent{SchemaVersion: proof.ObstructionSchema, StatementRef: ref, ObstructionID: fmt.Sprintf("prune-%s-%d-%s", b.id(), e.guard.WavesCompleted, n.NodeID),
			BranchID: b.id(), Reason: reason, Detail: fmt.Sprintf("score=%d; stalled_checks=%d; total_vault_credit=%d", b.score, b.stalled, b.credit), TimestampUTC: timestamp()}
		if cause != "" {
			obs.Detail += "; refutation=" + cause
			obs.ObstructionID += "-" + digest([]byte(cause))[:16]
			if slices.Contains(node.ObstructionIDs, obs.ObstructionID) {
				continue // recovery may have already projected part of this batch
			}
		}
		if err := proof.AppendObstruction(e.root.Name(), obs); err != nil {
			return err
		}
		if err := e.absorbObstructions(); err != nil {
			return err
		}
	}
	return e.checkpoint("pruned:" + b.id() + ":" + reason)
}

func (e *proofEngine) exhausted(elapsed time.Duration) (RunMeta, error) {
	status := exhausted
	if e.problem.Mode == admission.Moonshot {
		status = barrier
	}
	if err := e.absorbObstructions(); err != nil {
		return RunMeta{}, err
	}
	if err := e.writeBarrier(elapsed); err != nil {
		return RunMeta{}, err
	}
	m, err := e.sealStop(status, elapsed)
	if err != nil {
		return RunMeta{}, err
	}
	return m, ErrGuardStop
}

func (e *proofEngine) sealStop(status string, elapsed time.Duration) (RunMeta, error) {
	models, err := e.openModels()
	if err != nil {
		return RunMeta{}, err
	}
	if err := syncHintsAtBoundary(e.root, e.guard.WavesCompleted); err != nil {
		return RunMeta{}, err
	}
	e.guard.Status = status
	e.graph.Nodes[0].Status = status
	e.graph.Nodes[0].UpdatedUTC = timestamp()
	if err := e.checkpoint(status); err != nil {
		return RunMeta{}, err
	}
	m := e.metaFor(status, elapsed)
	if err := m.checkFamilies(e.problem, e.policy); err != nil {
		return RunMeta{}, err
	}
	if err := e.writeJSON(guardPath, e.guard); err != nil {
		return RunMeta{}, err
	}
	if err := e.writeJSON(metaPath, m); err != nil {
		return RunMeta{}, err
	}
	return m, e.lease.SealStoppedRun(e.auth, e.provenanceWithOpenProver(m, models))
}

type winner struct {
	id      string
	files   map[string][]byte
	audit   verifier.Receipt
	elapsed time.Duration
}

func (e *proofEngine) publishWin(ctx context.Context, w *winner) (RunMeta, error) {
	m := e.metaFor(proved, w.elapsed)
	m.SimplifyOutcome = "pending"
	before := e.guard.BestSorryCount
	e.guard.Status, e.guard.BestSorryCount, e.guard.ConsecutiveStallWaves = proved, 0, 0
	if err := syncHintsAtBoundary(e.root, m.WavesUsed); err != nil {
		return RunMeta{}, err
	}
	idx, err := proof.VerifyVault(e.root.Name(), e.problem.ChallengeSHA256)
	if err != nil {
		return RunMeta{}, err
	}
	contributors := map[string]bool{}
	for _, v := range idx.Entries {
		if digest(w.files["Solution/Vault/"+v.Slug+".lean"]) == v.SourceSHA256 {
			contributors[v.BranchID] = true
		}
	}
	if err := proof.FinalizeWinningCitations(e.root.Name(), w.id, slices.Sorted(maps.Keys(contributors)), e.dispositions); err != nil {
		return RunMeta{}, err
	}
	graph, err := e.finalGraph(w.files, w.audit.ResolvedProofDecl)
	if err != nil {
		return RunMeta{}, err
	}
	audit, err := novelty.Canonical(w.audit)
	if err != nil {
		return RunMeta{}, err
	}
	models, err := e.openModels()
	if err != nil {
		return RunMeta{}, err
	}
	gen, err := generationForWithOpenProver(m, e.guard, graph, w.files, audit, e.problem.RunID, e.problem.ChallengeSHA256, models, nil)
	if err != nil {
		return RunMeta{}, err
	}
	gen.Provenance.SchemaVersion = e.publicationSchema()
	if err = e.lease.CommitGeneration(e.auth, gen); err != nil {
		return RunMeta{}, err
	}
	// Generation X is now irrevocable. Post-proof polish can neither change
	// its wall/epoch accounting nor turn a cancellation into a guard stop.
	e.current.sorry = 0
	logErr := e.logWave(ctx, before)
	_, err = e.lease.Simplify(ctx, proof.SimplifyOptions{RunDir: e.root.Name(), PolicyPath: e.policyPath, TrustDir: e.auth.TrustDir,
		RepoRoot: e.options.RepoRoot, LeanRoot: e.options.LeanRoot, VerifyTimeout: proof.Tier1Reserve, Runner: e.simplifyTurn})
	if err != nil {
		if recoverErr := e.polishFailure(); recoverErr != nil {
			return m, errors.Join(err, recoverErr)
		}
	}
	if proofErr := e.proof(); proofErr != nil {
		return m, errors.Join(err, proofErr)
	}
	if e.meta.Status != proved || e.meta.WavesUsed != m.WavesUsed || e.meta.WallMinutes != m.WallMinutes {
		return m, errors.New("post-proof accounting drift")
	}
	return e.meta, logErr
}

// Setup can fail before the simplifier's own one-shot reservation, e.g. if
// the post-proof context has already expired. Record the failed attempt,
// not a fictitious successful polish or a new launch on the next invocation.
func (e *proofEngine) polishFailure() error {
	if err := e.lease.RecoverCommit(e.auth); err != nil {
		return err
	}
	p, err := e.lease.VerifyProvenance(e.policy)
	if err != nil {
		return err
	}
	entries, err := proof.VerifyRunLedger(e.root.Name(), e.policy, e.problem.RunID)
	if err != nil {
		return err
	}
	m, _, err := readJSON[RunMeta](e.root, metaPath)
	if err != nil {
		return err
	}
	if m.SimplifyOutcome == "pending" && uint64(len(entries)) == p.LedgerHeadSeq {
		return e.appendEvent(proof.RunLedgerEntry{Event: "simplify_rollback", Role: "reserve_unavailable"})
	}
	return nil
}

// Recovery never starts a paid session. The host lease is the settlement
// journal; an inflight reservation without that journal cannot be guessed away.
func (e *proofEngine) reconcileColab(ctx context.Context, epochs int) error {
	ctrl, err := proof.NewColabCUController(e.colabOptions(max(1, epochs)))
	if err != nil {
		return err
	}
	if err := ctrl.ReconcileOrphans(ctx); err != nil {
		return err
	}
	const path = proofDir + "/.colab_cu_state.json"
	if present(e.root, path) {
		state, _, err := readJSON[proof.ColabCUState](e.root, path)
		if err != nil || state.Validate() != nil || state.InflightSession != nil {
			return errors.Join(proof.ErrOrphanSessionUnconfirmed, err)
		}
	}
	return e.pinned()
}

func (e *proofEngine) recoverRun(ctx context.Context) (RunMeta, error) {
	if present(e.root, "06_paper") || present(e.root, "07_referee") {
		return RunMeta{}, errors.New("cannot recover a proof after manuscript handoff")
	}
	entries, err := proof.VerifyRunLedger(e.root.Name(), e.policy, e.problem.RunID)
	if err != nil {
		return RunMeta{}, err
	}
	state, err := replayLedger(entries)
	if err != nil || state.testOnly || state.epochs > e.problem.BudgetCap.MaxWaves {
		return RunMeta{}, errors.Join(err, errors.New("invalid authoritative recovery history"))
	}
	if err = e.lease.RecoverCommit(e.auth); err != nil {
		return RunMeta{}, err
	}
	if state.mode != "" {
		e.mode = state.mode
	} else if state.epochs > 1 {
		e.mode = portfolio
	}
	if present(e.root, provenancePath) {
		return e.recoverSealed(ctx, state)
	}
	if state.imported || state.polish || state.lastRecovery == "recovery_preserved_proved" || present(e.root, solutionDir) || present(e.root, auditPath) {
		return RunMeta{}, errors.New("missing committed proof generation")
	}
	e.families = state.families
	e.options.StrategistFamily = state.strategist
	if state.strategist == "" && len(state.families) == 2 {
		// Legacy enrollment had no role. Only the non-prover could plan.
		for _, family := range state.families {
			if family != e.problem.ProverFamily {
				e.options.StrategistFamily = family
			}
		}
	}
	if err := e.metaFor(interrupted, 0).checkFamilies(e.problem, e.policy); err != nil {
		return RunMeta{}, err
	}
	if err := e.reconcileColab(ctx, state.epochs); err != nil {
		return RunMeta{}, err
	}
	if err := e.retirePending(state, false); err != nil {
		return RunMeta{}, err
	}
	if err := e.clearOrphanToken(); err != nil {
		return RunMeta{}, err
	}
	if err := e.reconcileOrphanCriticReviews(); err != nil {
		return RunMeta{}, err
	}
	if err := e.checkEgress(); err != nil {
		return RunMeta{}, err
	}
	if e.mode == portfolio || present(e.root, colabEgressPath) || present(e.root, proofDir+"/leaf_audits") {
		if err := proof.ReconcileEgressRecords(e.root.Name(), e.auth, e.problem.RunID); err != nil {
			return RunMeta{}, err
		}
	}
	if err := e.restoreCheckpoint(state.epochs); err != nil {
		return RunMeta{}, err
	}
	if err := e.recheck(ctx); err != nil {
		return RunMeta{}, err
	}
	if state.lastRecovery == "" {
		if err := e.appendEvent(proof.RunLedgerEntry{Event: "recovery_interrupted", Epoch: state.epochs}); err != nil {
			return RunMeta{}, err
		}
	}
	start, _ := time.Parse(time.RFC3339Nano, entries[0].TimestampUTC)
	return e.sealStop(interrupted, max(0, time.Since(start)))
}

func (e *proofEngine) recoverSealed(ctx context.Context, state ledgerState) (RunMeta, error) {
	if err := e.reconcileColab(ctx, state.epochs); err != nil {
		return RunMeta{}, err
	}
	if err := e.proof(); err != nil {
		return RunMeta{}, err
	}
	if e.meta.Status == interrupted && state.lastRecovery == "recovery_interrupted" {
		return e.meta, nil
	}
	if err := e.checkAudit(); err != nil {
		return RunMeta{}, err
	}
	if state.lastRecovery == "recovery_preserved_proved" && len(state.pending) == 0 {
		return e.meta, nil
	}
	if e.meta.SimplifyOutcome == "pending" {
		if err := e.retirePending(state, true); err != nil {
			return RunMeta{}, err
		}
		if err := e.recoverPolish(); err != nil {
			return e.meta, err
		}
	}
	if state.lastRecovery == "" || len(state.pending) > 0 {
		if err := e.appendEvent(proof.RunLedgerEntry{Event: "recovery_preserved_proved", Epoch: e.meta.WavesUsed}); err != nil {
			return e.meta, err
		}
	}
	if err := syncHintsAtBoundary(e.root, e.meta.WavesUsed); err != nil {
		return e.meta, err
	}
	return e.meta, e.proof()
}

// A signed post-head simplification reservation forces the lower-level
// one-shot state machine into recoverOnly, even if the mutable state file
// was reset. Never enter the simplifier on a fresh, unattempted baseline.
func (e *proofEngine) recoverPolish() error {
	p, err := e.lease.VerifyProvenance(e.policy)
	if err != nil {
		return err
	}
	entries, err := proof.VerifyRunLedger(e.root.Name(), e.policy, e.problem.RunID)
	if err != nil {
		return err
	}
	if uint64(len(entries)) < p.LedgerHeadSeq {
		return proof.ErrInvalid
	}
	for _, entry := range entries[p.LedgerHeadSeq:] {
		if entry.Event == "simplify_launch" || entry.Event == "simplify_rollback" {
			_, err := e.lease.Simplify(context.Background(), proof.SimplifyOptions{RunDir: e.root.Name(), PolicyPath: e.policyPath, TrustDir: e.auth.TrustDir})
			return err
		}
	}
	return nil
}

func (e *proofEngine) retirePending(s ledgerState, post bool) error {
	for _, id := range slices.Sorted(maps.Keys(s.pending)) {
		event := s.pending[id]
		if post != (event.Event == "simplify_launch") {
			return proof.ErrInvalid
		}
		if err := e.retireTab(id); err != nil {
			return err
		}
		// One terminal recovery record retires the entire polish suffix.
		if post {
			continue
		}
		if err := e.appendEvent(proof.RunLedgerEntry{Event: "worker_retired", Family: event.Family, ControllerTabID: id, Role: event.Role, Epoch: event.Epoch}); err != nil {
			return err
		}
	}
	return nil
}

func (e *proofEngine) clearOrphanToken() error {
	const token = proofDir + "/.strategist_token"
	f, err := openRegular(e.root, token)
	if errors.Is(err, fs.ErrNotExist) {
		return nil
	}
	if err != nil {
		return err
	}
	defer f.Close()
	if err := syscall.Flock(int(f.Fd()), syscall.LOCK_EX|syscall.LOCK_NB); err != nil {
		return err
	}
	if _, err := hintIdentity(e.root, token, f); err != nil {
		return err
	}
	return e.root.Remove(token)
}

func (e *proofEngine) restoreCheckpoint(epochs int) error {
	if present(e.root, guardPath) {
		if err := decode(e.root, guardPath, &e.guard); err != nil {
			return err
		}
	}
	if e.guard.WavesCompleted > epochs {
		return errors.New("guard exceeds signed epoch history")
	}
	e.guard.WavesCompleted = epochs
	e.guard.Status = interrupted
	if !e.guard.valid(e.problem, e.metaFor(interrupted, 0)) {
		return proof.ErrInvalid
	}
	e.graph = e.newGraph()
	if present(e.root, graphPath) {
		raw, err := e.pin.ReadFile(graphPath, 64<<20)
		if err != nil || proof.Decode(raw, &e.graph) != nil || len(e.graph.Nodes) == 0 || e.graph.Nodes[0].ID != "target" {
			return proof.ErrInvalid
		}
		if e.graph.Phase == portfolio {
			e.mode = portfolio
		}
		if e.graph.Phase != e.mode || e.graph.Nodes[0].Name != e.problem.TargetDecl {
			return proof.ErrInvalid
		}
	}
	e.hideBranchSources()
	// A crash may fall between Vault index fsync and graph publication.
	idx, err := proof.VerifyVault(e.root.Name(), e.problem.ChallengeSHA256)
	if err != nil {
		return err
	}
	for _, v := range idx.Entries {
		if err := e.showVault(v); err != nil {
			return err
		}
	}
	if err := proof.InitProofLogs(e.root.Name()); err != nil {
		return err
	}
	rows, err := readEvidenceLog[proof.SubLemmaScreenRecord](e.root, falsifyPath, "")
	if err != nil {
		return err
	}
	screens, err := indexScreens(rows)
	if err != nil {
		return err
	}
	for i := range e.graph.Nodes {
		n := &e.graph.Nodes[i]
		if n.Status != "falsified" {
			continue
		}
		s := screens[screenKey{n.BranchID, n.StatementRef()}]
		if s.Verdict != "falsified" {
			return proof.ErrInvalid
		}
		if s.SchemaVersion == proof.SubLemmaScreenSchemaV1 {
			n.Status = "superseded"
			n.ObstructionIDs = nil
		}
	}
	latest := map[[2]string]int{}
	for _, s := range rows {
		latest[[2]string{s.BranchID, s.NodeID}] = s.NodeRevision
	}
	for _, s := range rows {
		if s.Verdict != "falsified" || s.SchemaVersion == proof.SubLemmaScreenSchemaV1 {
			continue
		}
		if err := proof.VerifyScreenReplay(e.root.Name(), e.policy, s); err != nil {
			return err
		}
		if s.NodeRevision == latest[[2]string{s.BranchID, s.NodeID}] {
			if err := proof.RecoverRefutation(e.root.Name(), e.policy, s); err != nil {
				return err
			}
		}
	}
	if err := e.absorbObstructions(); err != nil {
		return err
	}
	if err := e.rescreenLegacy(screens); err != nil {
		return err
	}
	// Validate the resulting links before signing an interrupted generation.
	return e.checkNodeEvidence(e.graph, proof.ProofProvenance{EngineVersion: version.BaseVersion()})
}

// Keep a descriptor-bound inventory (including ctime) around the entire
// verifier call. Even editing and reverting to identical bytes is a change.
type frozenTree struct {
	pin    *proof.PinnedDir
	files  map[string][]byte
	stamps map[string]os.FileInfo
}

func (f *frozenTree) unchanged() error {
	fd, err := f.pin.BindFile()
	if err != nil {
		return err
	}
	defer fd.Close()
	root, err := os.OpenRoot(fmt.Sprintf("/proc/self/fd/%d", fd.Fd()))
	if err != nil {
		return err
	}
	defer root.Close()
	count := 0
	err = fs.WalkDir(root.FS(), ".", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		st, err := d.Info()
		if err != nil || st.Mode()&os.ModeSymlink != 0 {
			return proof.ErrUnsafePath
		}
		if before := f.stamps[path]; before != nil {
			if !os.SameFile(before, st) || before.Sys().(*syscall.Stat_t).Ctim != st.Sys().(*syscall.Stat_t).Ctim {
				return errRotated
			}
		} else {
			f.stamps[path] = st
		}
		if d.IsDir() {
			return nil
		}
		raw, err := f.pin.ReadFile(path, maxSource)
		want, ok := f.files["Solution/"+path]
		if err != nil || !ok || !bytes.Equal(raw, want) {
			return errRotated
		}
		count++
		return nil
	})
	if err != nil {
		return err
	}
	if count != len(f.files) {
		return errRotated
	}
	return f.pin.Verify()
}

func (e *proofEngine) verifyBranch(ctx context.Context, b *branch, result *branchResult) (*winner, error) {
	f := frozenTree{pin: e.branchPins[b.id()], files: result.files, stamps: map[string]os.FileInfo{}}
	if err := f.unchanged(); err != nil {
		return nil, err
	}
	// verifyImport performs the same independent Explorer replay on a private
	// scratch copy and holds a batch permit through the kernel's waitpid.
	var rec verifier.Receipt
	verify := func(ctx context.Context, o verifier.Options) (verifier.Receipt, error) {
		deadline, _ := ctx.Deadline()
		o.Timeout = time.Until(deadline)
		if o.Timeout <= 0 {
			return rec, context.DeadlineExceeded
		}
		pin, err := proof.PinDir(o.SolutionPath)
		if err != nil {
			return rec, err
		}
		defer pin.Close()
		input := frozenTree{pin: pin, files: f.files, stamps: map[string]os.FileInfo{}}
		if err := input.unchanged(); err != nil {
			return rec, err
		}
		rec, err = e.verify(ctx, o)
		if changed := input.unchanged(); changed != nil {
			return rec, fmt.Errorf("verifier input changed: %w", changed)
		}
		return rec, err
	}
	audit, err := e.verifyImport(ctx, e.options.LeanRoot, importSource{files: f.files}, verify, e.tools.budget, func() error { return errors.Join(f.unchanged(), e.recheck(ctx)) })
	if changed := f.unchanged(); changed != nil {
		return nil, fmt.Errorf("edit during verify: %w", changed)
	}
	e.last = rec
	if err != nil {
		// A wall timeout can still reach finishEpoch. Never count unverified
		// zero-sorry text, even if verification itself was interrupted.
		result.scan = screen{}
		if rec.Status != "rejected" || !rec.SandboxEnforced || ctx.Err() != nil || errors.Is(err, errRotated) || errors.Is(err, proof.ErrUnsafePath) {
			return nil, errors.Join(err, ctx.Err())
		}
		result.messages = append(result.messages, rec.FailureCode, rec.FailureDetail)
		return nil, e.checkpoint("kernel_rejected:" + b.id())
	}
	win := &winner{id: b.id(), files: f.files, audit: audit, elapsed: time.Since(e.started)}
	if err := e.checkpoint("kernel_pass:" + b.id()); err != nil {
		return nil, err
	}
	return win, nil
}
