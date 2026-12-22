package proof

import (
	"bytes"
	"context"
	"crypto/rand"
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"time"
	"unicode"
	"unicode/utf8"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/v6/tracks"
	"autoresearcher/internal/v6/verifier"
)

const (
	Tier1Reserve   = 8 * time.Minute
	Tier2Reserve   = 25 * time.Minute
	FinderLimit    = 8 * time.Minute
	transformLimit = 2 * time.Minute
	verifyReserve  = 6 * time.Minute
	simplifyWork   = ".simplify_work"
)

// SimplifyTurn is the trusted adapter boundary, not model-supplied IPC. The
// finder gets byte copies only. The editor gets a pin to a disposable Solution
// directory; the adapter must bind its descriptor and wait for exit on cancel.
type SimplifyTurn struct {
	RunID, ControllerTabID, Role, Family, TargetDecl string
	Pass                                             int
	EvidenceFiles                                    map[string][]byte
	Findings                                         SimplifyFindings
	RWDir                                            string
	Solution                                         *PinnedDir
}

// RunnerTask binds both runner adapters to the same budget and instructions.
func (t SimplifyTurn) RunnerTask(ctx context.Context) (string, int, error) {
	maxDur := Tier2Reserve
	if t.Role == "simplify-finder" {
		maxDur = FinderLimit
	} else if t.Role != "simplify-editor" {
		return "", 0, ErrInvalid
	}
	remaining := maxDur
	if deadline, ok := ctx.Deadline(); ok {
		remaining = min(time.Until(deadline), maxDur)
	}
	if remaining <= 0 {
		return "", 0, context.DeadlineExceeded
	}
	seconds := min(int((remaining+time.Second-1)/time.Second), int(maxDur/time.Second))
	if seconds < 1 {
		return "", 0, context.DeadlineExceeded
	}
	task := fmt.Sprintf("Follow skills/proof-simplify/SKILL.md for %s, pass %d. Frozen target: %s. Return the skill's exact JSON as structured_json.", t.Role, t.Pass, t.TargetDecl)
	if t.Role == "simplify-finder" {
		task += fmt.Sprintf(" Hard time limit: %ds (<= 8m). Emit valid ar.simplify_findings.v1 JSON", seconds)
		if t.Pass == 2 {
			task += " before 50% of this turn elapses. Do not scan small modules. Inspect only the top 2–3 largest remaining modules by LOC; return the 8–15 highest-yield safe reductions."
		} else {
			task += " before 70% of this turn elapses. On multi-module proofs > 500 LOC, work in descending LOC order (> 200 LOC first). Aim for 25–45 non-overlapping findings across all five axes targeting 12–18% total LOC reduction or more. Factor repeated blocks, collapse tactic chains and remove dead helpers and aliases."
		}
		task += t.finderModules()
	} else {
		task += fmt.Sprintf(" Apply only independently checked findings from findings.json. Hard time limit: %ds (leave >= 5m for controller verification).", seconds)
		task += " Sort by expected LOC saved, highest-yield multi-line edits in the largest modules first. Batch per file without redundant full reads. Return findings_applied JSON."
		if t.Pass == 2 {
			task += " Finish promptly, leaving >= 5 minutes for final comparator + leanchecker verification. Return immediately if no editing time remains."
		} else {
			task += " Finish edits in <= 6 minutes to leave room for controller verification and an optional Pass 2."
		}
	}
	return task, seconds, nil
}

// Rank the current snapshot here so a read-only finder need not open every
// module just to count lines. Break ties by path for reproducible prompts.
func (t SimplifyTurn) finderModules() string {
	loc := make(map[string]int)
	for name, raw := range t.EvidenceFiles {
		if strings.HasPrefix(name, "Solution/") && strings.HasSuffix(name, ".lean") {
			loc[name] = len(sourceLines(raw))
		}
	}
	names := slices.Sorted(maps.Keys(loc))
	slices.SortStableFunc(names, func(a, b string) int { return loc[b] - loc[a] })
	if t.Pass == 2 && len(names) > 3 {
		names = names[:3]
	}
	var modules strings.Builder
	for _, name := range names {
		fmt.Fprintf(&modules, "\n%s: %d LOC", name, loc[name])
	}
	return modules.String()
}

// SimplifyRunner returns only the role's structured_json, never a verifier result.
type SimplifyRunner func(context.Context, SimplifyTurn) ([]byte, error)

type SimplifyOptions struct {
	RunDir, PolicyPath, TrustDir, RepoRoot, LeanRoot string
	FinderFamily, EditorFamily                       string
	VerifyTimeout                                    time.Duration
	Runner                                           SimplifyRunner
}

// Only in-package tests can replace the kernel, clock-independent batch
// authority, or deterministic transformer. None is reachable from CLI flags.
type simplifyTools struct {
	budget  *Budget
	explore func(context.Context, *simplifier) ([]string, error)
	verify  func(context.Context, verifier.Options) (verifier.Receipt, error)
	stop    func(string) error
}

type verifiedSolution struct {
	files   map[string][]byte
	audit   []byte
	metrics paper.SolutionMetrics
}

type simplifier struct {
	*RunMutation
	options    SimplifyOptions
	tools      simplifyTools
	auth       Authority
	problem    admission.Problem
	challenge  []byte
	provenance ProofProvenance
	baseline   generationFiles
	audit      verifier.Receipt
	best       verifiedSolution
	receipt    SimplifyReceipt
	work       *PinnedDir
}

// Simplify is the standalone entry point. A missing proof is not permission
// to bootstrap a new 04_proof directory or create an empty ledger.
func Simplify(ctx context.Context, o SimplifyOptions) (SimplifyReceipt, error) {
	stage, err := openStage(o.RunDir, false)
	if err != nil {
		return SimplifyReceipt{}, err
	}
	defer stage.Close()
	// Every v4 bootstrap already created the permanent lock. Do not add
	// files to an unauthenticated legacy directory just to reject it.
	if _, err := stage.root.Lstat(mutationLock); err != nil {
		return SimplifyReceipt{}, err
	}
	m, err := AcquireRunMutationExclusive(o.RunDir)
	if err != nil {
		return SimplifyReceipt{}, err
	}
	defer m.Close()
	if err = stage.Verify(); err != nil {
		return SimplifyReceipt{}, err
	}
	return m.Simplify(ctx, o)
}

// Simplify also supports a proof-run controller already holding LOCK_EX.
func (m *RunMutation) Simplify(ctx context.Context, o SimplifyOptions) (SimplifyReceipt, error) {
	return m.simplify(ctx, o, simplifyTools{explore: runCompressor, verify: verifier.Verify})
}

func (m *RunMutation) simplify(ctx context.Context, o SimplifyOptions, tools simplifyTools) (SimplifyReceipt, error) {
	var zero SimplifyReceipt
	s := &simplifier{RunMutation: m, options: o, tools: tools}
	if err := s.admit(ctx); err != nil {
		return zero, err
	}
	recovered, err := s.load()
	if err != nil {
		return zero, err
	}
	if recovered {
		return s.receipt, nil
	}
	if s.tools.budget == nil {
		s.tools.budget, err = NewBudget()
		if err != nil {
			return zero, err
		}
		defer s.tools.budget.Close()
	}
	if err = s.reserve(ctx); err != nil {
		return zero, err
	}
	defer s.work.Close()
	if err = s.polish(ctx); err == nil {
		err = s.publishGeneration()
	}
	if err != nil {
		if s.tools.stop == nil { // Injected crashes must leave their durable boundary intact.
			err = errors.Join(err, s.recoverOnly())
		}
		return zero, err
	}
	return s.receipt, nil
}

func (s *simplifier) writable() error {
	if !s.exclusive {
		return fs.ErrPermission
	}
	if err := s.identity(); err != nil {
		return err
	}
	for _, dir := range []string{"06_paper", "07_referee"} {
		if _, err := s.root.root.Lstat(dir); !errors.Is(err, fs.ErrNotExist) {
			return fmt.Errorf("proof-simplify requires %s absent", dir)
		}
	}
	return nil
}

// Evaluate replays the signed live clearance (policy TTL <= 24h), exact
// manifest, local Layer 1 and falsification receipt. A Stage 3 prefix PASS
// alone allows HOLD, so also require a matching on-disk positive scorecard.
func (s *simplifier) admit(ctx context.Context) error {
	if err := s.writable(); err != nil {
		return err
	}
	o := &s.options
	if o.VerifyTimeout == 0 {
		o.VerifyTimeout = Tier1Reserve
	}
	if o.VerifyTimeout < 0 || o.VerifyTimeout > Tier1Reserve {
		return errors.New("invalid verification timeout")
	}
	root, err := filepath.Abs(o.RunDir)
	if err != nil || root != s.root.path {
		return ErrUnsafePath
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	p, err := admission.ValidateIntake(root, o.PolicyPath)
	if err != nil {
		return err
	}
	card, err := admission.Evaluate(root, o.PolicyPath)
	raw, encErr := novelty.Canonical(p)
	if err != nil || encErr != nil || !card.Admitted() || card.HardFail || !card.NoveltyClearance || card.ProblemSHA256 != digest(raw) {
		return errors.New("proof-simplify requires fresh positive live admission")
	}
	if err = admission.CheckScorecard(root, card); err != nil {
		return err
	}
	s.problem = p
	s.challenge, err = s.root.ReadFile(admission.ChallengePath, 32<<20)
	if err != nil || digest(s.challenge) != p.ChallengeSHA256 {
		return fmt.Errorf("%w: changed challenge", ErrInvalid)
	}
	rel, err := filepath.Rel(root, o.TrustDir)
	if err != nil || filepath.IsLocal(rel) {
		return errors.New("external trust directory required")
	}
	s.auth.TrustDir = o.TrustDir
	s.auth.Policy, err = novelty.LoadPolicy(o.PolicyPath)
	return err
}

// Do not start a new compute turn on the strength of an admission that
// expired while waiting for a lease, verifier, or earlier model turn.
func (s *simplifier) freshClearance() error {
	raw, err := s.root.ReadFile(admission.ClearancePath, 32<<20)
	if err != nil {
		return err
	}
	var bundle novelty.ClearanceBundle
	manifest, err := s.problem.ToCandidateManifest()
	if err != nil || novelty.Decode(raw, &bundle) != nil || !reflect.DeepEqual(bundle.Manifest, manifest) {
		return fmt.Errorf("%w: clearance changed", ErrInvalid)
	}
	return novelty.VerifyClearance(bundle, s.auth.Policy, s.problem.ProverFamily, time.Now())
}

// Even a prepared journal must not authorize writes to a non-authoritative
// run. Authenticate the complete previous generation before undoing any swap.
func (s *simplifier) loadBaseline() (bool, error) {
	raw, err := s.stage.ReadFile(journalName, maxArtifact)
	journal := err == nil
	if !journal && !errors.Is(err, fs.ErrNotExist) {
		return false, err
	}
	var j commitJournal
	if journal && (novelty.Decode(raw, &j) != nil || !j.HasPrevGeneration || !oneOf(j.Phase, "prepared", "committed")) {
		return false, ErrRecoveryRequired
	}
	if j.Phase == "prepared" {
		prev, err := s.stage.subdir(prevDir, false)
		if err != nil {
			return false, err
		}
		defer prev.Close()
		s.baseline, _, err = s.previous(prev, j)
		if err != nil {
			return false, err
		}
	} else if s.baseline, _, err = s.liveFiles(); err != nil {
		return false, err
	}
	p, err := s.verifyFiles(s.auth.Policy, s.baseline)
	if err != nil {
		return false, err
	}
	if !p.Authoritative || p.Status != "proved" || p.RunID != s.problem.RunID || p.ChallengeSHA256 != s.problem.ChallengeSHA256 || p.ProverFamily != s.problem.ProverFamily {
		return false, errors.New("proof-simplify requires an authoritative proved generation for this intake")
	}
	s.provenance = p
	for _, family := range []*string{&s.options.FinderFamily, &s.options.EditorFamily} {
		if *family == "" {
			*family = p.ProverFamily
		}
		if !slices.Contains(p.ContributingFamilies, *family) {
			return false, errors.New("simplification family did not contribute to this proof")
		}
	}
	return journal, nil
}

func (s *simplifier) boundAudit(a verifier.Receipt) bool {
	goal := s.problem.ChallengeDecl
	if goal == "" {
		goal = s.problem.TargetDecl
	}
	return a.TargetDecl == s.problem.TargetDecl && a.ChallengeSHA256 == s.problem.ChallengeSHA256 &&
		(a.ResolvedProofDecl == a.TargetDecl || strings.HasSuffix(a.ResolvedProofDecl, "."+a.TargetDecl)) &&
		(a.ResolvedGoalDecl == goal || a.ResolvedGoalDecl == "Challenge."+goal) &&
		(a.ChallengeDecl == s.problem.ChallengeDecl || s.problem.ChallengeDecl == "" && a.ChallengeDecl == a.ResolvedGoalDecl) &&
		local(a.ChallengePath) && filepath.Base(a.ChallengePath) == "Challenge.lean"
}

func (s *simplifier) load() (bool, error) {
	journal, err := s.loadBaseline()
	if err != nil {
		return false, err
	}
	var state SimplifyState
	if Decode(s.baseline[stateName], &state) != nil || Decode(s.baseline[simplifyName], &s.receipt) != nil ||
		novelty.Decode(s.baseline[auditName], &s.audit) != nil || !s.boundAudit(s.audit) || state.Status != s.receipt.Outcome {
		return false, fmt.Errorf("%w: unbound simplification input", ErrInvalid)
	}
	// Test signing on the authenticated payload before reserving the attempt
	// or undoing a swap. A wrong trust root must not leave a partial rollback.
	if _, err := novelty.SignV3(s.auth.TrustDir, s.auth.Policy, novelty.V4ProofMeta, s.provenance); err != nil {
		return false, err
	}
	if journal {
		if err := s.RecoverCommit(s.auth); err != nil {
			return false, err
		}
		if state.Status != "pending" {
			return true, nil
		}
	}
	if state.Status != "pending" {
		return false, errors.New("proof simplification already completed")
	}
	entries, err := readLedger(s.stage, s.auth.Policy, s.provenance.RunID)
	if err != nil {
		return false, err
	}
	if err := s.provenance.checkHead(entries); err != nil {
		return false, err
	}
	// Recovery may precede the first simplification. A signed simplification
	// event still blocks compute even if the mutable reservation was reset.
	attempted := slices.ContainsFunc(entries[s.provenance.LedgerHeadSeq:], func(e RunLedgerEntry) bool {
		return oneOf(e.Event, "simplify_launch", "simplify_rollback")
	})
	if journal || state.Attempted || attempted {
		return true, s.recoverOnly()
	}
	files := make(map[string][]byte, len(s.audit.SolutionFiles))
	for _, f := range s.audit.SolutionFiles {
		files[f.Path] = s.baseline[f.Path]
	}
	s.best = verifiedSolution{files, s.baseline[auditName], paper.AnalyzeSolutionBytes(s.challenge, files)}
	return false, nil
}

// Recovery preserves the exact signed generation, including its pending
// receipt. Only the durable reservation and append-only suffix record the crash.
func (s *simplifier) recoverOnly() error {
	if err := s.RecoverCommit(s.auth); err != nil {
		return err
	}
	// A cleanup or fsync error can come after the commit became durable.
	// Never reset a newly published generation to pending or roll it back.
	live, err := s.stage.ReadFile(provenanceName, maxArtifact)
	if err != nil {
		return err
	}
	if !bytes.Equal(live, s.baseline[provenanceName]) {
		return nil
	}
	if err := s.markAttempted(); err != nil {
		return err
	}
	return errors.Join(s.recordRollback(s.auth, s.provenance), s.clearDirs(simplifyWork))
}

func (s *simplifier) markAttempted() error {
	data, err := novelty.Canonical(SimplifyState{SchemaVersion: SimplifyStateSchema, Status: "pending", Attempted: true})
	if err != nil {
		return err
	}
	return s.stage.WriteAtomic(stateName, data)
}

func (s *simplifier) reserve(ctx context.Context) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if s.options.Runner == nil && triggerTier2(s.best.metrics) {
		return errors.New("mandatory simplification runner unavailable")
	}
	if _, err := s.stage.root.Lstat(simplifyWork); !errors.Is(err, fs.ErrNotExist) {
		return ErrUnsafePath
	}
	if err := s.writable(); err != nil {
		return err
	}
	if err := s.freshClearance(); err != nil {
		return err
	}
	if err := s.markAttempted(); err != nil {
		return err
	}
	if err := s.launch("compressor", "", ""); err != nil {
		return err
	}
	var err error
	s.work, err = s.stage.subdir(simplifyWork, true)
	return err
}

func (s *simplifier) launch(role, family, id string) error {
	_, err := appendLedger(s.stage, s.auth, RunLedgerEntry{RunID: s.problem.RunID, Event: "simplify_launch", Role: role, Family: family, ControllerTabID: id})
	return err
}

func triggerTier2(m paper.SolutionMetrics) bool {
	return m.SolutionLOC > 300 || m.CaseSplitCount >= 12 || m.RepetitionGroupCount > 0
}

func secondPass(promoted bool, entryLOC, before, after int, remaining time.Duration) bool {
	if !promoted || remaining < verifyReserve || after >= before {
		return false
	}
	gain := before - after
	if entryLOC > 500 {
		return gain*50 >= before || gain >= 15
	}
	return after > 300 && gain*10 >= before
}

func (s *simplifier) polish(ctx context.Context) error {
	start := time.Now()
	m := s.best.metrics
	s.receipt = SimplifyReceipt{SchemaVersion: SimplifyReceiptSchema, Attempted: true, Outcome: "no_gain",
		Tier1LOCBefore: m.SolutionLOC, DeclsBefore: m.SolutionDeclCount, BaselineAuditSHA256: digest(s.best.audit)}
	tier1, cancel := context.WithTimeout(ctx, Tier1Reserve)
	gain, err := s.tier1(tier1)
	cancel()
	if err = s.recordResult(gain, err, "tier1_only"); err != nil {
		return err
	}
	r := &s.receipt
	r.Tier1LOCAfter = s.best.metrics.SolutionLOC
	r.Tier2LOCBefore = r.Tier1LOCAfter
	r.Tier2Triggered = triggerTier2(s.best.metrics)
	// Start from the parent, never from the expired Tier 1 context.
	if r.Tier2Triggered {
		if err := s.tier2(ctx); err != nil {
			return err
		}
	}
	r.Tier2LOCAfter, r.DeclsAfter = s.best.metrics.SolutionLOC, s.best.metrics.SolutionDeclCount
	r.FinalAuditSHA256 = digest(s.best.audit)
	var final verifier.Receipt
	if err := novelty.Decode(s.best.audit, &final); err != nil {
		return err
	}
	r.ComparatorPass, r.LeancheckerPass, r.SandboxEnforced = final.ComparatorPass, final.LeancheckerPass, final.SandboxEnforced
	r.SorryCount, r.ElapsedMS = final.SorryCount, time.Since(start).Milliseconds()
	return r.Validate()
}

func (s *simplifier) recordResult(gain bool, err error, outcome string) error {
	if gain {
		s.receipt.Outcome, s.receipt.AntiGolfPass = outcome, true
	} else if err != nil {
		if !s.receipt.AntiGolfPass {
			s.receipt.Outcome = "rolled_back"
			if errors.Is(err, context.DeadlineExceeded) || errors.Is(err, context.Canceled) {
				s.receipt.Outcome = "skipped_budget"
			}
		}
		return s.recordRollback(s.auth, s.provenance)
	}
	return nil
}

func (s *simplifier) tier1(ctx context.Context) (bool, error) {
	explore, cancel := context.WithTimeout(ctx, transformLimit)
	defer cancel()
	lease, err := s.tools.budget.AcquireBatch(explore)
	if err != nil {
		return false, err
	}
	defer lease.Close()
	stages, err := s.tools.explore(explore, s)
	if err = errors.Join(err, explore.Err()); err != nil {
		return false, err
	}
	cancel()
	if len(stages) > 6 || !unique(stages) {
		return false, ErrInvalid
	}
	check, done := context.WithTimeout(ctx, verifyReserve)
	defer done()
	if len(stages) == 0 {
		// A no-op exploration still gets one combined check, never a
		// promotion based on the absence of findings.
		dir, err := s.copySolution("unchanged", s.best.files)
		if err != nil {
			return false, err
		}
		defer dir.Close()
		_, err = s.verifyDir(check, dir)
		return false, err
	}
	candidate, count, err := s.verifyPrefixes(check, len(stages))
	if err != nil {
		return false, err
	}
	ids := stages[:count]
	candidate.metrics, err = s.checkCandidate(candidate.files, ids, nil)
	if err != nil {
		return false, err
	}
	return s.promote(check, candidate, ids)
}

var errKernelRejected = errors.New("combined verification failed")

// One combined verification, then and only then a bounded prefix bisect on
// kernel failure. The original signed baseline never needs to be re-verified.
func (s *simplifier) verifyPrefixes(ctx context.Context, count int) (verifiedSolution, int, error) {
	var best verifiedSolution
	low, high, n := 0, count, count
	for {
		dir, err := s.work.subdir(fmt.Sprintf("snapshots/%d/Solution", n-1), false)
		if err != nil {
			return best, 0, err
		}
		candidate, err := s.verifyDir(ctx, dir)
		dir.Close()
		if err == nil {
			low, best = n, candidate
		} else if errors.Is(err, errKernelRejected) {
			high = n
		} else {
			return best, 0, err
		}
		if ctx.Err() != nil {
			return best, 0, ctx.Err()
		}
		if high-low <= 1 {
			if low == 0 {
				return best, 0, err
			}
			return best, low, nil
		}
		n = (high + low) / 2
	}
}

func (s *simplifier) tier2(parent context.Context) error {
	ctx, cancel := context.WithTimeout(parent, Tier2Reserve)
	defer cancel()
	deadline, _ := ctx.Deadline()
	entryLOC := s.receipt.Tier2LOCBefore
	for pass := 1; pass <= 2; pass++ {
		if err := ctx.Err(); err != nil {
			return s.recordResult(false, err, "")
		}
		s.receipt.Tier2Passes++
		before := s.best.metrics.SolutionLOC
		gain, err := s.semanticPass(ctx, pass)
		if err = s.recordResult(gain, err, "promoted"); err != nil {
			return err
		}
		if !secondPass(gain, entryLOC, before, s.best.metrics.SolutionLOC, time.Until(deadline)) {
			break
		}
	}
	return nil
}

func (s *simplifier) turn(ctx context.Context, turn SimplifyTurn) ([]byte, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if s.options.Runner == nil || s.writable() != nil {
		return nil, ErrInvalid
	}
	if err := s.freshClearance(); err != nil {
		return nil, err
	}
	repo, err := tracks.FindRepoRoot(s.options.RepoRoot)
	if err != nil {
		return nil, err
	}
	code, err := PinDir(repo)
	if err != nil {
		return nil, err
	}
	defer code.Close()
	const skillPath = "skills/proof-simplify/SKILL.md"
	skill, err := code.ReadFile(skillPath, 64<<10)
	if err != nil || len(skill) == 0 {
		return nil, fmt.Errorf("%w: missing proof-simplify skill", ErrInvalid)
	}
	turn.ControllerTabID = "simplify-" + strings.ToLower(rand.Text())[:20]
	turn.RunID, turn.TargetDecl = s.problem.RunID, s.problem.TargetDecl
	turn.EvidenceFiles = map[string][]byte{"Challenge.lean": bytes.Clone(s.challenge), skillPath: skill}
	if turn.Solution == nil {
		for name, raw := range s.best.files {
			turn.EvidenceFiles[name] = bytes.Clone(raw)
		}
	} else {
		turn.RWDir = turn.Solution.path
		if err := turn.Solution.Verify(); err != nil {
			return nil, err
		}
	}
	if err := s.launch(turn.Role, turn.Family, turn.ControllerTabID); err != nil {
		return nil, err
	}
	result, err := s.options.Runner(ctx, turn)
	if len(result) > 16<<20 {
		return nil, ErrInvalid
	}
	return result, errors.Join(err, ctx.Err())
}

func finderBudget(ctx context.Context) time.Duration {
	limit := FinderLimit
	if deadline, ok := ctx.Deadline(); ok {
		remaining := time.Until(deadline)
		if remaining <= 0 {
			return 0
		}
		if third := remaining / 3; third < limit {
			limit = third
		}
	}
	return limit
}

func (s *simplifier) semanticPass(ctx context.Context, pass int) (bool, error) {
	finderCtx, finderCancel := context.WithTimeout(ctx, finderBudget(ctx))
	data, err := s.turn(finderCtx, SimplifyTurn{Role: "simplify-finder", Family: s.options.FinderFamily, Pass: pass})
	finderCancel()
	if err != nil {
		return false, err
	}
	var findings SimplifyFindings
	if err := Decode(data, &findings); err != nil {
		return false, err
	}
	if len(findings.Findings) == 0 {
		return false, nil
	}
	byID := map[string]SimplifyFinding{}
	lines := map[string]int{}
	for file, raw := range s.best.files {
		lines[file] = len(sourceLines(raw))
	}
	for _, f := range findings.Findings {
		if f.End > lines[f.File] || !oneOf(f.Axis, "repetition", "tactics", "private", "imports", "algebra") || slices.Contains(s.receipt.FindingsApplied, f.FindingID) {
			return false, ErrInvalid
		}
		byID[f.FindingID] = f
	}
	dir, err := s.copySolution(fmt.Sprintf("pass%d", pass), s.best.files)
	if err != nil {
		return false, err
	}
	defer dir.Close()
	data, err = s.turn(ctx, SimplifyTurn{Role: "simplify-editor", Family: s.options.EditorFamily, Pass: pass, Solution: dir, Findings: findings})
	if err != nil {
		return false, err
	}
	var applied struct {
		IDs []string `json:"findings_applied"`
	}
	if novelty.Decode(data, &applied) != nil || len(applied.IDs) == 0 || !unique(applied.IDs) {
		return false, ErrInvalid
	}
	for _, id := range applied.IDs {
		if _, known := byID[id]; !known {
			return false, fmt.Errorf("%w: unknown applied finding", ErrInvalid)
		}
	}
	// The kernel never operates on the editor's former writable mount.
	files, err := harvestSolution(dir)
	if err != nil {
		return false, err
	}
	metrics, err := s.checkCandidate(files, applied.IDs, byID)
	if err != nil {
		return false, err
	}
	frozen, err := s.copySolution(fmt.Sprintf("verify%d", pass), files)
	if err != nil {
		return false, err
	}
	defer frozen.Close()
	lease, err := s.tools.budget.AcquireBatch(ctx)
	if err != nil {
		return false, err
	}
	defer lease.Close()
	candidate, err := s.verifyDir(ctx, frozen)
	if err != nil {
		return false, err
	}
	if !maps.EqualFunc(files, candidate.files, bytes.Equal) {
		return false, fmt.Errorf("%w: candidate changed after static checks", ErrInvalid)
	}
	candidate.metrics = metrics
	return s.promote(ctx, candidate, applied.IDs)
}

func (s *simplifier) copySolution(parent string, files map[string][]byte) (*PinnedDir, error) {
	for name, raw := range files {
		if !solutionFile(name) {
			return nil, ErrUnsafePath
		}
		if err := s.work.WriteAtomic(parent+"/"+name, raw); err != nil {
			return nil, err
		}
	}
	return s.work.subdir(parent+"/Solution", false)
}

func harvestSolution(d *PinnedDir) (map[string][]byte, error) {
	files := generationFiles{}
	if err := collectSolution(d, "Solution/", files); err != nil {
		return nil, err
	}
	remaining := maxArtifact
	for _, data := range files {
		remaining -= len(data)
		if len(data) == 0 || len(data) > 32<<20 || remaining < 0 || !utf8.Valid(data) {
			return nil, ErrInvalid
		}
	}
	if len(files) == 0 || len(files) >= 256 {
		return nil, ErrInvalid
	}
	return files, nil
}

func (s *simplifier) verifyDir(ctx context.Context, d *PinnedDir) (verifiedSolution, error) {
	var zero verifiedSolution
	files, err := harvestSolution(d)
	if err != nil {
		return zero, err
	}
	p := s.problem
	o := verifier.Options{ChallengePath: filepath.Join(s.root.path, admission.ChallengePath), SolutionPath: d.path,
		TargetDecl: p.TargetDecl, ChallengeDecl: p.ChallengeDecl, Track: p.Track, ProblemID: p.ProblemID,
		LeanRoot: s.options.LeanRoot, Timeout: s.options.VerifyTimeout,
		Clearance: novelty.Config{Domain: p.DomainProfile, ProverFamily: p.ProverFamily, PolicyPath: s.options.PolicyPath,
			ClearancePath: filepath.Join(s.root.path, admission.ClearancePath)}}
	if err := ctx.Err(); err != nil {
		return zero, err
	}
	check, cancel := context.WithTimeout(ctx, o.Timeout)
	defer cancel()
	audit, err := s.tools.verify(check, o)
	if identity := errors.Join(check.Err(), d.Verify()); identity != nil {
		return zero, identity
	}
	if err != nil {
		if errors.Is(err, context.DeadlineExceeded) || errors.Is(err, context.Canceled) {
			return zero, err
		}
		return zero, errors.Join(errKernelRejected, err)
	}
	if !s.boundAudit(audit) || audit.ResolvedProofDecl != s.audit.ResolvedProofDecl || audit.ResolvedGoalDecl != s.audit.ResolvedGoalDecl {
		return zero, fmt.Errorf("%w: verifier declaration drift", ErrInvalid)
	}
	raw, err := novelty.Canonical(audit)
	if err != nil {
		return zero, err
	}
	bound := generationFiles(maps.Clone(files))
	bound[auditName] = raw
	if err := bound.checkAudit(s.provenance); err != nil {
		return zero, err
	}
	return verifiedSolution{files: files, audit: raw}, nil
}

func (s *simplifier) checkCandidate(files map[string][]byte, ids []string, findings map[string]SimplifyFinding) (paper.SolutionMetrics, error) {
	before, after := s.best.metrics, paper.AnalyzeSolutionBytes(s.challenge, files)
	if after.SolutionLOC > before.SolutionLOC || after.SolutionLOC == before.SolutionLOC && after.SolutionDeclCount >= before.SolutionDeclCount {
		return after, errors.New("no strict simplification gain")
	}
	return after, antiGolf(s.best.files, files, s.audit.ResolvedProofDecl, ids, findings)
}

func (s *simplifier) promote(ctx context.Context, candidate verifiedSolution, ids []string) (bool, error) {
	if err := ctx.Err(); err != nil {
		return false, err
	}
	if s.receipt.Outcome != "promoted" {
		s.receipt.FindingsApplied = nil
	}
	s.receipt.FindingsApplied = append(s.receipt.FindingsApplied, ids...)
	s.best = candidate
	return true, nil
}

func sourceLines(raw []byte) []string {
	if len(raw) == 0 {
		return nil
	}
	return strings.Split(strings.TrimSuffix(string(raw), "\n"), "\n")
}

// Visit unmatched lines of a shortest insertion/deletion script. Merely
// comparing the longest line or a set of old lines would permit a new long
// line in another hunk, or a duplicate of a grandfathered one. Bound the
// quadratic part after trimming identical edges; never waive a check on size.
func lineDelta(a, b []string, removed, added func(int)) error {
	offset := 0
	for len(a) > 0 && len(b) > 0 && a[0] == b[0] {
		a, b, offset = a[1:], b[1:], offset+1
	}
	for len(a) > 0 && len(b) > 0 && a[len(a)-1] == b[len(b)-1] {
		a, b = a[:len(a)-1], b[:len(b)-1]
	}
	width := len(b) + 1
	if (len(a)+1)*width > 8<<20 {
		return fmt.Errorf("%w: oversized diff", ErrInvalid)
	}
	lcs := make([]uint16, (len(a)+1)*width)
	for i, left := range a {
		for j, right := range b {
			k := (i+1)*width + j + 1
			if left == right {
				lcs[k] = 1 + lcs[k-width-1]
			} else {
				lcs[k] = max(lcs[k-width], lcs[k-1])
			}
		}
	}
	for i, j := len(a), len(b); i > 0 || j > 0; {
		k := i*width + j
		switch {
		case i > 0 && j > 0 && a[i-1] == b[j-1]:
			i--
			j--
		case j > 0 && (i == 0 || lcs[k-1] >= lcs[k-width]):
			j--
			added(offset + j)
		default:
			i--
			removed(offset + i)
		}
	}
	return nil
}

type golfCounts struct{ combinators, semicolons, chains int }

func (g *golfCounts) code(raw []byte) []string {
	lines := strings.Split(verifier.StripLeanCommentsAndStrings(string(raw)), "\n")
	for i, line := range lines {
		g.combinators += strings.Count(line, "<;>")
		plain := strings.ReplaceAll(line, "<;>", " ")
		g.semicolons += strings.Count(plain, ";")
		// Packing more steps on one line and spreading the same number of
		// separators across more chained lines are independent regressions.
		steps := 0
		for part := range strings.SplitSeq(plain, ";") {
			if nonempty(part) {
				steps++
			}
		}
		if steps > 1 {
			g.chains++
		}
		lines[i] = strings.Join(strings.Fields(line), "")
	}
	return lines
}

func checkLineLengths(before, after []byte) error {
	lines := sourceLines(after)
	long := func(line string) bool { return utf8.RuneCountInString(strings.TrimSuffix(line, "\r")) > 120 }
	if !slices.ContainsFunc(lines, long) {
		return nil
	}
	bad := false
	err := lineDelta(sourceLines(before), lines, func(int) {}, func(i int) { bad = bad || long(lines[i]) })
	if bad {
		return fmt.Errorf("%w: added or modified line exceeds 120 characters", ErrInvalid)
	}
	return err
}

func (s *simplifier) publishGeneration() error {
	if err := s.writable(); err != nil {
		return err
	}
	if err := s.work.Verify(); err != nil {
		return err
	}
	challenge, err := s.root.ReadFile(admission.ChallengePath, 32<<20)
	if err != nil || !bytes.Equal(challenge, s.challenge) {
		return fmt.Errorf("%w: challenge changed during simplification", ErrInvalid)
	}
	var graph ProofGraph
	var meta generationMeta
	if Decode(s.baseline[graphName], &graph) != nil || novelty.Decode(s.baseline[metaName], &meta) != nil {
		return ErrInvalid
	}
	graph.GraphVersion++
	graph.CheckpointEvent = "simplify_commit"
	if s.receipt.AntiGolfPass {
		if err := s.refreshGraph(&graph); err != nil {
			return err
		}
	}
	meta.SimplifyOutcome = s.receipt.Outcome
	state := SimplifyState{SchemaVersion: SimplifyStateSchema, Attempted: true, Status: meta.SimplifyOutcome}
	g := Generation{Solution: s.best.files, AuditReceipt: s.best.audit, GuardState: s.baseline[guardName], Provenance: s.provenance}
	for dst, value := range map[*[]byte]any{&g.RunMeta: meta, &g.ProofGraph: graph, &g.SimplifyState: state, &g.SimplifyReceipt: s.receipt} {
		data, err := novelty.Canonical(value)
		if err != nil {
			return err
		}
		*dst = data
	}
	if s.tools.stop != nil {
		return s.commit(s.auth, g, s.tools.stop)
	}
	return s.CommitGeneration(s.auth, g)
}

// Preserve historical nodes and their identities, not stale locations in
// rewritten files. Removed helpers become unmaterialized superseded nodes.
func (s *simplifier) refreshGraph(graph *ProofGraph) error {
	decls, err := solutionDeclarations(s.best.files)
	if err != nil {
		return err
	}
	original := make(map[string][]byte, len(s.audit.SolutionFiles))
	for _, f := range s.audit.SolutionFiles {
		original[f.Path] = s.baseline[f.Path]
	}
	old, err := solutionDeclarations(original)
	if err != nil {
		return err
	}
	byKey := map[string]int{}
	signatures := map[string]string{}
	usedIDs := map[string]bool{}
	now := time.Now().UTC().Format(time.RFC3339Nano)
	for i := range graph.Nodes {
		n := &graph.Nodes[i]
		usedIDs[n.ID] = true
		if n.File == "" {
			continue
		}
		if oneOf(n.Status, "falsified", "pruned", "superseded") {
			n.File, n.LiveSourcePath, n.SourceSHA256, n.Start, n.End = "", "", "", 0, 0
			continue
		}
		for _, d := range old {
			if d.File == n.File && (d.Name == n.Name || d.Name == n.LeanDeclID || strings.HasSuffix(d.Name, "."+n.Name) && d.LineStart <= n.End && d.LineEnd >= n.Start) {
				key := d.SolutionKey()
				byKey[key], signatures[key] = i, d.Signature
				break
			}
		}
		n.File, n.LiveSourcePath, n.SourceSHA256, n.Start, n.End = "", "", "", 0, 0
		n.Status, n.UpdatedUTC = "superseded", now
	}
	for _, d := range decls {
		key := d.SolutionKey()
		if _, ok := byKey[key]; ok {
			continue
		}
		base := "lean:" + d.Name
		id := base
		for suffix := 2; usedIDs[id]; suffix++ {
			id = base + ":" + strconv.Itoa(suffix)
		}
		usedIDs[id] = true
		byKey[key] = len(graph.Nodes)
		graph.Nodes = append(graph.Nodes, ProofNode{LeanNode: LeanNode{ID: id}, LeanDeclID: d.Name})
	}
	for _, d := range decls {
		key := d.SolutionKey()
		n := &graph.Nodes[byKey[key]]
		n.Name, n.Kind, n.Status, n.UpdatedUTC = d.Name, d.Kind, "verified", now
		n.File, n.Start, n.End = d.File, d.LineStart, d.LineEnd
		n.LiveSourcePath, n.SourceSHA256, n.SorryCount = proofDir+"/"+d.File, digest(s.best.files[d.File]), 0
		if signatures[key] != d.Signature {
			n.NodeRevision++
			n.LeanStatementSHA256 = digest([]byte(d.Signature))
		}
		n.Deps = nil
		for _, dep := range d.Dependencies {
			index, ok := byKey[dep]
			if !ok {
				return fmt.Errorf("%w: unknown dependency %s", ErrInvalid, dep)
			}
			n.Deps = append(n.Deps, graph.Nodes[index].ID)
		}
	}
	return graph.Validate()
}

// protectedPublicDecls records every non-private declaration identity and
// its effective public interface, including transitive private data
// dependencies reachable from that interface. Simplification may fold,
// inline or factor private proof helpers, but it must not delete, rename,
// move, privatize, add or mutate a public declaration or any private data
// definition on which its interface depends.
type publicDeclRecord struct {
	Kind                     string
	Visibility               string
	InterfaceFingerprint     string
	ActiveContextFingerprint string
}

// sourceFile caches one whole-file comment-stripped view and its line
// offsets. Line numbers remain identical to the original source because
// comment bytes are replaced with spaces except for newlines.
type sourceFile struct {
	stripped   string
	lineStarts []int
}

type sourceIndex map[string]*sourceFile

func newSourceIndex(files map[string][]byte) sourceIndex {
	idx := make(sourceIndex, len(files))
	for name, raw := range files {
		stripped := stripLeanComments(string(raw))
		starts := []int{0}
		for i := 0; i < len(stripped); i++ {
			if stripped[i] == '\n' {
				starts = append(starts, i+1)
			}
		}
		idx[name] = &sourceFile{stripped: stripped, lineStarts: starts}
	}
	return idx
}

func (idx sourceIndex) file(name string) (*sourceFile, error) {
	sf := idx[name]
	if sf == nil {
		return nil, fmt.Errorf("%w: missing source file %s", ErrInvalid, name)
	}
	return sf, nil
}

func (f *sourceFile) span(start, end int) (string, error) {
	if start < 1 || end < start || start > len(f.lineStarts) || end > len(f.lineStarts) {
		return "", fmt.Errorf("%w: invalid declaration span %d..%d", ErrInvalid, start, end)
	}
	lo := f.lineStarts[start-1]
	hi := len(f.stripped)
	if end < len(f.lineStarts) {
		hi = f.lineStarts[end]
	}
	if lo < 0 || hi < lo || hi > len(f.stripped) {
		return "", fmt.Errorf("%w: invalid declaration offsets %d..%d", ErrInvalid, lo, hi)
	}
	return f.stripped[lo:hi], nil
}

// solutionDeclarations obtains declaration spans from paper.SolutionDeclarations.
// The upstream parser does not accept Lean 4 command-local include/omit
// directives, which are valid top-level context syntax consumed by this
// package's own context walker. When parsing fails, blank only such directive
// lines while preserving byte offsets and line numbers, then retry.
func solutionDeclarations(files map[string][]byte) ([]paper.LeanDecl, error) {
	decls, err := paper.SolutionDeclarations(files)
	if err == nil {
		return decls, nil
	}
	cleaned := make(map[string][]byte, len(files))
	changed := false
	for name, raw := range files {
		next, didChange, blankErr := blankCommandLocalIncludeOmit(raw)
		if blankErr != nil {
			return nil, blankErr
		}
		if didChange {
			changed = true
		}
		cleaned[name] = next
	}
	if !changed {
		return nil, err
	}
	return paper.SolutionDeclarations(cleaned)
}

var commandLocalDirectiveDeclarationKeywords = map[string]bool{
	"theorem": true, "lemma": true, "def": true, "abbrev": true,
	"opaque": true, "axiom": true, "constant": true, "example": true,
	"structure": true, "class": true, "inductive": true, "instance": true,
}

func blankCommandLocalIncludeOmit(raw []byte) ([]byte, bool, error) {
	stripped := stripLeanComments(string(raw))
	tokens := scanLeanTokens(stripped)
	out := bytes.Clone(raw)
	changed := false
	blankSpan := func(start, end int) {
		for k := start; k < end && k < len(out); k++ {
			if out[k] != '\n' {
				out[k] = ' '
			}
		}
	}
	for idx, tok := range tokens {
		if !tok.first || tok.kind != leanTokenIdent || (tok.text != "include" && tok.text != "omit") {
			continue
		}
		lineEnd := tok.end
		for lineEnd < len(stripped) && stripped[lineEnd] != '\n' {
			lineEnd++
		}
		inEnd, foundIn, declarationBeforeIn, declarationWithoutIn := -1, false, "", ""
		depth := 0
		for j := idx + 1; j < len(tokens); j++ {
			next := tokens[j]
			if next.line != tok.line {
				break
			}
			if declarationBeforeIn == "" && next.kind == leanTokenIdent && commandLocalDirectiveDeclarationKeywords[next.text] {
				declarationBeforeIn = next.text
			}
			if isTheoremHeaderOpenDelim(next.text) {
				depth++
				continue
			}
			if isTheoremHeaderCloseDelim(next.text) {
				if depth > 0 {
					depth--
				}
				continue
			}
			if depth == 0 && next.kind == leanTokenIdent && next.text == "in" {
				inEnd = next.end
				foundIn = true
				break
			}
			if declarationBeforeIn != "" {
				declarationWithoutIn = declarationBeforeIn
			}
		}
		if foundIn {
			if declarationBeforeIn != "" {
				return nil, false, fmt.Errorf("%w: command-local %s directive contains declaration %s before in", ErrInvalid, tok.text, declarationBeforeIn)
			}
			blankSpan(tok.start, inEnd)
			changed = true
			continue
		}
		if declarationWithoutIn != "" {
			return nil, false, fmt.Errorf("%w: command-local %s directive without in contains declaration %s", ErrInvalid, tok.text, declarationWithoutIn)
		}
		blankSpan(tok.start, lineEnd)
		changed = true
	}
	return out, changed, nil
}

func protectedPublicDecls(files map[string][]byte) (map[string]publicDeclRecord, error) {
	decls, err := solutionDeclarations(files)
	if err != nil {
		return nil, err
	}
	idx := newSourceIndex(files)
	activeContexts, err := declarationActiveContextSnapshots(files, decls, idx)
	if err != nil {
		return nil, err
	}
	privateDecls := make(map[string]paper.LeanDecl)
	for _, d := range decls {
		if d.Visibility == "private" {
			privateDecls[d.SolutionKey()] = d
		}
	}
	protected := make(map[string]publicDeclRecord)
	for _, d := range decls {
		if d.Visibility == "private" {
			continue
		}
		sf, err := idx.file(d.File)
		if err != nil {
			return nil, err
		}
		full, err := sf.span(d.LineStart, d.LineEnd)
		if err != nil {
			return nil, err
		}
		edge := full
		if oneOf(d.Kind, "theorem", "lemma") {
			if header, ok := theoremHeader(full); ok {
				edge = header
			}
		}
		fingerprint, err := canonicalFingerprint(edge)
		if err != nil {
			return nil, err
		}
		key := d.File + "\x00" + d.Name
		if _, duplicate := protected[key]; duplicate {
			return nil, fmt.Errorf("%w: duplicate protected declaration %s", ErrInvalid, key)
		}
		protected[key] = publicDeclRecord{Kind: d.Kind, Visibility: d.Visibility, InterfaceFingerprint: fingerprint, ActiveContextFingerprint: activeContexts[key].Fingerprint}

		tokens := identifierSet(edge)
		deps := dependencySet(d)
		seen := make(map[string]bool)
		var pending []paper.LeanDecl
		addReachable := func(tokens map[string]bool, deps map[string]bool) {
			for _, target := range privateDecls {
				sk := target.SolutionKey()
				if seen[sk] {
					continue
				}
				if tokenReferencesName(tokens, target.Name) || deps != nil && deps[sk] {
					seen[sk] = true
					pending = append(pending, target)
				}
			}
		}
		addContextReachable := func(recordKey string) {
			snapshot, ok := activeContexts[recordKey]
			if !ok || snapshot.RawText == "" {
				return
			}
			addReachable(identifierSet(snapshot.RawText), nil)
		}
		if oneOf(d.Kind, "theorem", "lemma") {
			// A proof body may freely change; only the theorem/lemma type
			// interface can create an effective public data dependency.
			addReachable(tokens, nil)
		} else {
			addReachable(tokens, deps)
		}
		addContextReachable(key)
		for len(pending) > 0 {
			target := pending[0]
			pending = pending[1:]
			tsf, err := idx.file(target.File)
			if err != nil {
				return nil, err
			}
			targetFull, err := tsf.span(target.LineStart, target.LineEnd)
			if err != nil {
				return nil, err
			}
			targetEdge := targetFull
			targetDeps := dependencySet(target)
			if oneOf(target.Kind, "theorem", "lemma") {
				// A private proof helper reached through a protected public
				// interface keeps only its type header protected; its proof
				// body stays freely foldable.
				if header, ok := theoremHeader(targetFull); ok {
					targetEdge = header
					targetDeps = nil
				}
			}
			targetFingerprint, err := canonicalFingerprint(targetEdge)
			if err != nil {
				return nil, err
			}
			targetKey := target.File + "\x00" + target.Name
			record := publicDeclRecord{Kind: target.Kind, Visibility: target.Visibility, InterfaceFingerprint: targetFingerprint, ActiveContextFingerprint: activeContexts[targetKey].Fingerprint}
			if previous, ok := protected[targetKey]; ok {
				if previous != record {
					return nil, fmt.Errorf("%w: conflicting protected declaration %s", ErrInvalid, targetKey)
				}
			} else {
				protected[targetKey] = record
			}
			addReachable(identifierSet(targetEdge), targetDeps)
			addContextReachable(targetKey)
		}
	}
	return protected, nil
}

func dependencySet(d paper.LeanDecl) map[string]bool {
	deps := make(map[string]bool, len(d.Dependencies)+len(d.RecursiveDependencies))
	for _, dep := range d.Dependencies {
		deps[dep] = true
	}
	for _, dep := range d.RecursiveDependencies {
		deps[dep] = true
	}
	return deps
}

func splitLeanName(name string) []string {
	var comps []string
	start, quoted := 0, false
	for i := 0; i < len(name); {
		r, w := utf8.DecodeRuneInString(name[i:])
		if w <= 0 {
			w = 1
		}
		switch r {
		case '«':
			quoted = true
		case '»':
			quoted = false
		case '.':
			if !quoted {
				comps = append(comps, name[start:i])
				start = i + w
			}
		}
		i += w
	}
	return append(comps, name[start:])
}

func canonicalIdentComponents(ident string) []string {
	parts := splitLeanName(ident)
	components := make([]string, 0, len(parts))
	for _, part := range parts {
		if strings.HasPrefix(part, "«") && strings.HasSuffix(part, "»") && len(part) >= len("«»") {
			part = part[len("«") : len(part)-len("»")]
		}
		components = append(components, part)
	}
	for len(components) > 0 && components[0] == "_root_" {
		components = components[1:]
	}
	return components
}

func qualNameSuffixes(name string) []string {
	comps := splitLeanName(name)
	suffixes := make([]string, 0, len(comps))
	for i := range comps {
		suffixes = append(suffixes, strings.Join(comps[i:], "."))
	}
	return suffixes
}

func tokenReferencesName(tokens map[string]bool, name string) bool {
	declComps := canonicalIdentComponents(name)
	if len(declComps) == 0 {
		return false
	}
	for token := range tokens {
		tokComps := canonicalIdentComponents(token)
		if len(tokComps) == 0 {
			continue
		}
		for k := 1; k <= len(tokComps); k++ {
			prefix := tokComps[:k]
			for j := 0; j < len(declComps); j++ {
				if slices.Equal(prefix, declComps[j:]) {
					return true
				}
			}
		}
	}
	return false
}

func identifierSet(text string) map[string]bool {
	set := make(map[string]bool)
	skipUntil := 0
	for _, token := range scanLeanTokens(text) {
		if token.start < skipUntil {
			continue
		}
		if token.kind == leanTokenIdent {
			set[token.text] = true
		}
		if token.kind == leanTokenLiteral && token.start > 0 && text[token.start-1] == '!' && token.start < len(text) && text[token.start] == '"' {
			skipUntil = collectInterpolatedIdentifiers(text, token.start, set)
		}
	}
	return set
}

// collectInterpolatedIdentifiers scans a Lean interpolated string starting at
// its opening quote and unions identifiers from every { ... } expression.
// Ordinary string literals are never treated as code.
func collectInterpolatedIdentifiers(src string, quote int, set map[string]bool) int {
	for i := quote + 1; i < len(src); {
		switch src[i] {
		case '\\':
			i = skipLeanEscape(src, i)
		case '"':
			return i + 1
		case '{':
			expr, next, ok := scanLeanInterpolationExpr(src, i+1)
			if !ok {
				i++
				continue
			}
			for id := range identifierSet(expr) {
				set[id] = true
			}
			i = next
		default:
			_, w := utf8.DecodeRuneInString(src[i:])
			if w <= 0 {
				w = 1
			}
			i += w
		}
	}
	return len(src)
}

func skipLeanEscape(src string, i int) int {
	if i+1 >= len(src) {
		return len(src)
	}
	_, w := utf8.DecodeRuneInString(src[i+1:])
	if w <= 0 {
		w = 1
	}
	return i + 1 + w
}

func skipNestedInterpolatedString(src string, quote int) int {
	for i := quote + 1; i < len(src); {
		switch src[i] {
		case '\\':
			i = skipLeanEscape(src, i)
		case '"':
			return i + 1
		case '{':
			_, next, ok := scanLeanInterpolationExpr(src, i+1)
			if !ok {
				i++
				continue
			}
			i = next
		default:
			_, w := utf8.DecodeRuneInString(src[i:])
			if w <= 0 {
				w = 1
			}
			i += w
		}
	}
	return len(src)
}

func skipLeanStringLiteral(src string, i int) int {
	if i > 0 && src[i-1] == '!' {
		return skipNestedInterpolatedString(src, i)
	}
	return leanQuotedEnd(src, i, '"')
}

func scanLeanInterpolationExpr(src string, start int) (string, int, bool) {
	depth := 1
	for i := start; i < len(src); {
		if i+1 < len(src) && src[i] == '-' && src[i+1] == '-' {
			i += 2
			for i < len(src) && src[i] != '\n' {
				i++
			}
			continue
		}
		if i+1 < len(src) && src[i] == '/' && src[i+1] == '-' {
			i += 2
			for d := 1; i < len(src) && d > 0; {
				if i+1 < len(src) && src[i] == '/' && src[i+1] == '-' {
					i += 2
					d++
				} else if i+1 < len(src) && src[i] == '-' && src[i+1] == '/' {
					i += 2
					d--
				} else {
					_, w := utf8.DecodeRuneInString(src[i:])
					if w <= 0 {
						w = 1
					}
					i += w
				}
			}
			continue
		}
		if src[i] == 'r' && (i == 0 || !leanIdentRuneBefore(src, i)) {
			if end := leanRawStringEnd(src, i); end > i {
				i = end
				continue
			}
		}
		if src[i] == '"' {
			i = skipLeanStringLiteral(src, i)
			continue
		}
		if src[i] == '\'' {
			if end := leanCharEnd(src, i); end > i {
				i = end
				continue
			}
		}
		r, w := utf8.DecodeRuneInString(src[i:])
		if w <= 0 {
			w = 1
		}
		if r == '«' {
			i += w
			for i < len(src) {
				if src[i] == '\n' {
					break
				}
				rr, ww := utf8.DecodeRuneInString(src[i:])
				if ww <= 0 {
					ww = 1
				}
				i += ww
				if rr == '»' {
					break
				}
			}
			continue
		}
		switch r {
		case '{':
			depth++
			i += w
		case '}':
			depth--
			if depth == 0 {
				return src[start:i], i + w, true
			}
			i += w
		default:
			i += w
		}
	}
	return "", len(src), false
}

// canonicalFingerprint rejects an unexpectedly empty normalized declaration
// so every protection check fails closed.
func canonicalFingerprint(text string) (string, error) {
	normalized := normalizeStrippedSource(text)
	if normalized == "" {
		return "", fmt.Errorf("%w: empty normalized declaration fingerprint", ErrInvalid)
	}
	return normalized, nil
}

// stripLeanComments removes Lean line and nested block comments across the
// whole file, replacing every comment byte except '\n' with a space. The
// result has the original byte length and exact line positions.
func stripLeanComments(src string) string {
	var out strings.Builder
	out.Grow(len(src))
	writeSpaces := func(width int) {
		for k := 0; k < width; k++ {
			out.WriteByte(' ')
		}
	}
	for i := 0; i < len(src); {
		if i+1 < len(src) && src[i] == '-' && src[i+1] == '-' {
			out.WriteString("  ")
			i += 2
			for i < len(src) && src[i] != '\n' {
				_, w := utf8.DecodeRuneInString(src[i:])
				if w <= 0 {
					w = 1
				}
				writeSpaces(w)
				i += w
			}
			continue
		}
		if i+1 < len(src) && src[i] == '/' && src[i+1] == '-' {
			out.WriteString("  ")
			i += 2
			for depth := 1; i < len(src) && depth > 0; {
				if i+1 < len(src) && src[i] == '/' && src[i+1] == '-' {
					out.WriteString("  ")
					i += 2
					depth++
					continue
				}
				if i+1 < len(src) && src[i] == '-' && src[i+1] == '/' {
					out.WriteString("  ")
					i += 2
					depth--
					continue
				}
				if src[i] == '\n' {
					out.WriteByte('\n')
					i++
					continue
				}
				_, w := utf8.DecodeRuneInString(src[i:])
				if w <= 0 {
					w = 1
				}
				writeSpaces(w)
				i += w
			}
			continue
		}
		if src[i] == 'r' && (i == 0 || !leanIdentRuneBefore(src, i)) {
			if end := leanRawStringEnd(src, i); end > i {
				out.WriteString(src[i:end])
				i = end
				continue
			}
		}
		if src[i] == '"' {
			end := leanQuotedEnd(src, i, '"')
			out.WriteString(src[i:end])
			i = end
			continue
		}
		if src[i] == '\'' {
			if end := leanCharEnd(src, i); end > i {
				out.WriteString(src[i:end])
				i = end
				continue
			}
		}
		r, w := utf8.DecodeRuneInString(src[i:])
		if w <= 0 {
			w = 1
		}
		if r == '«' {
			j := i + w
			for j < len(src) {
				if src[j] == '\n' {
					break
				}
				rr, ww := utf8.DecodeRuneInString(src[j:])
				if ww <= 0 {
					ww = 1
				}
				j += ww
				if rr == '»' {
					break
				}
			}
			out.WriteString(src[i:j])
			i = j
			continue
		}
		out.WriteString(src[i : i+w])
		i += w
	}
	return out.String()
}

// normalizeLeanSource drops comments while preserving literal contents and
// collapses runs of whitespace outside literals. It is used only to compare
// declaration identity across a simplification pass.
func normalizeLeanSource(src string) string {
	return normalizeStrippedSource(stripLeanComments(src))
}

func normalizeStrippedSource(src string) string {
	var out strings.Builder
	out.Grow(len(src))
	pending := false
	emit := func(part string) {
		if part == "" {
			return
		}
		if pending && out.Len() > 0 {
			out.WriteByte(' ')
		}
		pending = false
		out.WriteString(part)
	}
	for i := 0; i < len(src); {
		if src[i] == 'r' && (i == 0 || !leanIdentRuneBefore(src, i)) {
			if end := leanRawStringEnd(src, i); end > i {
				emit(src[i:end])
				i = end
				continue
			}
		}
		if src[i] == '"' {
			end := leanQuotedEnd(src, i, '"')
			emit(src[i:end])
			i = end
			continue
		}
		if src[i] == '\'' {
			if end := leanCharEnd(src, i); end > i {
				emit(src[i:end])
				i = end
				continue
			}
		}
		r, size := utf8.DecodeRuneInString(src[i:])
		if size <= 0 {
			size = 1
		}
		if r == '«' {
			j := i + size
			for j < len(src) {
				if src[j] == '\n' {
					break
				}
				rr, ww := utf8.DecodeRuneInString(src[j:])
				if ww <= 0 {
					ww = 1
				}
				j += ww
				if rr == '»' {
					break
				}
			}
			emit(src[i:j])
			i = j
			continue
		}
		if unicode.IsSpace(r) {
			pending = true
			i += size
			continue
		}
		emit(src[i : i+size])
		i += size
	}
	return out.String()
}

func leanIdentRuneBefore(src string, i int) bool {
	if i <= 0 {
		return false
	}
	r, _ := utf8.DecodeLastRuneInString(src[:i])
	return unicode.IsLetter(r) || unicode.IsDigit(r) || r == '_' || r == '\'' || r == '!' || r == '?' || r == '»'
}

func leanRawStringEnd(src string, i int) int {
	j := i + 1
	hashes := 0
	for j < len(src) && src[j] == '#' {
		hashes++
		j++
	}
	if j >= len(src) || src[j] != '"' {
		return 0
	}
	j++
	for j < len(src) {
		if src[j] == '"' {
			k, matched := j+1, 0
			for k < len(src) && src[k] == '#' && matched < hashes {
				k++
				matched++
			}
			if matched == hashes {
				return k
			}
		}
		j++
	}
	return len(src)
}

func leanCharEnd(src string, i int) int {
	if i >= len(src) || src[i] != '\'' || leanIdentRuneBefore(src, i) || i+1 >= len(src) {
		return 0
	}
	j := i + 1
	if src[j] == '\n' || src[j] == '\'' {
		return 0
	}
	if src[j] == '\\' {
		j++
		if j >= len(src) || src[j] == '\n' {
			return 0
		}
		r, w := utf8.DecodeRuneInString(src[j:])
		if w <= 0 {
			w = 1
		}
		j += w
		switch r {
		case 'x':
			for k := 0; k < 2 && j < len(src) && isLeanHex(src[j]); k++ {
				j++
			}
		case 'u':
			if j < len(src) && src[j] == '{' {
				j++
				for j < len(src) && src[j] != '}' && src[j] != '\n' {
					j++
				}
				if j >= len(src) || src[j] != '}' {
					return 0
				}
				j++
			} else {
				for k := 0; k < 4 && j < len(src) && isLeanHex(src[j]); k++ {
					j++
				}
			}
		}
	} else {
		r, w := utf8.DecodeRuneInString(src[j:])
		if w <= 0 {
			w = 1
		}
		if r == '\n' {
			return 0
		}
		j += w
	}
	if j < len(src) && src[j] == '\'' {
		return j + 1
	}
	return 0
}

func isLeanHex(b byte) bool {
	return b >= '0' && b <= '9' || b >= 'a' && b <= 'f' || b >= 'A' && b <= 'F'
}

func leanQuotedEnd(src string, i int, quote byte) int {
	for j := i + 1; j < len(src); j++ {
		if src[j] == '\\' {
			j++
			continue
		}
		if src[j] == quote {
			return j + 1
		}
	}
	return len(src)
}

type leanTokenKind byte

const (
	leanTokenIdent leanTokenKind = iota
	leanTokenLiteral
	leanTokenSymbol
)

type leanScanToken struct {
	text  string
	start int
	end   int
	line  int
	first bool
	kind  leanTokenKind
}

func advancePos(src string, line, col int) (int, int) {
	for _, r := range src {
		if r == '\n' {
			line++
			col = 1
		} else {
			col++
		}
	}
	return line, col
}

func scanLeanIdentEnd(src string, i int) int {
	j := i
	if j < len(src) {
		r, w := utf8.DecodeRuneInString(src[j:])
		if w <= 0 {
			w = 1
		}
		if r == '«' {
			j += w
			for j < len(src) {
				rr, ww := utf8.DecodeRuneInString(src[j:])
				if ww <= 0 {
					ww = 1
				}
				j += ww
				if rr == '»' || rr == '\n' {
					break
				}
			}
		} else {
			j += w
		}
	}
	for {
		for j < len(src) {
			r, w := utf8.DecodeRuneInString(src[j:])
			if w <= 0 {
				w = 1
			}
			if !(unicode.IsLetter(r) || unicode.IsNumber(r) || unicode.IsMark(r) || strings.ContainsRune("_'!?′", r)) {
				break
			}
			j += w
		}
		if j < len(src) && src[j] == '.' {
			next, w := utf8.DecodeRuneInString(src[j+1:])
			if w > 0 && (next == '_' || next == '«' || unicode.IsLetter(next)) {
				j++
				continue
			}
		}
		return j
	}
}

func scanLeanTokens(src string) []leanScanToken {
	var tokens []leanScanToken
	line, col := 1, 1
	prevEndLine := 0
	for i := 0; i < len(src); {
		r, w := utf8.DecodeRuneInString(src[i:])
		if w <= 0 {
			w = 1
		}
		if unicode.IsSpace(r) {
			if r == '\n' {
				line++
				col = 1
			} else {
				col++
			}
			i += w
			continue
		}
		if i+1 < len(src) && src[i] == '-' && src[i+1] == '-' {
			start := i
			for i < len(src) && src[i] != '\n' {
				_, ww := utf8.DecodeRuneInString(src[i:])
				if ww <= 0 {
					ww = 1
				}
				i += ww
			}
			col += i - start
			continue
		}
		if i+1 < len(src) && src[i] == '/' && src[i+1] == '-' {
			start := i
			i += 2
			for depth := 1; i < len(src) && depth > 0; {
				if i+1 < len(src) && src[i] == '/' && src[i+1] == '-' {
					i += 2
					depth++
				} else if i+1 < len(src) && src[i] == '-' && src[i+1] == '/' {
					i += 2
					depth--
				} else {
					_, ww := utf8.DecodeRuneInString(src[i:])
					if ww <= 0 {
						ww = 1
					}
					i += ww
				}
			}
			line, col = advancePos(src[start:i], line, col)
			continue
		}
		start, startLine, startCol := i, line, col
		kind := leanTokenSymbol
		switch {
		case src[i] == 'r' && (i == 0 || !leanIdentRuneBefore(src, i)):
			if end := leanRawStringEnd(src, i); end > i {
				i = end
				kind = leanTokenLiteral
			}
		case src[i] == '"':
			i = leanQuotedEnd(src, i, '"')
			kind = leanTokenLiteral
		case src[i] == '\'':
			if end := leanCharEnd(src, i); end > i {
				i = end
				kind = leanTokenLiteral
			}
		}
		if i == start {
			if r == '_' || r == '«' || unicode.IsLetter(r) {
				i = scanLeanIdentEnd(src, i)
				kind = leanTokenIdent
			} else if i+1 < len(src) && (src[i:i+2] == ":=" || src[i:i+2] == "=>" || src[i:i+2] == "||" || src[i:i+2] == "::" || src[i:i+2] == "->" || src[i:i+2] == "<-") {
				i += 2
			} else {
				i += w
			}
		}
		if i <= start {
			i = start + 1
		}
		tokens = append(tokens, leanScanToken{text: src[start:i], start: start, end: i, line: startLine, first: len(tokens) == 0 || startLine != prevEndLine, kind: kind})
		line, col = advancePos(src[start:i], line, col)
		prevEndLine = line
		_ = startCol
	}
	return tokens
}

func isOpenDelim(s string) bool {
	switch s {
	case "(", "[", "{", "⦃", "⟨":
		return true
	}
	return false
}

func isCloseDelim(s string) bool {
	switch s {
	case ")", "]", "}", "⦄", "⟩":
		return true
	}
	return false
}

func isTheoremHeaderOpenDelim(s string) bool {
	return s == "(" || s == "[" || s == "{"
}

func isTheoremHeaderCloseDelim(s string) bool {
	return s == ")" || s == "]" || s == "}"
}

// theoremHeader returns the public type interface of a theorem/lemma only when
// the declaration has a top-level ':=' delimiter and no top-level binding,
// branch, lambda or tactic introducer before it. Parenthesized type syntax is
// safe because delimiters are tracked; anything ambiguous fails closed so the
// full normalized declaration span is fingerprinted.
func theoremHeader(text string) (string, bool) {
	tokens := scanLeanTokens(text)
	if len(tokens) == 0 {
		return "", false
	}
	kindIdx := -1
	for i, token := range tokens {
		if token.kind == leanTokenIdent && (token.text == "theorem" || token.text == "lemma") {
			kindIdx = i
			break
		}
	}
	if kindIdx < 0 {
		return "", false
	}
	depth, assignIdx := 0, -1
	for i := kindIdx + 1; i < len(tokens); i++ {
		token := tokens[i]
		if isTheoremHeaderOpenDelim(token.text) {
			depth++
			continue
		}
		if isTheoremHeaderCloseDelim(token.text) {
			if depth > 0 {
				depth--
			}
			continue
		}
		if depth == 0 && token.kind == leanTokenSymbol && token.text == ":=" {
			assignIdx = i
			break
		}
	}
	if assignIdx < 0 {
		return "", false
	}
	depth, colonIdx := 0, -1
	for i := kindIdx + 1; i < assignIdx; i++ {
		token := tokens[i]
		if isTheoremHeaderOpenDelim(token.text) {
			depth++
			continue
		}
		if isTheoremHeaderCloseDelim(token.text) {
			if depth > 0 {
				depth--
			}
			continue
		}
		if depth == 0 && token.kind == leanTokenSymbol && token.text == ":" {
			colonIdx = i
			break
		}
	}
	if colonIdx < 0 {
		return "", false
	}
	forbidden := map[string]bool{
		"let": true, "letI": true, "let_fun": true, "let_value": true, "letRec": true,
		"have": true, "haveI": true, "suffices": true, "match": true, "fun": true,
		"λ": true, "do": true, "by": true, "where": true,
	}
	depth = 0
	for i := colonIdx + 1; i < assignIdx; i++ {
		token := tokens[i]
		if isTheoremHeaderOpenDelim(token.text) {
			depth++
			continue
		}
		if isTheoremHeaderCloseDelim(token.text) {
			if depth > 0 {
				depth--
			}
			continue
		}
		if depth > 0 {
			continue
		}
		if token.kind == leanTokenIdent {
			if forbidden[token.text] || strings.HasPrefix(token.text, "let") || strings.HasPrefix(token.text, "have") {
				return "", false
			}
			continue
		}
		if token.kind == leanTokenSymbol && token.text == "|" {
			return "", false
		}
	}
	return text[:tokens[assignIdx].start], true
}

var contextDirectiveStarts = map[string]bool{
	"variable": true, "variables": true, "universe": true, "universes": true,
	"open": true, "namespace": true, "end": true, "section": true,
	"attribute": true, "local": true, "scoped": true, "notation": true,
	"macro": true, "syntax": true, "infix": true, "infixl": true,
	"infixr": true, "prefix": true, "postfix": true, "include": true,
	"omit": true, "set_option": true,
}

var localInDirectiveStarts = map[string]bool{
	"include": true, "omit": true, "open": true, "variable": true,
	"variables": true, "universe": true, "universes": true,
	"attribute": true, "local": true, "scoped": true, "set_option": true,
	"notation": true, "macro": true, "syntax": true, "infix": true,
	"infixl": true, "infixr": true, "prefix": true, "postfix": true,
}

var scopePushCommands = map[string]bool{"section": true, "namespace": true}

func scopePopCommand(keyword string) bool { return keyword == "end" }

type contextCommand struct {
	line      int
	keyword   string
	text      string
	isContext bool
	localIn   bool
}

type activeContextSnapshot struct {
	Fingerprint string
	RawText     string
}

type activeContextScope struct {
	label string
	seq   []string
	opens map[string]bool
}

var topLevelCommandStarts = map[string]bool{
	"import": true, "prelude": true, "module": true, "namespace": true,
	"section": true, "end": true, "mutual": true, "open": true, "universe": true,
	"universes": true, "variable": true, "variables": true, "set_option": true,
	"attribute": true, "include": true, "omit": true, "example": true,
	"axiom": true, "constant": true, "syntax": true, "macro": true,
	"notation": true, "elab": true, "export": true, "def": true, "abbrev": true,
	"opaque": true, "theorem": true, "lemma": true, "structure": true,
	"class": true, "inductive": true, "instance": true, "local": true,
	"scoped": true, "private": true, "public": true, "protected": true,
	"noncomputable": true, "unsafe": true, "partial": true, "nonrec": true,
	"infix": true, "infixl": true, "infixr": true, "prefix": true, "postfix": true,
}

// scanTopLevelCommands groups top-level commands and context directives outside
// declaration spans, in source order.
func scanTopLevelCommands(sf *sourceFile, decls []paper.LeanDecl) ([]contextCommand, error) {
	excluded := make(map[int]bool)
	for _, d := range decls {
		for line := d.LineStart; line <= d.LineEnd; line++ {
			excluded[line] = true
		}
	}
	var rest []leanScanToken
	for _, token := range scanLeanTokens(sf.stripped) {
		if !excluded[token.line] {
			rest = append(rest, token)
		}
	}
	var groups [][]leanScanToken
	var current []leanScanToken
	for _, token := range rest {
		commandStart := token.first && (topLevelCommandStarts[token.text] || token.text == "@" || token.text == "#")
		if commandStart && len(current) > 0 {
			groups = append(groups, current)
			current = nil
		}
		current = append(current, token)
	}
	if len(current) > 0 {
		groups = append(groups, current)
	}
	var commands []contextCommand
	for _, group := range groups {
		keyword := group[0].text
		isContext := contextDirectiveStarts[keyword]
		localIn := isContext && localInDirectiveStarts[keyword] && groupEndsWithTopLevelIn(group)
		normalized, err := canonicalFingerprint(sf.stripped[group[0].start:group[len(group)-1].end])
		if err != nil {
			return nil, err
		}
		commands = append(commands, contextCommand{line: group[0].line, keyword: keyword, text: normalized, isContext: isContext, localIn: localIn})
	}
	return commands, nil
}

func groupEndsWithTopLevelIn(group []leanScanToken) bool {
	if len(group) == 0 {
		return false
	}
	last := group[len(group)-1]
	if last.kind != leanTokenIdent || last.text != "in" {
		return false
	}
	depth := 0
	for _, token := range group[:len(group)-1] {
		if isTheoremHeaderOpenDelim(token.text) {
			depth++
		} else if isTheoremHeaderCloseDelim(token.text) && depth > 0 {
			depth--
		}
	}
	return depth == 0
}

// scanContextCommands filters top-level commands to context directives.
func scanContextCommands(sf *sourceFile, decls []paper.LeanDecl) ([]contextCommand, error) {
	all, err := scanTopLevelCommands(sf, decls)
	if err != nil {
		return nil, err
	}
	var commands []contextCommand
	for _, cmd := range all {
		if cmd.isContext {
			commands = append(commands, cmd)
		}
	}
	return commands, nil
}

func applyContextCommand(stack []activeContextScope, cmd contextCommand, governed bool) []activeContextScope {
	if cmd.localIn {
		return stack
	}
	switch {
	case scopePushCommands[cmd.keyword]:
		return append(stack, activeContextScope{label: cmd.text})
	case scopePopCommand(cmd.keyword):
		if len(stack) > 1 {
			return stack[:len(stack)-1]
		}
		return stack
	case cmd.keyword == "open":
		cur := &stack[len(stack)-1]
		if cur.opens == nil {
			cur.opens = make(map[string]bool)
		}
		if !governed && cur.opens[cmd.text] {
			return stack
		}
		cur.opens[cmd.text] = true
		cur.seq = append(cur.seq, cmd.text)
		return stack
	default:
		cur := &stack[len(stack)-1]
		cur.seq = append(cur.seq, cmd.text)
		return stack
	}
}

func encodeActiveContext(stack []activeContextScope) string {
	var b strings.Builder
	for i, frame := range stack {
		if i > 0 {
			b.WriteByte(';')
		}
		b.WriteString(strconv.Quote(frame.label))
		b.WriteByte('{')
		for j, item := range frame.seq {
			if j > 0 {
				b.WriteByte(',')
			}
			b.WriteString(strconv.Quote(item))
		}
		b.WriteByte('}')
	}
	return b.String()
}

func renderActiveContext(stack []activeContextScope, pendingLocalIn []string) activeContextSnapshot {
	var rawParts []string
	for _, frame := range stack {
		if frame.label != "" {
			rawParts = append(rawParts, frame.label)
		}
		rawParts = append(rawParts, frame.seq...)
	}
	rawParts = append(rawParts, pendingLocalIn...)
	fingerprint := encodeActiveContext(stack)
	if len(pendingLocalIn) > 0 {
		var b strings.Builder
		b.WriteString(fingerprint)
		b.WriteString(";in[")
		for i, item := range pendingLocalIn {
			if i > 0 {
				b.WriteByte(',')
			}
			b.WriteString(strconv.Quote(item))
		}
		b.WriteByte(']')
		fingerprint = b.String()
	}
	return activeContextSnapshot{Fingerprint: fingerprint, RawText: strings.Join(rawParts, "\n")}
}

// declarationActiveContextSnapshots snapshots the effective persistent plus
// command-local context at each declaration start, including private ones.
func declarationActiveContextSnapshots(files map[string][]byte, decls []paper.LeanDecl, idx sourceIndex) (map[string]activeContextSnapshot, error) {
	byFile := make(map[string][]paper.LeanDecl)
	for _, d := range decls {
		byFile[d.File] = append(byFile[d.File], d)
	}
	out := make(map[string]activeContextSnapshot, len(decls))
	for _, name := range slices.Sorted(maps.Keys(files)) {
		fileDecls := byFile[name]
		if len(fileDecls) == 0 {
			continue
		}
		sf, err := idx.file(name)
		if err != nil {
			return nil, err
		}
		commands, err := scanTopLevelCommands(sf, fileDecls)
		if err != nil {
			return nil, err
		}
		sorted := slices.Clone(fileDecls)
		slices.SortFunc(sorted, func(a, b paper.LeanDecl) int {
			switch {
			case a.LineStart < b.LineStart:
				return -1
			case a.LineStart > b.LineStart:
				return 1
			case a.LineEnd < b.LineEnd:
				return -1
			case a.LineEnd > b.LineEnd:
				return 1
			}
			return 0
		})
		stack := []activeContextScope{{}}
		var pendingLocalIn []string
		nextCommand := 0
		for _, d := range sorted {
			for nextCommand < len(commands) && commands[nextCommand].line < d.LineStart {
				cmd := commands[nextCommand]
				switch {
				case cmd.localIn:
					pendingLocalIn = append(pendingLocalIn, cmd.text)
				case cmd.isContext:
					governed := len(pendingLocalIn) > 0
					stack = applyContextCommand(stack, cmd, governed)
					if governed {
						pendingLocalIn = nil
					}
				default:
					pendingLocalIn = nil
				}
				nextCommand++
			}
			key := d.File + "\x00" + d.Name
			if _, duplicate := out[key]; duplicate {
				return nil, fmt.Errorf("%w: duplicate declaration %s", ErrInvalid, key)
			}
			out[key] = renderActiveContext(stack, pendingLocalIn)
			pendingLocalIn = nil
		}
	}
	return out, nil
}

// declarationActiveContexts snapshots the active scoped context fingerprint at
// each declaration's LineStart.
func declarationActiveContexts(files map[string][]byte, decls []paper.LeanDecl, idx sourceIndex) (map[string]string, error) {
	snapshots, err := declarationActiveContextSnapshots(files, decls, idx)
	if err != nil {
		return nil, err
	}
	out := make(map[string]string, len(snapshots))
	for key, snapshot := range snapshots {
		out[key] = snapshot.Fingerprint
	}
	return out, nil
}

// contextDirectives extracts the ordered normalized sequence of top-level
// context-affecting directives outside declaration bodies for each file that
// declares at least one non-private declaration. Genuinely free-standing
// repeated open directives in the same active scope collapse to their first
// occurrence; an open governed by a preceding command-local ... in directive
// is never deduplicated and the directive is consumed by that command.
func contextDirectives(files map[string][]byte) (map[string][]string, error) {
	decls, err := solutionDeclarations(files)
	if err != nil {
		return nil, err
	}
	idx := newSourceIndex(files)
	byFile := make(map[string][]paper.LeanDecl)
	hasPublic := make(map[string]bool)
	for _, d := range decls {
		byFile[d.File] = append(byFile[d.File], d)
		if d.Visibility != "private" {
			hasPublic[d.File] = true
		}
	}
	out := make(map[string][]string)
	for name := range files {
		if !hasPublic[name] {
			continue
		}
		sf, err := idx.file(name)
		if err != nil {
			return nil, err
		}
		commands, err := scanTopLevelCommands(sf, byFile[name])
		if err != nil {
			return nil, err
		}
		fileDecls := slices.Clone(byFile[name])
		slices.SortFunc(fileDecls, func(a, b paper.LeanDecl) int {
			switch {
			case a.LineStart < b.LineStart:
				return -1
			case a.LineStart > b.LineStart:
				return 1
			}
			return 0
		})
		stack := []activeContextScope{{}}
		var sequence, pendingLocalIn []string
		declIndex := 0
		for _, cmd := range commands {
			for declIndex < len(fileDecls) && fileDecls[declIndex].LineStart < cmd.line {
				pendingLocalIn = nil
				declIndex++
			}
			if !cmd.isContext {
				pendingLocalIn = nil
				continue
			}
			if cmd.localIn {
				sequence = append(sequence, cmd.text)
				pendingLocalIn = append(pendingLocalIn, cmd.text)
				continue
			}
			governed := len(pendingLocalIn) > 0
			pendingLocalIn = nil
			if cmd.keyword == "open" {
				cur := &stack[len(stack)-1]
				if cur.opens == nil {
					cur.opens = make(map[string]bool)
				}
				if !governed && cur.opens[cmd.text] {
					continue
				}
				cur.opens[cmd.text] = true
				sequence = append(sequence, cmd.text)
				continue
			}
			stack = applyContextCommand(stack, cmd, governed)
			sequence = append(sequence, cmd.text)
		}
		if len(sequence) > 0 {
			out[name] = sequence
		}
	}
	return out, nil
}

// Public declarations must remain reachable, not just survive as unused
// declarations beside an inlined target. Follow private bridges as well.
func publicSurface(files map[string][]byte, target string) (map[string]string, error) {
	decls, err := solutionDeclarations(files)
	if err != nil {
		return nil, err
	}
	index := make(map[string]paper.LeanDecl, len(decls))
	for _, d := range decls {
		index[d.SolutionKey()] = d
	}
	public := map[string]string{}
	visited := map[string]bool{}
	pending := []string{target}
	for len(pending) > 0 {
		name := pending[0]
		pending = pending[1:]
		if visited[name] {
			continue
		}
		visited[name] = true
		d := index[name]
		if d.Visibility != "private" && oneOf(d.Kind, "theorem", "lemma") {
			public[name] = d.Visibility
		}
		pending = append(pending, d.Dependencies...)
		pending = append(pending, d.RecursiveDependencies...)
	}
	if public[target] == "" {
		return nil, fmt.Errorf("%w: unresolved public target", ErrInvalid)
	}
	return public, nil
}

func antiGolf(before, after map[string][]byte, target string, ids []string, findings map[string]SimplifyFinding) error {
	if len(ids) == 0 || !unique(ids) {
		return fmt.Errorf("%w: no unique applied findings", ErrInvalid)
	}
	var old, next golfCounts
	changed := map[string]map[int]bool{}
	for name := range mergedPaths(before, after) {
		if err := checkLineLengths(before[name], after[name]); err != nil {
			return err
		}
		a, b := old.code(before[name]), next.code(after[name])
		if strings.Join(a, "") == strings.Join(b, "") {
			continue
		}
		touched := map[int]bool{}
		if err := lineDelta(a, b, func(i int) {
			if a[i] != "" {
				touched[i+1] = true
			}
		}, func(int) {}); err != nil {
			return err
		}
		changed[name] = touched
	}
	if len(changed) == 0 || next.combinators > old.combinators || next.semicolons > old.semicolons || next.chains > old.chains {
		return fmt.Errorf("%w: cosmetic diff or increased tactic chains", ErrInvalid)
	}
	if findings != nil {
		for _, id := range ids {
			f, ok := findings[id]
			if !ok || !touchesFinding(changed[f.File], f) {
				return fmt.Errorf("%w: finding not applied at its source", ErrInvalid)
			}
		}
	}
	required, err := publicSurface(before, target)
	if err != nil {
		return err
	}
	kept, err := publicSurface(after, target)
	if err != nil {
		return err
	}
	for name, visibility := range required {
		if kept[name] != visibility {
			return fmt.Errorf("%w: missing or inlined public reference %s", ErrInvalid, name)
		}
	}
	beforeProtected, err := protectedPublicDecls(before)
	if err != nil {
		return err
	}
	afterProtected, err := protectedPublicDecls(after)
	if err != nil {
		return err
	}
	if !maps.Equal(beforeProtected, afterProtected) {
		return fmt.Errorf("%w: non-private declaration drift", ErrInvalid)
	}
	beforeContext, err := contextDirectives(before)
	if err != nil {
		return err
	}
	afterContext, err := contextDirectives(after)
	if err != nil {
		return err
	}
	if !maps.EqualFunc(beforeContext, afterContext, slices.Equal) {
		return fmt.Errorf("%w: file context directive drift", ErrInvalid)
	}
	return nil
}

func touchesFinding(changed map[int]bool, f SimplifyFinding) bool {
	for line := range changed {
		if line >= f.Start && line <= f.End {
			return true
		}
	}
	return false
}

func mergedPaths(before, after map[string][]byte) map[string][]byte {
	names := maps.Clone(before)
	maps.Copy(names, after)
	return names
}

// Run Python offline under the same batch lease as its serial bwrap Lean
// trials. The only writable host mount contains unaudited stage snapshots.
func runCompressor(ctx context.Context, s *simplifier) ([]string, error) {
	repo, err := tracks.FindRepoRoot(s.options.RepoRoot)
	if err != nil {
		return nil, err
	}
	lean, err := verifier.FindLeanRoot(s.options.LeanRoot)
	if err != nil {
		return nil, err
	}
	if err := s.stageCompressor(repo, lean); err != nil {
		return nil, err
	}
	tc, err := s.work.ReadFile("code/verification/lean/lean-toolchain", 256)
	if err != nil {
		return nil, err
	}
	toolchain := strings.NewReplacer("/", "--", ":", "---").Replace(strings.TrimSpace(string(tc)))
	elan := os.Getenv("ELAN_HOME")
	if elan == "" {
		home, err := os.UserHomeDir()
		if err != nil {
			return nil, err
		}
		elan = filepath.Join(home, ".elan")
	}
	args := []string{"--unshare-net", "--unshare-pid", "--die-with-parent", "--new-session", "--tmpfs", "/",
		"--ro-bind", "/usr", "/usr", "--symlink", "usr/bin", "/bin", "--ro-bind", "/lib", "/lib", "--ro-bind-try", "/lib64", "/lib64",
		"--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--clearenv", "--setenv", "PATH", "/usr/bin:/bin",
		"--setenv", "HOME", "/tmp", "--setenv", "ELAN_HOME", "/elan", "--setenv", "LANG", "C.UTF-8"}
	var descriptors []*os.File
	var pins []*PinnedDir
	for _, mount := range []struct {
		src, dst string
		runtime  bool
	}{
		{"code", "/code", false}, {"input", "/input", false}, {"snapshots", "/snapshots", false},
		{filepath.Join(lean, ".lake"), "/code/verification/lean/.lake", true},
		{filepath.Join(elan, "toolchains", toolchain), "/elan/toolchains/" + toolchain, true},
	} {
		var pin *PinnedDir
		if mount.runtime {
			pin, err = PinRuntimeRoot(mount.src, mount.src)
		} else {
			pin, err = s.work.subdir(mount.src, true)
		}
		if err != nil {
			return nil, err
		}
		defer pin.Close()
		fd, err := pin.BindFile()
		if err != nil {
			return nil, err
		}
		defer fd.Close()
		bind := "--ro-bind"
		if mount.src == "snapshots" {
			bind = "--bind"
		}
		args = append(args, bind, fmt.Sprintf("/proc/self/fd/%d", 3+len(descriptors)), mount.dst)
		pins, descriptors = append(pins, pin), append(descriptors, fd)
	}
	args = append(args, "--chdir", "/code", "--", "/usr/bin/python3", "-B", "-s", "-c",
		"from engine.v6.compressor import controller_main; controller_main()",
		"--lean-root", "/code/verification/lean", "--challenge-decl", s.problem.ChallengeDecl,
		"--verify-timeout", strconv.FormatFloat(s.options.VerifyTimeout.Seconds(), 'f', -1, 64)+"s")
	cmd := exec.CommandContext(ctx, "/usr/bin/bwrap", args...)
	cmd.ExtraFiles, cmd.Env = descriptors, []string{"PATH=/usr/bin:/bin"}
	out, err := cmd.Output()
	if err != nil {
		return nil, err
	}
	for _, pin := range pins {
		if err := pin.Verify(); err != nil {
			return nil, err
		}
	}
	var stages []string
	if len(out) > 4096 || novelty.Decode(out, &stages) != nil {
		return nil, ErrInvalid
	}
	return stages, nil
}

func (s *simplifier) stageCompressor(repo, lean string) error {
	code, err := PinDir(repo)
	if err != nil {
		return err
	}
	defer code.Close()
	root, err := PinDir(lean)
	if err != nil {
		return err
	}
	defer root.Close()
	for _, name := range []string{"lean-toolchain", "lake-manifest.json"} {
		expected, err := code.ReadFile("verification/lean/"+name, 4<<20)
		if err != nil {
			return err
		}
		actual, err := root.ReadFile(name, 4<<20)
		if err != nil || !bytes.Equal(actual, expected) {
			return ErrUnsafePath
		}
		if err := s.work.WriteAtomic("code/verification/lean/"+name, expected); err != nil {
			return err
		}
	}
	// The parent bind is read-only when bwrap mounts the pinned Lake tree.
	lake, err := s.work.subdir("code/verification/lean/.lake", true)
	if err != nil {
		return err
	}
	defer lake.Close()
	for _, name := range []string{"compressor.py", "sandbox.py", "path_guard.py"} {
		raw, err := code.ReadFile("engine/v6/"+name, 1<<20)
		if err != nil {
			return err
		}
		if err := s.work.WriteAtomic("code/engine/v6/"+name, raw); err != nil {
			return err
		}
	}
	if err := s.work.WriteAtomic("input/Challenge.lean", s.challenge); err != nil {
		return err
	}
	dir, err := s.copySolution("input", s.best.files)
	if err != nil {
		return err
	}
	return dir.Close()
}
