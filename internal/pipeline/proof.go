package pipeline

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"syscall"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/explorer"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
)

const (
	proofDir        = "04_proof"
	solutionDir     = proofDir + "/Solution"
	guardPath       = proofDir + "/guard_state.json"
	wavePath        = proofDir + "/wave_state.json"
	metaPath        = proofDir + "/run_meta.json"
	provenancePath  = proofDir + "/proof_provenance.json"
	legacyPath      = proofDir + "/legacy_run_attestation.json"
	tracePath       = proofDir + "/citations_trace.json"
	graphPath       = proofDir + "/proof_graph.json"
	blueprintPath   = proofDir + "/blueprint_plan.json"
	ledgerPath      = proofDir + "/run_ledger.jsonl"
	falsifyPath     = proofDir + "/falsify_log.jsonl"
	warningPath     = proofDir + "/falsify_warnings.jsonl"
	obstructionPath = proofDir + "/obstructions.jsonl"
	vaultPath       = proofDir + "/lemma_vault/index.json"
	simplifyPath    = proofDir + "/simplify_receipt.json"
	barrierPath     = proofDir + "/BARRIER_REPORT.md"
	verifyDir       = "05_verify"
	auditPath       = verifyDir + "/audit-receipt.json"

	proved      = "proved"
	barrier     = "barrier_documented"
	exhausted   = "budget_exhausted"
	interrupted = "interrupted"
)

type RunMeta struct {
	ProverFamily         string   `json:"prover_family"`
	ContributingFamilies []string `json:"contributing_families,omitzero"`
	StrategistFamily     string   `json:"strategist_family,omitzero"`
	Stage4Mode           string   `json:"stage_4_mode,omitzero"`
	SimplifyOutcome      string   `json:"simplify_outcome,omitzero"`
	WallMinutes          int      `json:"wall_minutes"`
	WavesUsed            int      `json:"waves_used"`
	Status               string   `json:"status"`
}

type GuardState struct {
	WavesCompleted        int    `json:"waves_completed"`
	ConsecutiveStallWaves int    `json:"consecutive_stall_waves"`
	BestSorryCount        int    `json:"best_sorry_count"`
	Status                string `json:"status,omitzero"`
}

func (g GuardState) valid(p admission.Problem, m RunMeta) bool {
	cap := p.BudgetCap
	return (g.Status == "" || g.Status == m.Status) && m.ProverFamily == p.ProverFamily && m.WallMinutes >= 0 && m.WallMinutes <= cap.MaxWallMinutes &&
		m.WavesUsed == g.WavesCompleted && g.WavesCompleted >= 0 && g.WavesCompleted <= cap.MaxWaves &&
		g.BestSorryCount >= 0 && g.ConsecutiveStallWaves >= 0 && g.ConsecutiveStallWaves <= min(g.WavesCompleted, cap.StallWaves)
}

// proofFamilies is the launch matrix. The sole cross-family route consumes
// both available proving families; it is valid for Stage 5, not for the PC.
func proofFamilies(p admission.Problem, strategist string) ([]string, error) {
	if (p.Mode == admission.Standard || p.Mode == admission.Moonshot) && (p.ProverFamily == "google" || p.ProverFamily == "openai") {
		if strategist == "" || strategist == p.ProverFamily {
			return []string{p.ProverFamily}, nil
		}
		if p.Mode == admission.Moonshot && p.ProverFamily == "openai" && strategist == "google" {
			return []string{"google", "openai"}, nil
		}
	}
	return nil, errors.New("unauthorized proof mode, prover or strategist family")
}

func (m RunMeta) checkFamilies(p admission.Problem) error {
	want, err := proofFamilies(p, m.StrategistFamily)
	if err != nil || m.ProverFamily != p.ProverFamily {
		return errors.New("invalid proof family route")
	}
	got := slices.Clone(m.ContributingFamilies)
	slices.Sort(got)
	switch m.Stage4Mode {
	case "": // Only an owner-attested archive can use the legacy projection.
		if got == nil && m.StrategistFamily == "" && m.SimplifyOutcome == "" {
			return nil
		}
	case "fast_pass":
		if p.Mode == admission.Standard && slices.Equal(got, want) {
			return nil
		}
	case "blueprint_portfolio":
		if slices.Equal(got, want) {
			return nil
		}
	case "imported_verified":
		// No Strategist turn is launched on import. Even a STANDARD
		// destination must retain both families of an inherited proof.
		if m.StrategistFamily == "" && m.Status == proved && (slices.Equal(got, want) || slices.Equal(got, []string{"google", "openai"})) {
			return nil
		}
	}
	return errors.New("inconsistent proof contributors or stage 4 mode")
}

func (r *run) contributingFamilies() []string {
	if len(r.meta.ContributingFamilies) == 0 {
		return []string{r.problem.ProverFamily}
	}
	return slices.Clone(r.meta.ContributingFamilies)
}

func (r *run) proof() error {
	r.bindingsV2.CitationsTraceSHA256 = ""
	meta, metaHash, err := readJSON[RunMeta](r.root, metaPath)
	if err != nil {
		return err
	}
	r.meta = meta
	guard, guardHash, err := readJSON[GuardState](r.root, guardPath)
	if err != nil || !guard.valid(r.problem, r.meta) {
		return errors.New("inconsistent proof budget or guard")
	}
	if err := r.meta.checkFamilies(r.problem); err != nil {
		return err
	}
	if err := r.proofArtifacts(); err != nil {
		return err
	}
	_, err = inspect(r.root, provenancePath)
	if errors.Is(err, fs.ErrNotExist) {
		return r.legacyProof()
	}
	if err != nil {
		return err
	}
	return r.signedProof(guard, metaHash, guardHash)
}

func (r *run) signedProof(guard GuardState, metaHash, guardHash string) error {
	var p proof.ProofProvenance
	var err error
	if r.lease != nil {
		p, err = r.lease.VerifyProvenance(r.policy)
	} else {
		p, err = proof.VerifyProvenance(r.root.Name(), r.policy)
	}
	if err != nil {
		return fmt.Errorf("proof provenance: %w", err)
	}
	// VerifyProvenance validated the complete metadata projection. Pin
	// these exact reads too, including mode-dependent budget checks above.
	if !p.Authoritative || p.RunID != r.problem.RunID || p.ChallengeSHA256 != r.problem.ChallengeSHA256 ||
		p.RunMetaSHA256 != metaHash || p.GuardStateSHA256 != guardHash {
		return errors.New("unauthorized or mismatched proof provenance")
	}
	if err := r.checkTerminal(p, guard); err != nil {
		return fmt.Errorf("proof provenance: %w", err)
	}
	r.bindingsV2.CitationsTraceSHA256 = p.CitationsTraceSHA256
	r.boundAuditHash = p.AuditReceiptSHA256
	return nil
}

func (r *run) legacyProof() error {
	if !r.archival || r.meta.Stage4Mode != "" {
		return errors.New("missing proof provenance")
	}
	for _, name := range []string{graphPath, falsifyPath, warningPath, obstructionPath, vaultPath, simplifyPath, proofDir + "/.branches"} {
		if present(r.root, name) {
			return errors.New("stripped v4 proof is not a historical archive")
		}
	}
	source, err := authenticateSource(r.root, r.policy, r.problem.ChallengeSHA256, r.legacyAttestation)
	if err != nil || source.runID != r.problem.RunID || source.prover != r.meta.ProverFamily {
		return errors.Join(errors.New("invalid historical proof attestation"), err)
	}
	r.meta.ContributingFamilies = source.families
	r.boundAuditHash = source.auditHash
	return nil
}

func (r *run) checkAudit() error {
	if err := r.audit(); err != nil {
		return err
	}
	if r.bindings.AuditReceiptSHA256 != r.boundAuditHash {
		return errors.New("changed signed audit receipt")
	}
	return nil
}

func (r *run) proofArtifacts() error {
	switch {
	case r.meta.Status == proved:
		files, err := solutionFiles(r.root)
		if err != nil || len(files) == 0 {
			return errors.New("proved run requires Lean solutions")
		}
		return nil
	case r.meta.Status == barrier && r.problem.Mode == admission.Moonshot,
		r.meta.Status == exhausted && r.problem.Mode == admission.Standard:
		data, err := document(r.root, barrierPath, maxDocument)
		if err != nil {
			return err
		}
		return checkBarrier(data)
	case r.meta.Status == interrupted:
		return nil
	}
	return errors.New("invalid proof status for mode")
}

// Replay semantics in addition to the cryptographic chain. Recovery and
// readers must agree about reservations, enrollment and live tab identities.
type ledgerState struct {
	families                   []string
	pending                    map[string]proof.RunLedgerEntry
	seen                       map[string]bool
	epochs                     int
	imported, testOnly, polish bool
	lastRecovery               string
}

func replayLedger(entries []proof.RunLedgerEntry) (ledgerState, error) {
	s := ledgerState{pending: map[string]proof.RunLedgerEntry{}, seen: map[string]bool{}}
	for _, event := range entries {
		if err := s.apply(event); err != nil {
			return s, fmt.Errorf("ledger sequence %d: %w", event.Seq, err)
		}
	}
	slices.Sort(s.families)
	return s, nil
}

func (s *ledgerState) apply(e proof.RunLedgerEntry) error {
	switch e.Event {
	case "contributor_enrolled":
		return s.enroll(e)
	case "import_event":
		s.imported = true
	case "epoch_reserved":
		return s.reserve(e.Epoch)
	case "worker_launched", "simplify_launch":
		return s.launch(e)
	case "worker_retired":
		return s.retire(e)
	case "simplify_rollback":
		s.polish = true
	case "recovery_preserved_proved", "recovery_interrupted":
		return s.recovered(e.Event)
	default:
		return proof.ErrInvalid
	}
	return nil
}

func (s *ledgerState) enroll(e proof.RunLedgerEntry) error {
	if s.imported || s.epochs != 0 || s.lastRecovery != "" || slices.Contains(s.families, e.Family) {
		return proof.ErrInvalid
	}
	s.families = append(s.families, e.Family)
	s.testOnly = s.testOnly || e.Role == "local_test"
	return nil
}

func (s *ledgerState) proofOpen() bool { return !s.imported && !s.polish && s.lastRecovery == "" }

func (s *ledgerState) reserve(epoch int) error {
	if !s.proofOpen() || epoch != s.epochs+1 || len(s.families) == 0 || len(s.pending) > 0 {
		return errors.New("invalid epoch reservation")
	}
	s.epochs = epoch
	return nil
}

func (s *ledgerState) launch(e proof.RunLedgerEntry) error {
	if e.Event == "simplify_launch" {
		s.polish = true
		if e.ControllerTabID == "" {
			return nil
		} // deterministic compressor
	} else if !s.proofOpen() || s.epochs < 1 || !slices.Contains(s.families, e.Family) || e.Epoch != 0 && e.Epoch != s.epochs {
		return errors.New("unreserved proof worker")
	}
	if s.seen[e.ControllerTabID] || !tabName.MatchString(e.ControllerTabID) {
		return errors.New("invalid controller tab identity")
	}
	s.seen[e.ControllerTabID] = true
	s.pending[e.ControllerTabID] = e
	return nil
}

func (s *ledgerState) retire(e proof.RunLedgerEntry) error {
	launch, ok := s.pending[e.ControllerTabID]
	if !ok || launch.Event != "worker_launched" || e.Family != "" && launch.Family != e.Family || e.Epoch != 0 && launch.Epoch != e.Epoch || e.Role != "" && launch.Role != e.Role {
		return errors.New("unmatched proof worker retirement")
	}
	delete(s.pending, e.ControllerTabID)
	return nil
}

func (s *ledgerState) recovered(event string) error {
	if s.lastRecovery != "" && s.lastRecovery != event {
		return proof.ErrInvalid
	}
	s.lastRecovery = event
	if event == "recovery_preserved_proved" {
		for id, launch := range s.pending {
			if launch.Event == "simplify_launch" {
				delete(s.pending, id)
			}
		}
	}
	return nil
}

func (r *run) checkTerminal(p proof.ProofProvenance, guard GuardState) error {
	entries, err := proof.VerifyRunLedger(r.root.Name(), r.policy, r.problem.RunID)
	if err != nil {
		return err
	}
	if err := checkEpochSummary(entries, p, guard); err != nil {
		return err
	}
	var g proof.ProofGraph
	raw, err := read(r.root, graphPath, 64<<20)
	if err != nil || digest(raw) != p.ProofGraphSHA256 || proof.Decode(raw, &g) != nil || len(g.Nodes) == 0 {
		return errors.New("invalid terminal proof graph")
	}
	return r.checkGraph(g, p, guard)
}

func checkEpochSummary(entries []proof.RunLedgerEntry, p proof.ProofProvenance, guard GuardState) error {
	// Verify the very same snapshot being replayed, even if a cooperating
	// log writer appended since the first cryptographic generation check.
	if uint64(len(entries)) < p.LedgerHeadSeq || entries[p.LedgerHeadSeq-1].Digest() != p.LedgerHeadSHA256 {
		return errors.New("ledger head changed")
	}
	for _, entry := range entries[p.LedgerHeadSeq:] {
		if !strings.HasPrefix(entry.Event, "simplify_") && !strings.HasPrefix(entry.Event, "recovery_") {
			return errors.New("unsigned generation transition")
		}
		if entry.Family != "" && !slices.Contains(p.ContributingFamilies, entry.Family) {
			return errors.New("new post-head contributor")
		}
	}
	state, err := replayLedger(entries)
	if err != nil {
		return err
	}
	return state.matches(p, guard)
}

func (s *ledgerState) matches(p proof.ProofProvenance, guard GuardState) error {
	families := slices.Clone(p.ContributingFamilies)
	slices.Sort(families)
	if s.testOnly || s.epochs != guard.WavesCompleted || guard.Status != p.Status || s.imported != (p.Stage4Mode == "imported_verified") || !s.imported && !slices.Equal(families, s.families) {
		return errors.New("ledger, guard or contributor summary mismatch")
	}
	if (s.lastRecovery == "recovery_interrupted") != (p.Status == interrupted) || (s.lastRecovery == "recovery_preserved_proved" || s.polish) && p.Status != proved {
		return errors.New("inconsistent recovery status")
	}
	for _, launch := range s.pending {
		if launch.Event == "worker_launched" {
			return errors.New("unretired proof worker")
		}
	}
	return nil
}

func (r *run) checkGraph(g proof.ProofGraph, p proof.ProofProvenance, guard GuardState) error {
	idx, err := g.ProjectLeanIndex(r.root.Name())
	if err != nil {
		return err
	}
	if err := r.checkVaultNodes(g, p); err != nil {
		return err
	}
	if err := r.checkNodeEvidence(g, p); err != nil {
		return err
	}
	if p.Status == proved {
		if guard.BestSorryCount != 0 || p.BarrierReportSHA256 != "" {
			return errors.New("inconsistent verified proof summary")
		}
		if err := r.checkPolish(p); err != nil {
			return err
		}
		return r.checkVerifiedNodes(g, idx, p)
	}
	return r.checkStoppedGraph(g, p, guard)
}

func (r *run) checkStoppedGraph(g proof.ProofGraph, p proof.ProofProvenance, guard GuardState) error {
	if g.Phase != p.Stage4Mode || g.Nodes[0].Status != p.Status || g.Nodes[0].ID != "target" || g.Nodes[0].Name != r.problem.TargetDecl {
		return errors.New("inconsistent stopped graph")
	}
	if present(r.root, solutionDir) || p.AuditReceiptSHA256 != "" || p.SimplifyReceiptSHA256 != "" || r.meta.SimplifyOutcome != "" {
		return errors.New("non-proof has verified evidence")
	}
	if p.Status != interrupted {
		return r.checkBarrierSummary(g, guard)
	}
	return nil
}

func (r *run) checkPolish(p proof.ProofProvenance) error {
	s, _, err := readJSON[proof.SimplifyState](r.root, proofDir+"/simplify_state.json")
	if err != nil || s.Validate() != nil {
		return errors.New("invalid simplification state")
	}
	rec, hash, err := readJSON[proof.SimplifyReceipt](r.root, simplifyPath)
	if err != nil || hash != p.SimplifyReceiptSHA256 || rec.Validate() != nil || rec.Outcome != s.Status || rec.Outcome != r.meta.SimplifyOutcome {
		return errors.New("unbound simplification outcome")
	}
	return checkPolishAudit(rec, s.Attempted, p.AuditReceiptSHA256)
}

func checkPolishAudit(rec proof.SimplifyReceipt, attempted bool, auditHash string) error {
	if rec.Outcome == "pending" {
		// Generation X remains valid if the mutable one-shot reservation has
		// already been set but the new receipt did not reach commit.
		if rec.BaselineAuditSHA256 != auditHash {
			return errors.New("wrong verified baseline")
		}
		return nil
	}
	if !attempted || !rec.SandboxEnforced || !rec.ComparatorPass || !rec.LeancheckerPass || rec.FinalAuditSHA256 != auditHash {
		return errors.New("missing post-proof kernel evidence")
	}
	return nil
}

func (r *run) checkVaultNodes(g proof.ProofGraph, p proof.ProofProvenance) error {
	idx, hash, err := readJSON[proof.VaultIndex](r.root, vaultPath)
	if err != nil || hash != p.LemmaVaultIndexSHA256 || idx.Validate() != nil {
		return errors.New("invalid Vault summary")
	}
	if err := r.checkVaultInventory(idx); err != nil {
		return err
	}
	return checkVaultProjection(g, idx)
}

func checkVaultProjection(g proof.ProofGraph, idx proof.VaultIndex) error {
	// VerifyProvenance has already replayed each receipt and its standard
	// axiom set. Bind the corresponding Studio claims to that same index.
	entries := map[string]proof.VaultEntry{}
	for _, v := range idx.Entries {
		entries[v.Slug] = v
	}
	for _, n := range g.Nodes {
		if n.VaultRef == "" {
			continue
		}
		if !vaultNodeMatches(g.Phase, n, entries[n.VaultRef]) {
			return errors.New("unbound Vault node")
		}
		delete(entries, n.VaultRef)
	}
	if len(entries) != 0 {
		return errors.New("missing Vault nodes")
	}
	return nil
}

func vaultNodeMatches(phase string, n proof.ProofNode, v proof.VaultEntry) bool {
	if v.Slug == "" || v.BranchID != n.BranchID || v.Decl != n.Name {
		return false
	}
	return phase == "verified" || n.Status == "verified" && n.SourceSHA256 == v.SourceSHA256 && n.LiveSourcePath == proofDir+"/lemma_vault/"+v.Slug+".lean"
}

func (r *run) checkVaultInventory(idx proof.VaultIndex) error {
	const dir = proofDir + "/lemma_vault/"
	allowed := map[string]bool{".vault.lock": true, "index.json": true, "receipts": true}
	for _, v := range idx.Entries {
		allowed[v.Slug+".lean"] = true
		allowed["receipts/"+v.Slug+"-"+v.SourceSHA256[:8]+".json"] = true
	}
	return fs.WalkDir(r.root.FS(), strings.TrimSuffix(dir, "/"), func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if path+"/" == dir {
			return nil
		}
		rel := strings.TrimPrefix(path, dir)
		if !allowed[rel] || d.IsDir() != (rel == "receipts") || d.Type()&fs.ModeSymlink != 0 {
			return errors.New("unindexed Vault evidence")
		}
		return nil
	})
}

func readProofLog(root *os.Root, name string) ([]byte, error) {
	f, err := openRegular(root, name)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	// Share the writer's inode lock. A parallel interactive screen must
	// never be decoded halfway through its single durable JSONL append.
	for {
		err = syscall.Flock(int(f.Fd()), syscall.LOCK_SH)
		if !errors.Is(err, syscall.EINTR) {
			break
		}
	}
	if err != nil {
		return nil, err
	}
	st, err := f.Stat()
	if err != nil || st.Size() > 64<<20 || st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) {
		return nil, errUnsafe
	}
	data, err := io.ReadAll(io.NewSectionReader(f, 0, st.Size()))
	after, check := inspect(root, name)
	if err != nil || check != nil || !os.SameFile(st, after) || int64(len(data)) != st.Size() || st.Size() != after.Size() {
		return nil, errRotated
	}
	return data, nil
}

func readEvidenceLog[T any](root *os.Root, name, hash string) ([]T, error) {
	raw, err := readProofLog(root, name)
	if err != nil {
		return nil, err
	}
	if hash != "" && digest(raw) != hash {
		return nil, errors.New("changed proof evidence log")
	}
	var rows []T
	for len(raw) > 0 {
		line, rest, ok := bytes.Cut(raw, []byte{'\n'})
		var row T
		if !ok || novelty.Decode(line, &row) != nil {
			return nil, proof.ErrInvalid
		}
		rows = append(rows, row)
		raw = rest
	}
	return rows, nil
}

type screenKey struct {
	branch string
	ref    proof.StatementRef
}

func (r *run) checkNodeEvidence(g proof.ProofGraph, p proof.ProofProvenance) error {
	records, err := readEvidenceLog[proof.SubLemmaScreenRecord](r.root, falsifyPath, p.FalsifyLogSHA256)
	if err != nil {
		return err
	}
	obs, err := readEvidenceLog[proof.ObstructionEvent](r.root, obstructionPath, p.ObstructionsSHA256)
	if err != nil {
		return err
	}
	screens, err := indexScreens(records)
	if err != nil {
		return err
	}
	version := strings.TrimPrefix(p.EngineVersion, "v")
	archive := strings.HasPrefix(version, "0.4.") || strings.HasPrefix(version, "0.3.") || strings.HasPrefix(version, "0.2.")
	events, err := r.authorizedObstructions(g, screens, obs, archive)
	if err != nil {
		return err
	}
	for _, n := range g.Nodes {
		if err := resolveObstructions(n, screens, events, archive); err != nil {
			return err
		}
	}
	return nil
}

func derivedRefutation(reason string) bool {
	return reason == "critical_node_falsified" || reason == "recursive_child_falsified"
}

// Derived events name the affected node, not the cause. New events bind the
// direct obstruction explicitly. Old, unlinked batches cannot inherit authority
// from a later replay (or an unrelated refutation in a mixed legacy branch).
func (r *run) authorizedObstructions(g proof.ProofGraph, screens map[screenKey]proof.SubLemmaScreenRecord, obs []proof.ObstructionEvent, archive bool) (map[string]proof.ObstructionEvent, error) {
	legacy := map[string]bool{}
	for _, s := range screens {
		if s.Verdict != "falsified" {
			continue
		}
		if s.SchemaVersion == proof.SubLemmaScreenSchemaV1 {
			legacy[s.BranchID] = true
		} else if err := proof.VerifyScreenReplay(r.root.Name(), r.policy, s); err != nil {
			return nil, err
		}
	}
	seen := map[string]bool{}
	legacyDirect := map[string]string{}
	critical := map[string]bool{}
	events := map[string]proof.ObstructionEvent{}
	for _, e := range obs {
		s, ok := screens[screenKey{e.BranchID, e.StatementRef}]
		if !ok || e.Validate() != nil || seen[e.ObstructionID] || e.Reason == "falsified" && s.Verdict != "falsified" {
			return nil, errors.New("unbound or duplicate obstruction revision")
		}
		seen[e.ObstructionID] = true
		if !archive && e.Reason == "falsified" {
			if s.SchemaVersion == proof.SubLemmaScreenSchemaV1 {
				legacyDirect[e.ObstructionID] = e.BranchID
				continue
			}
			n := graphNode(&g, e.NodeID)
			if n != nil && n.Critical && n.BranchID == e.BranchID && n.StatementRef() == e.StatementRef {
				critical[e.BranchID] = true
			}
		}
		if !archive && derivedRefutation(e.Reason) {
			_, id, linked := strings.Cut(e.Detail, "; refutation=")
			if linked {
				if legacyDirect[id] == e.BranchID {
					continue
				}
				cause := events[id]
				if cause.BranchID != e.BranchID || cause.Reason != "falsified" {
					return nil, errors.New("invalid branch refutation link")
				}
			} else if legacy[e.BranchID] || !critical[e.BranchID] {
				continue
			}
		}
		events[e.ObstructionID] = e
	}
	return events, nil
}

func indexScreens(records []proof.SubLemmaScreenRecord) (map[screenKey]proof.SubLemmaScreenRecord, error) {
	screens := map[screenKey]proof.SubLemmaScreenRecord{}
	latest := map[[2]string]int{}
	for _, s := range records {
		id := [2]string{s.BranchID, s.NodeID}
		if s.Validate() != nil || s.NodeRevision <= latest[id] {
			return nil, errors.New("conflicting screen revision")
		}
		latest[id] = s.NodeRevision
		screens[screenKey{s.BranchID, s.StatementRef}] = s
	}
	return screens, nil
}

func resolveObstructions(n proof.ProofNode, screens map[screenKey]proof.SubLemmaScreenRecord, events map[string]proof.ObstructionEvent, archive bool) error {
	if n.Status != "falsified" && n.Status != "pruned" && len(n.ObstructionIDs) == 0 {
		return nil
	}
	s, ok := screens[screenKey{n.BranchID, n.StatementRef()}]
	if !ok || len(n.ObstructionIDs) == 0 {
		return errors.New("missing exact node screen or obstruction revision")
	}
	refuted := false
	for _, id := range n.ObstructionIDs {
		e, ok := events[id]
		if !ok || e.BranchID != n.BranchID || e.StatementRef != n.StatementRef() {
			return errors.New("stale obstruction revision")
		}
		refuted = refuted || e.Reason == "falsified"
	}
	if refuted && !archive && s.SchemaVersion != proof.SubLemmaScreenSchema {
		return errors.New("legacy refutation in active graph")
	}
	if n.Status == "falsified" && (!refuted || !s.WitnessReplayed || s.Verdict != "falsified") {
		return errors.New("unreplayed refutation")
	}
	return nil
}

// The closed graph wire has no separate count field. Recompute the verified
// census from the exact Solution bytes, including private module-local names,
// rather than accepting a subset of otherwise well-formed visible nodes.
func (r *run) checkVerifiedNodes(g proof.ProofGraph, idx proof.LeanIndex, p proof.ProofProvenance) error {
	audit, hash, err := readJSON[verifier.Receipt](r.root, auditPath)
	if err != nil || hash != p.AuditReceiptSHA256 {
		return errors.New("changed proof inventory")
	}
	pin, err := proof.PinDir(r.root.Name())
	if err != nil {
		return err
	}
	defer pin.Close()
	files, err := snapshotImport(r.root, pin, audit)
	if err != nil {
		return err
	}
	decls, err := paper.SolutionDeclarations(files)
	if err != nil || len(decls) != len(idx.Nodes) {
		return errors.New("verified graph declaration count mismatch")
	}
	byKey, err := verifiedNodeIndex(g, audit.ResolvedProofDecl)
	if err != nil {
		return err
	}
	return checkDeclarationEdges(decls, byKey)
}

func verifiedNodeIndex(g proof.ProofGraph, target string) (map[string]proof.ProofNode, error) {
	byKey := map[string]proof.ProofNode{}
	found := false
	for _, n := range g.Nodes {
		if n.File == "" {
			continue
		}
		key := n.File + "\x00" + n.Name
		if n.Status != "verified" || n.SorryCount != 0 || byKey[key].ID != "" {
			return nil, proof.ErrInvalid
		}
		byKey[key] = n
		found = found || n.Name == target
	}
	if !found {
		return nil, errors.New("missing verified target")
	}
	return byKey, nil
}

func checkDeclarationEdges(decls []paper.LeanDecl, byKey map[string]proof.ProofNode) error {
	ids := map[string]string{}
	for _, d := range decls {
		n := byKey[d.File+"\x00"+d.Name]
		if n.ID == "" || n.Kind != d.Kind || n.Start != d.LineStart || n.End != d.LineEnd || n.LeanStatementSHA256 != digest([]byte(d.Signature)) {
			return errors.New("verified graph statement mismatch")
		}
		ids[d.SolutionKey()] = n.ID
	}
	for _, d := range decls {
		n := byKey[d.File+"\x00"+d.Name]
		deps := make([]string, len(d.Dependencies))
		for i, key := range d.Dependencies {
			deps[i] = ids[key]
		}
		if !slices.Equal(n.Deps, deps) {
			return errors.New("verified prerequisite mismatch")
		}
	}
	return nil
}

// Do not skip hidden directories: the receipt must cover even an extra source
// which the compiler would otherwise ignore.
func solutionFiles(root *os.Root) ([]string, error) {
	if err := checkDir(root, solutionDir); err != nil {
		return nil, err
	}
	var files []string
	err := fs.WalkDir(root.FS(), solutionDir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.Type()&fs.ModeSymlink != 0 {
			return errUnsafe
		}
		if !d.IsDir() && strings.HasSuffix(path, ".lean") {
			if _, err := inspect(root, path); err != nil {
				return err
			}
			files = append(files, path)
		}
		return nil
	})
	return files, err
}

type screen struct {
	sorry       int
	forbidden   []string
	fingerprint string
}

func (s screen) ready() bool {
	return s.fingerprint != "" && s.sorry == 0 && len(s.forbidden) == 0
}

type sourceReader func(*os.Root, string, int64) ([]byte, error)

func scan(root *os.Root) (screen, error) {
	return scanWith(root, readOnce)
}

// A rename or deletion invalidates the whole inventory, not just one file.
// An unsafe alias is a policy violation, never a reason to keep retrying.
func scanWith(root *os.Root, readSource sourceReader) (screen, error) {
	var err error
	for range 3 {
		var s screen
		s, err = scanOnce(root, readSource)
		if err == nil {
			return s, nil
		}
		if !errors.Is(err, fs.ErrNotExist) && !errors.Is(err, errRotated) {
			break
		}
	}
	return screen{}, err
}

func scanOnce(root *os.Root, readSource sourceReader) (screen, error) {
	var result screen
	files, err := solutionFiles(root)
	if err != nil || len(files) == 0 {
		return result, err
	}
	h := sha256.New()
	hasSource := false
	for _, name := range files {
		data, err := readSource(root, name, maxSource)
		if err != nil {
			return result, err
		}
		hasSource = hasSource || len(bytes.TrimSpace(data)) != 0
		count, forbidden := verifier.ScanStaticForbidden(string(data))
		result.sorry += count
		result.forbidden = append(result.forbidden, forbidden...)
		fmt.Fprintf(h, "%s\x00%s", name, digest(data))
	}
	if hasSource { // a just-created, empty file isn't a proof attempt
		result.fingerprint = fmt.Sprintf("%x", h.Sum(nil))
	}
	return result, nil
}

func (r *run) audit() error {
	if r.meta.Status != proved {
		return errors.New("a stopped run cannot advance to verification")
	}
	data, err := document(r.root, auditPath, maxDocument)
	var rec verifier.Receipt
	if err != nil || novelty.Decode(data, &rec) != nil {
		return errors.New("invalid verifier receipt")
	}
	if err := r.verifyReceipt(rec); err != nil {
		return err
	}
	r.bindings.AuditReceiptSHA256 = digest(data)
	r.receipt = rec
	return nil
}

// Stage 6 only. The verifier can finish a proof before a receipt exists on
// disk; never make Stage 5 success depend on the manuscript source parser.
func (r *run) inventoryProof() error {
	profile, err := paper.AnalyzeProof(r.root, r.receipt)
	if err != nil {
		return fmt.Errorf("proof profile: %w", err)
	}
	if profile.AuditReceiptSHA256 != r.bindings.AuditReceiptSHA256 {
		return errors.New("audit receipt changed after verification")
	}
	r.profile = profile
	r.spans = make(map[string]paper.LeanDecl, len(profile.Declarations))
	r.decls = map[string]bool{r.problem.TargetDecl: true} // verified short target alias
	for _, decl := range profile.Declarations {
		r.decls[decl.Name] = true
		r.spans[decl.Name] = decl
	}
	// Like the explorer, resolve a short target to its verified Solution,
	// even if the Challenge contains a bare definition of the same name.
	r.spans[r.problem.TargetDecl] = r.spans[profile.ResolvedProofDecl]
	return nil
}

// An implicit challenge declaration is filled with the resolved name by
// verifier.applyAuditOK. It must still be the intake's effective goal.
func (r *run) bound(rec verifier.Receipt) bool {
	p := r.problem
	if rec.Outcome != "" || rec.ChallengeSHA256 != p.ChallengeSHA256 || rec.TargetDecl != p.TargetDecl {
		return false
	}
	if !fs.ValidPath(rec.ChallengePath) || filepath.Base(rec.ChallengePath) != "Challenge.lean" || strings.ContainsAny(rec.ChallengePath, "\\%\x00") {
		return false
	}
	return goalMatches(p, rec)
}

func goalMatches(p admission.Problem, rec verifier.Receipt) bool {
	goal := p.ChallengeDecl
	if goal == "" {
		goal = p.TargetDecl
	}
	return (rec.ResolvedGoalDecl == goal || rec.ResolvedGoalDecl == "Challenge."+goal) &&
		(rec.ChallengeDecl == p.ChallengeDecl || p.ChallengeDecl == "" && rec.ChallengeDecl == rec.ResolvedGoalDecl)
}

// The v6 reader expects Challenge.lean and Solution/ to be siblings. Adapt
// only the layout, preserving the original receipt hash for downstream gates.
// Copy the disk inventory, NOT the receipt inventory: Explorer checks both
// directions, static screens, LOC, declarations, axioms and sandbox evidence.
func (r *run) verifyReceipt(rec verifier.Receipt) error {
	if !r.bound(rec) || len(rec.SolutionFiles) == 0 {
		return errors.New("unbound verifier receipt")
	}
	return scratch(func(dir string) error {
		if err := r.copyProof(dir); err != nil {
			return err
		}
		root, err := os.OpenRoot(dir)
		if err != nil {
			return err
		}
		defer root.Close()
		rec.ChallengePath = "Challenge.lean"
		data, err := novelty.Canonical(rec)
		if err != nil {
			return err
		}
		if _, _, err := explorer.ReadVerifiedProof(root, data); err != nil {
			return fmt.Errorf("invalid proof: %w", err)
		}
		nodes, err := explorer.ParseLeanSourceGraph(root.FS(), []string{rec.ChallengePath})
		if err != nil {
			return err
		}
		r.decls = map[string]bool{rec.TargetDecl: true, rec.ResolvedProofDecl: true, rec.ResolvedGoalDecl: true}
		if rec.ChallengeDecl != "" {
			r.decls[rec.ChallengeDecl] = true
		}
		for _, n := range nodes {
			r.decls[n.Name] = true
		}
		return nil
	})
}

func (r *run) copyProof(dir string) error {
	if err := os.WriteFile(filepath.Join(dir, "Challenge.lean"), r.challenge, 0600); err != nil {
		return err
	}
	files, err := solutionFiles(r.root)
	if err != nil {
		return err
	}
	for _, path := range files {
		b, err := document(r.root, path, maxSource)
		if err != nil {
			return err
		}
		name := filepath.Join(dir, strings.TrimPrefix(path, proofDir+"/"))
		if err := os.MkdirAll(filepath.Dir(name), 0700); err != nil {
			return err
		}
		if err := os.WriteFile(name, b, 0600); err != nil {
			return err
		}
	}
	return nil
}
