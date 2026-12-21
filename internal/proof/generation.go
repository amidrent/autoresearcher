package proof

import (
	"bytes"
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"math"
	"os"
	"reflect"
	"slices"
	"strings"
	"syscall"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
)

const (
	auditName      = "audit-receipt.json"
	metaName       = "run_meta.json"
	guardName      = "guard_state.json"
	graphName      = "proof_graph.json"
	stateName      = "simplify_state.json"
	simplifyName   = "simplify_receipt.json"
	provenanceName = "proof_provenance.json"
	criticDir      = "critic_reviews"
	leafAuditDir   = "leaf_audits"
	egressName     = "colab_egress.jsonl"
	planName       = "blueprint_plan.json"
)

// Checksummed byte-for-byte. Logs, the immutable vault and citations are
// run-wide inputs, not replaceable generation files. In particular the ledger
// is never a member of this list, a snapshot, or a rollback destination.
var generationNames = []string{auditName, metaName, guardName, graphName, stateName, simplifyName, provenanceName}

// Generation contains a frozen verification result. Solution keys include the
// Studio/receipt prefix "Solution/". Hashes and the signature are computed by
// the controller, never taken on trust from the producer.
type Generation struct {
	Solution        map[string][]byte
	AuditReceipt    []byte
	RunMeta         []byte
	GuardState      []byte
	ProofGraph      []byte
	SimplifyState   []byte
	SimplifyReceipt []byte
	Provenance      ProofProvenance
}

type generationFiles map[string][]byte

func (g Generation) files() (generationFiles, error) {
	files := generationFiles{auditName: g.AuditReceipt, metaName: g.RunMeta, guardName: g.GuardState, graphName: g.ProofGraph, stateName: g.SimplifyState, simplifyName: g.SimplifyReceipt}
	for name, data := range g.Solution {
		if !solutionFile(name) || len(data) == 0 || len(data) > maxArtifact {
			return nil, ErrUnsafePath
		}
		files[name] = data
	}
	for name, data := range files {
		if len(data) == 0 || len(data) > maxArtifact {
			return nil, fmt.Errorf("%w: missing or oversized %s", ErrInvalid, name)
		}
		files[name] = bytes.Clone(data)
	}
	return files, nil
}

func (files generationFiles) manifest() map[string]string {
	m := make(map[string]string, len(files))
	for name, data := range files {
		m[name] = digest(data)
	}
	return m
}

func collectSolution(d *PinnedDir, prefix string, files generationFiles) error {
	dir, err := openAt(d.dir, ".", syscall.O_DIRECTORY, 0)
	if err != nil {
		return err
	}
	defer dir.Close()
	entries, err := dir.ReadDir(-1)
	if err != nil {
		return err
	}
	for _, ent := range entries {
		name := ent.Name()
		if !local(name) || strings.HasPrefix(name, ".") {
			return ErrUnsafePath
		}
		if ent.IsDir() {
			child, err := d.subdir(name, false)
			if err != nil {
				return err
			}
			err = collectSolution(child, prefix+name+"/", files)
			child.Close()
			if err != nil {
				return err
			}
			continue
		}
		if !solutionFile(prefix + name) {
			return ErrUnsafePath
		}
		raw, err := d.ReadFile(name, maxArtifact)
		if err != nil {
			return err
		}
		files[prefix+name] = raw
	}
	return d.Verify()
}

func (m *RunMutation) livePath(name string) (*PinnedDir, string) {
	if name == auditName {
		return m.root, "05_verify/" + auditName
	}
	return m.stage, name
}

func (m *RunMutation) liveFiles() (generationFiles, bool, error) {
	files := generationFiles{}
	for _, name := range generationNames {
		d, path := m.livePath(name)
		raw, err := d.ReadFile(path, maxArtifact)
		if errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil {
			return nil, false, err
		}
		files[name] = raw
	}
	sol, err := m.stage.subdir("Solution", false)
	if errors.Is(err, fs.ErrNotExist) {
		return files, false, nil
	}
	if err != nil {
		return nil, false, err
	}
	defer sol.Close()
	return files, true, collectSolution(sol, "Solution/", files)
}

// The verifier receipt is the signed provenance's binding to all Solution
// bytes, not just the files mentioned by materialized graph nodes.
func (files generationFiles) checkAudit(p ProofProvenance) error {
	var r verifier.Receipt
	if novelty.Decode(files[auditName], &r) != nil || r.SchemaVersion != "ar-v6.audit.v1" || r.ChallengeSHA256 != p.ChallengeSHA256 || r.Status != "verified" || r.FailureCode != "" || r.Outcome != "" {
		return fmt.Errorf("%w: verifier receipt", ErrInvalid)
	}
	if !r.ComparatorPass || !r.LeancheckerPass || !r.SandboxEnforced || r.SandboxBackend != "bwrap-unshare-net" || !standardAxioms(r.Axioms) || r.SorryCount != 0 || len(r.SolutionFiles) == 0 {
		return fmt.Errorf("%w: missing kernel evidence", ErrInvalid)
	}
	seen := map[string]bool{}
	for _, f := range r.SolutionFiles {
		data := files[f.Path]
		if seen[f.Path] || !solutionFile(f.Path) || len(data) == 0 || digest(data) != f.SHA256 {
			return fmt.Errorf("%w: verifier inventory", ErrInvalid)
		}
		seen[f.Path] = true
	}
	for path := range files {
		if solutionFile(path) && !seen[path] {
			return fmt.Errorf("%w: unaudited file", ErrInvalid)
		}
	}
	return nil
}

// This projection stays below pipeline. The pipeline additionally enforces
// mode, budget caps, counters, per-helper screening and admission.
type generationMeta struct {
	ProverFamily         string   `json:"prover_family"`
	ContributingFamilies []string `json:"contributing_families,omitzero"`
	StrategistFamily     string   `json:"strategist_family,omitzero"`
	Stage4Mode           string   `json:"stage_4_mode,omitzero"`
	SimplifyOutcome      string   `json:"simplify_outcome,omitzero"`
	WallMinutes          int      `json:"wall_minutes"`
	WavesUsed            int      `json:"waves_used"`
	Status               string   `json:"status"`
}

type generationGuard struct {
	WavesCompleted        int    `json:"waves_completed"`
	ConsecutiveStallWaves int    `json:"consecutive_stall_waves"`
	BestSorryCount        int    `json:"best_sorry_count"`
	Status                string `json:"status,omitzero"`
}

func (files generationFiles) checkGeneration(p ProofProvenance, guard *generationGuard) error {
	var meta generationMeta
	if novelty.Decode(files[metaName], &meta) != nil || meta.Status != p.Status || meta.ProverFamily != p.ProverFamily || meta.StrategistFamily != p.StrategistFamily || meta.Stage4Mode != p.Stage4Mode || !slices.Equal(meta.ContributingFamilies, p.ContributingFamilies) {
		return fmt.Errorf("%w: generation metadata", ErrInvalid)
	}
	var graph ProofGraph
	if Decode(files[graphName], &graph) != nil || novelty.Decode(files[guardName], guard) != nil ||
		guard.WavesCompleted != meta.WavesUsed || guard.Status != "" && guard.Status != p.Status {
		return fmt.Errorf("%w: graph or guard", ErrInvalid)
	}
	if p.Status != "proved" {
		return nil
	}
	if graph.Phase != "verified" {
		return fmt.Errorf("%w: non-final graph", ErrInvalid)
	}
	idx := LeanIndex{Sources: map[string]string{}}
	for _, n := range graph.Nodes {
		if n.File != "" {
			if err := idx.add(n, files[n.File]); err != nil {
				return err
			}
		}
	}
	var state SimplifyState
	var receipt SimplifyReceipt
	if Decode(files[stateName], &state) != nil || Decode(files[simplifyName], &receipt) != nil || receipt.Outcome != meta.SimplifyOutcome {
		return fmt.Errorf("%w: simplification metadata", ErrInvalid)
	}
	if receipt.Attempted && (receipt.FinalAuditSHA256 != digest(files[auditName]) || !state.Attempted || state.Status != receipt.Outcome) {
		return fmt.Errorf("%w: final audit binding", ErrInvalid)
	}
	return files.checkAudit(p)
}

func (m *RunMutation) bindArtifacts(p *ProofProvenance, files generationFiles, policy novelty.Policy, entries []RunLedgerEntry) error {
	// Advisory only; do not change the signed provenance wire schema.
	if raw, err := m.stage.ReadFile(warningsName, maxArtifact); err == nil {
		if err := checkEvidence(warningsName, raw); err != nil {
			return err
		}
	} else if !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	p.RunMetaSHA256 = digest(files[metaName])
	p.GuardStateSHA256 = digest(files[guardName])
	p.ProofGraphSHA256 = digest(files[graphName])
	p.AuditReceiptSHA256, p.SimplifyReceiptSHA256 = "", ""
	if data, ok := files[auditName]; ok {
		p.AuditReceiptSHA256 = digest(data)
	}
	if data, ok := files[simplifyName]; ok {
		p.SimplifyReceiptSHA256 = digest(data)
	}
	for name, field := range map[string]*string{
		falsifyName: &p.FalsifyLogSHA256, obstructionsName: &p.ObstructionsSHA256,
		"citations_trace.json": &p.CitationsTraceSHA256, "BARRIER_REPORT.md": &p.BarrierReportSHA256,
	} {
		raw, err := m.stage.ReadFile(name, maxArtifact)
		if errors.Is(err, fs.ErrNotExist) && oneOf(name, "citations_trace.json", "BARRIER_REPORT.md") {
			*field = ""
			continue
		}
		if err != nil {
			return err
		}
		switch name {
		case falsifyName, obstructionsName:
			if err := checkEvidence(name, raw); err != nil {
				return err
			}
		case "citations_trace.json":
			if err := Decode(raw, &CitationsTrace{}); err != nil {
				return err
			}
		case "BARRIER_REPORT.md":
			if len(bytes.TrimSpace(raw)) == 0 {
				return ErrInvalid
			}
		}
		*field = digest(raw)
	}
	_, indexHash, err := verifiedIndex(m.stage, p.ChallengeSHA256)
	if err != nil {
		return err
	}
	p.LemmaVaultIndexSHA256 = indexHash
	var guard generationGuard
	if err := files.checkGeneration(*p, &guard); err != nil {
		return err
	}
	if p.Stage4Mode == "imported_verified" {
		if err := p.checkImport(policy, entries[0]); err != nil {
			return err
		}
	}
	return m.stage.bindPortfolio(p, policy, guard.WavesCompleted, entries)
}

// ImportBinding is stored in the signed import_event. The source envelope is
// carried verbatim so replay never resolves a run-provided path or trusts an
// unauthenticated list of inherited models. Older imports committed only hashes.
type ImportBinding struct {
	SourceRunID            string `json:"source_run_id"`
	SourceProvenanceSHA256 string `json:"source_provenance_sha256"`
	SourceAuditSHA256      string `json:"source_audit_sha256"`
	BaselineAuditSHA256    string `json:"baseline_audit_sha256"`
	SourceProvenanceJSON   string `json:"source_provenance_json,omitzero"`
}

func (p ProofProvenance) SourceOpenProverModels() []OpenProverAttribution {
	if p.Stage4Mode == "imported_verified" {
		return p.InheritedOpenProverModels
	}
	return p.OpenProverModels
}

func (p ProofProvenance) checkImport(policy novelty.Policy, first RunLedgerEntry) error {
	if first.Event != "import_event" {
		return fmt.Errorf("%w: missing import commitment", ErrInvalid)
	}
	var b ImportBinding
	if first.Role != "" && novelty.Decode([]byte(first.Role), &b) != nil {
		return fmt.Errorf("%w: malformed import commitment", ErrInvalid)
	}
	if b.SourceProvenanceJSON == "" {
		if len(p.InheritedOpenProverModels) != 0 {
			return fmt.Errorf("%w: unauthenticated inherited compute", ErrInvalid)
		}
		return nil
	}
	var env ProofEnvelope
	raw := []byte(b.SourceProvenanceJSON)
	if digest(raw) != b.SourceProvenanceSHA256 || Decode(raw, &env) != nil || env.Verify(policy) != nil {
		return fmt.Errorf("%w: invalid source proof", ErrInvalid)
	}
	source := env.Provenance
	families := slices.Clone(source.ContributingFamilies)
	slices.Sort(families)
	if source.SchemaVersion != ProofProvenanceSchema || !source.Authoritative || source.Status != "proved" || source.RunID != b.SourceRunID ||
		source.ChallengeSHA256 != p.ChallengeSHA256 || source.AuditReceiptSHA256 != b.SourceAuditSHA256 || !slices.Equal(families, p.ContributingFamilies) ||
		!reflect.DeepEqual(source.SourceOpenProverModels(), p.InheritedOpenProverModels) {
		return fmt.Errorf("%w: changed imported contribution", ErrInvalid)
	}
	return nil
}

// consume removes exactly one authenticated commitment. Any leftover event or
// second claimant is a mismatch, including unsuccessful inference attempts.
type artifactLedger map[string]RunLedgerEntry

func (a artifactLedger) consume(hash, event, tab string, epoch int) (RunLedgerEntry, error) {
	e, ok := a[hash]
	if !ok || e.ArtifactSHA256 != hash || e.Event != event || e.ControllerTabID != tab || e.Epoch != epoch {
		return e, fmt.Errorf("%w: unmatched %s", ErrInvalid, event)
	}
	delete(a, hash)
	return e, nil
}

// All directory traversal is relative to pinned descriptors. In particular a
// symlink, subdirectory, temporary file or alias cannot disappear from a glob.
func (d *PinnedDir) visitJSON(name string, visit func(string, []byte) error) error {
	dir, err := d.subdir(name, false)
	if errors.Is(err, fs.ErrNotExist) {
		return nil
	}
	if err != nil {
		return err
	}
	defer dir.Close()
	entries, err := dir.dir.ReadDir(-1)
	if err != nil {
		return err
	}
	remaining := int64(maxArtifact)
	for _, ent := range entries {
		if !ent.Type().IsRegular() || !strings.HasSuffix(ent.Name(), ".json") {
			return fmt.Errorf("%w: unexpected %s entry", ErrInvalid, name)
		}
		raw, err := dir.ReadFile(ent.Name(), remaining)
		if err != nil {
			return err
		}
		remaining -= int64(len(raw))
		if err := visit(ent.Name(), raw); err != nil {
			return err
		}
	}
	return dir.Verify()
}

func (d *PinnedDir) bindPortfolio(p *ProofProvenance, policy novelty.Policy, waves int, entries []RunLedgerEntry) error {
	if p.SchemaVersion != ProofProvenanceSchema || p.Stage4Mode != "blueprint_portfolio" {
		for _, name := range []string{criticDir, leafAuditDir, egressName} {
			if _, err := d.root.Lstat(name); !errors.Is(err, fs.ErrNotExist) {
				return fmt.Errorf("%w: unexpected %s", ErrInvalid, name)
			}
		}
		if p.SchemaVersion == ProofProvenanceSchema {
			return d.checkCommittedPlan(nil, nil, nil, nil, waves, false, p.Status)
		}
		return d.Verify()
	}
	ledger := artifactLedger{}
	for _, entry := range entries {
		if entry.ArtifactSHA256 != "" {
			ledger[entry.ArtifactSHA256] = entry
		}
	}
	if err := d.bindReviews(p, policy, waves, ledger); err != nil {
		return err
	}
	if err := d.bindEgress(p, waves, ledger); err != nil {
		return err
	}
	if len(ledger) != 0 {
		return fmt.Errorf("%w: ledger commitment without artifact", ErrInvalid)
	}
	return nil
}

func (d *PinnedDir) bindReviews(p *ProofProvenance, policy novelty.Policy, waves int, ledger artifactLedger) error {
	manifest := map[string]string{}
	reviews := map[string]CriticReviewRecord{}
	err := d.visitJSON(criticDir, func(name string, raw []byte) error {
		var r CriticReviewRecord
		if Decode(raw, &r) != nil || r.Verify(policy, p.ContributingFamilies) != nil || r.RunID != p.RunID || r.WaveEpoch > waves ||
			name != fmt.Sprintf("%d_%s_r%d.json", r.WaveEpoch, r.LineageID, r.Revision) {
			return fmt.Errorf("%w: critic review %s", ErrInvalid, name)
		}
		h := digest(raw)
		e, err := ledger.consume(h, "critic_reviewed", r.ControllerTabID, r.WaveEpoch)
		if err != nil || e.Role != r.LedgerRole() || e.Family != r.CriticFamily {
			return fmt.Errorf("%w: critic ledger binding", ErrInvalid)
		}
		manifest[proofDir+"/"+criticDir+"/"+name] = h
		reviews[h] = r
		return nil
	})
	if err != nil {
		return err
	}
	maxEpoch := map[string]int{}
	prevEpoch := map[string]int{}
	nextBranch := map[string]string{}
	p.CriticReviewsSHA256 = ""
	if len(manifest) != 0 {
		for _, r := range reviews {
			maxEpoch[r.LineageID] = max(maxEpoch[r.LineageID], r.WaveEpoch)
			if r.WaveEpoch < waves {
				prevEpoch[r.LineageID] = max(prevEpoch[r.LineageID], r.WaveEpoch)
			}
			if r.WaveEpoch == waves {
				if prior, ok := nextBranch[r.LineageID]; ok && prior != r.BranchID {
					nextBranch[r.LineageID] = ""
				} else {
					nextBranch[r.LineageID] = r.BranchID
				}
			}
			if r.Revision == 1 && manifest[fmt.Sprintf("%s/%s/%d_%s_r0.json", proofDir, criticDir, r.WaveEpoch, r.LineageID)] == "" {
				return fmt.Errorf("%w: missing initial critic revision", ErrInvalid)
			}
		}
		p.CriticReviewsSHA256 = canonicalDigest(manifest)
	}
	// A crash can occur between review publication and commitPlan. A
	// completed reviewed run, however, cannot shed its entire snapshot.
	required := len(reviews) > 0 && p.Status != "interrupted"
	return d.checkCommittedPlan(reviews, maxEpoch, prevEpoch, nextBranch, waves, required, p.Status)
}

func (d *PinnedDir) checkCommittedPlan(reviews map[string]CriticReviewRecord, maxEpoch, prevEpoch map[string]int, nextBranch map[string]string, waves int, required bool, status string) error {
	raw, err := d.ReadFile(planName, maxArtifact)
	if !required && errors.Is(err, fs.ErrNotExist) {
		return nil
	}
	if err != nil {
		return err
	}
	var plan BlueprintPlan
	if err := Decode(raw, &plan); err != nil {
		return err
	}
	seen := map[string]bool{}
	for _, b := range plan.Branches {
		if b.BranchID == "fast_pass" {
			continue
		}
		r, ok := reviews[b.reviewDigest()]
		if !ok || seen[b.LineageID] || r.LineageID != b.LineageID || !b.matchesReview(r, maxEpoch, prevEpoch, nextBranch, waves, status) {
			return fmt.Errorf("%w: unbound blueprint branch %s", ErrInvalid, b.BranchID)
		}
		seen[b.LineageID] = true
	}
	if required && len(seen) == 0 {
		return fmt.Errorf("%w: missing reviewed portfolio", ErrInvalid)
	}
	return nil
}

func (b BlueprintBranch) matchesReview(r CriticReviewRecord, maxEpoch, prevEpoch map[string]int, nextBranch map[string]string, waves int, status string) bool {
	initialOK := oneOf(r.Verdict, "PASS", "INCONCLUSIVE_FALLBACK")
	// A stopped run may have reserved another wave without reviewing this
	// lineage yet. A proved run must derive replacements in its final wave.
	current := r.WaveEpoch == maxEpoch[b.LineageID] && (status != "proved" || r.WaveEpoch == waves)
	if status == "interrupted" {
		// Recovery accepts the immediately preceding committed wave only when
		// the newest wave's review was published for this branch before its
		// commitPlan crashed.
		current = r.WaveEpoch == maxEpoch[b.LineageID] ||
			(maxEpoch[b.LineageID] == waves && prevEpoch[b.LineageID] > 0 && r.WaveEpoch == prevEpoch[b.LineageID] && nextBranch[b.LineageID] == b.BranchID)
	}
	switch {
	case b.CriticReviewSHA256 != "":
		return r.BranchID == b.BranchID && r.BlueprintSHA256 == b.CanonicalDigest() && (r.Revision == 1 || initialOK)
	case b.ExhaustedPriorCriticSHA256 != "":
		return current && r.Revision == 1
	case b.SplitParentCriticSHA256 != "":
		// The parent may itself be an exhausted replacement, so its last
		// reviewed branch ID need not equal the derived child's branch ID.
		return current && (r.Revision == 1 || (r.BranchID == b.BranchID && initialOK))
	}
	return false
}

type sessionEvidence struct {
	first   ColabEgressRecord
	settled bool
}

type modelEvidence struct {
	calls  int
	paid   int64
	leaves map[string]VerifiedLeafBinding
}

type egressReplay struct {
	ledger      artifactLedger
	receipts    map[string]LeafAuditReceipt
	sessions    map[string]*sessionEvidence
	last        map[string]ColabEgressRecord
	models      map[proverTuple]*modelEvidence
	interrupted bool
}

func (d *PinnedDir) bindEgress(p *ProofProvenance, waves int, ledger artifactLedger) error {
	state := egressReplay{ledger: ledger, interrupted: p.Status == "interrupted", receipts: map[string]LeafAuditReceipt{},
		sessions: map[string]*sessionEvidence{}, last: map[string]ColabEgressRecord{}, models: map[proverTuple]*modelEvidence{}}
	if err := d.visitJSON(leafAuditDir, state.readReceipt); err != nil {
		return err
	}
	f, err := lockFile(d, egressName, os.O_RDONLY, syscall.LOCK_SH)
	if errors.Is(err, fs.ErrNotExist) {
		if _, err := d.root.Lstat(leafAuditDir); !errors.Is(err, fs.ErrNotExist) {
			return fmt.Errorf("%w: %s without %s", ErrInvalid, leafAuditDir, egressName)
		}
		p.ColabEgressSHA256 = ""
		return state.checkTotals(p.OpenProverModels)
	}
	if err != nil {
		return err
	}
	defer f.Close()
	raw, err := d.readOpen(f, egressName, maxArtifact)
	if err != nil || len(raw) == 0 {
		return fmt.Errorf("%w: empty or unreadable Colab log", ErrInvalid)
	}
	p.ColabEgressSHA256 = digest(raw)
	for len(raw) > 0 {
		line, rest, ok := bytes.Cut(raw, []byte{'\n'})
		var rec ColabEgressRecord
		if !ok || Decode(line, &rec) != nil || rec.RunID != p.RunID || rec.Epoch > waves {
			return fmt.Errorf("%w: invalid Colab log entry", ErrInvalid)
		}
		if err := state.apply(rec); err != nil {
			return err
		}
		raw = rest
	}
	return state.checkTotals(p.OpenProverModels)
}

func (s *egressReplay) readReceipt(name string, raw []byte) error {
	var receipt LeafAuditReceipt
	h := digest(raw)
	if name != h+".json" || Decode(raw, &receipt) != nil || canonicalDigest(receipt) != h {
		return fmt.Errorf("%w: leaf receipt identity", ErrInvalid)
	}
	s.receipts[h] = receipt
	return nil
}

func (s *egressReplay) apply(r ColabEgressRecord) error {
	session := s.sessions[r.SessionName]
	if session == nil {
		session = &sessionEvidence{first: r}
		s.sessions[r.SessionName] = session
	}
	first := session.first
	if r.Epoch != first.Epoch || r.tuple() != first.tuple() || r.AuthorizationSource != first.AuthorizationSource || r.GPUCascadeReason != first.GPUCascadeReason {
		return fmt.Errorf("%w: Colab session identity drift", ErrInvalid)
	}
	// Recovery can confirm teardown before recording an interrupted intent,
	// but cannot launch new inference or publish a winner after settlement.
	if session.settled && r.Phase != "interrupted" {
		return fmt.Errorf("%w: already settled session", ErrInvalid)
	}
	model := s.models[r.tuple()]
	if model == nil {
		model = &modelEvidence{leaves: map[string]VerifiedLeafBinding{}}
		s.models[r.tuple()] = model
	}
	if r.Phase == "session_settled" {
		if first.Phase == "session_settled" && (!s.interrupted || r.SessionCUMilli <= 0) || model.paid > math.MaxInt64-r.SessionCUMilli {
			return fmt.Errorf("%w: invalid pre-inference settlement or billing overflow", ErrInvalid)
		}
		session.settled = true
		model.paid += r.SessionCUMilli
		_, err := s.ledger.consume(r.EgressEventSHA256, "colab_session_settled", r.SessionName, r.Epoch)
		return err
	}
	return s.inference(r, model)
}

func (r ColabEgressRecord) sameLeaf(prev ColabEgressRecord) bool {
	return r.SessionName == prev.SessionName && r.BranchID == prev.BranchID && r.NodeID == prev.NodeID &&
		r.NodeRevision == prev.NodeRevision && r.LeafDecl == prev.LeafDecl && r.GoalSHA256 == prev.GoalSHA256
}

func (s *egressReplay) inference(r ColabEgressRecord, model *modelEvidence) error {
	prev, found := s.last[r.CallID]
	if found && !r.sameLeaf(prev) {
		return fmt.Errorf("%w: reused Colab call ID", ErrInvalid)
	}
	s.last[r.CallID] = r
	if r.Phase == "intent" {
		if !found && r.Round != 0 || found && (prev.Phase != "complete" || prev.CandidatesVerified != 0 || r.Round != prev.Round+1) {
			return fmt.Errorf("%w: noncontiguous Colab round", ErrInvalid)
		}
		model.calls++
		return nil
	}
	if prev.Phase != "intent" || r.Round != prev.Round || r.PromptSHA256 != prev.PromptSHA256 || r.WorkerScriptSHA256 != prev.WorkerScriptSHA256 {
		return fmt.Errorf("%w: unmatched Colab intent", ErrInvalid)
	}
	if r.Phase == "interrupted" {
		if !s.interrupted {
			return fmt.Errorf("%w: interruption in completed run", ErrInvalid)
		}
		return s.consumeReceipt(r.OrphanReceiptSHA256, r, model)
	}
	if _, err := s.ledger.consume(r.EgressEventSHA256, "open_prover_attempt", r.SessionName, r.Epoch); err != nil {
		return err
	}
	return s.consumeReceipt(r.LocalAuditReceiptSHA256, r, model)
}

func (s *egressReplay) consumeReceipt(hash string, r ColabEgressRecord, model *modelEvidence) error {
	if hash == "" {
		return nil
	}
	a, ok := s.receipts[hash]
	if !ok || a.RunID != r.RunID || a.CallID != r.CallID || a.Round != r.Round || a.BranchID != r.BranchID ||
		a.NodeID != r.NodeID || a.NodeRevision != r.NodeRevision || a.LeafDecl != r.LeafDecl || a.GoalSHA256 != r.GoalSHA256 ||
		a.ModelRepo != r.ModelRepo || a.ModelRevisionSHA != r.ModelRevisionSHA || a.GPU != r.GPU || a.EffectiveDtype != r.EffectiveDtype {
		return fmt.Errorf("%w: mismatched leaf audit", ErrInvalid)
	}
	delete(s.receipts, hash)
	if r.Phase == "complete" {
		if r.SelectedCandidateIndex == nil || a.CandidateIndex != *r.SelectedCandidateIndex {
			return fmt.Errorf("%w: mismatched selected candidate", ErrInvalid)
		}
		model.leaves[r.EgressEventSHA256] = a.Binding(r.EgressEventSHA256)
	}
	return nil
}

func (s *egressReplay) checkTotals(models []OpenProverAttribution) error {
	if len(s.receipts) != 0 || len(models) != len(s.models) {
		return fmt.Errorf("%w: unaccounted leaf audit or model", ErrInvalid)
	}
	for _, session := range s.sessions {
		if !session.settled {
			return fmt.Errorf("%w: unsettled Colab session", ErrInvalid)
		}
	}
	for _, last := range s.last {
		if last.Phase == "intent" {
			return fmt.Errorf("%w: dangling intent", ErrInvalid)
		}
	}
	for _, a := range models {
		m := s.models[a.tuple()]
		if m == nil || m.calls != a.Calls || m.paid != a.CumulativeCUMilli || len(m.leaves) != len(a.VerifiedLeafBindings) {
			return fmt.Errorf("%w: wrong Colab attribution", ErrInvalid)
		}
		for _, b := range a.VerifiedLeafBindings {
			if expected, ok := m.leaves[b.EgressEventSHA256]; !ok || b != expected {
				return fmt.Errorf("%w: leaf binding mismatch", ErrInvalid)
			}
			delete(m.leaves, b.EgressEventSHA256)
		}
		delete(s.models, a.tuple())
	}
	return nil
}

func (m *RunMutation) seal(auth Authority, p ProofProvenance, files generationFiles) error {
	entries, err := readLedger(m.stage, auth.Policy, p.RunID)
	if err != nil {
		return err
	}
	p.LedgerHeadSeq = uint64(len(entries))
	p.LedgerHeadSHA256 = entries[len(entries)-1].Digest()
	if err = p.checkHead(entries); err != nil {
		return err
	}
	if err = m.bindArtifacts(&p, files, auth.Policy, entries); err != nil {
		return err
	}
	if err = p.Validate(); err != nil {
		return err
	}
	sig, err := novelty.SignV3(auth.TrustDir, auth.Policy, novelty.V4ProofMeta, p)
	if err != nil {
		return err
	}
	files[provenanceName], err = novelty.Canonical(ProofEnvelope{p, sig})
	return err
}

func (m *RunMutation) verifyFiles(policy novelty.Policy, files generationFiles) (ProofProvenance, error) {
	var env ProofEnvelope
	if err := Decode(files[provenanceName], &env); err != nil {
		return ProofProvenance{}, err
	}
	if err := env.Verify(policy); err != nil {
		return ProofProvenance{}, err
	}
	p := env.Provenance
	entries, err := readLedger(m.stage, policy, p.RunID)
	if err != nil {
		return ProofProvenance{}, err
	}
	if err = p.checkHead(entries); err != nil {
		return ProofProvenance{}, err
	}
	if err = m.bindArtifacts(&p, files, policy, entries); err != nil {
		return ProofProvenance{}, err
	}
	if !reflect.DeepEqual(env.Provenance, p) {
		return ProofProvenance{}, fmt.Errorf("%w: changed bound artifact", ErrInvalid)
	}
	return p, nil
}

// VerifyProvenance checks the signature, all bound files and the full ledger.
// A non-authoritative fixture remains non-authoritative: callers must check
// Authoritative and their required status before granting live admission.
func (m *RunMutation) VerifyProvenance(policy novelty.Policy) (ProofProvenance, error) {
	if err := m.check(false); err != nil {
		return ProofProvenance{}, err
	}
	files, _, err := m.liveFiles()
	if err != nil {
		return ProofProvenance{}, err
	}
	return m.verifyFiles(policy, files)
}

func VerifyProvenance(runRoot string, policy novelty.Policy) (ProofProvenance, error) {
	m, err := AcquireRunMutationShared(runRoot)
	if err != nil {
		return ProofProvenance{}, err
	}
	defer m.Close()
	return m.VerifyProvenance(policy)
}

// SealStoppedRun is for terminal pre-proof states only. Proved generations
// must pass through CommitGeneration, including on their first promotion.
func (m *RunMutation) SealStoppedRun(auth Authority, p ProofProvenance) error {
	if err := m.check(true); err != nil {
		return err
	}
	if p.Status == "proved" {
		return ErrInvalid
	}
	files, hasSolution, err := m.liveFiles()
	if err != nil {
		return err
	}
	if hasSolution || files[provenanceName] != nil {
		return ErrInvalid
	}
	if err = m.seal(auth, p, files); err != nil {
		return err
	}
	return m.stage.WriteAtomic(provenanceName, files[provenanceName])
}

func (m *RunMutation) validateTransition(auth Authority, prev, next generationFiles, hadSolution bool, p ProofProvenance) error {
	if p.Status != "proved" {
		return ErrInvalid
	}
	if hadSolution {
		old, err := m.verifyFiles(auth.Policy, prev)
		if err != nil {
			return err
		}
		if old.Status != "proved" || p.RunID != old.RunID || p.ChallengeSHA256 != old.ChallengeSHA256 || p.ProverFamily != old.ProverFamily || p.Authoritative != old.Authoritative || p.Stage4Mode != old.Stage4Mode {
			return fmt.Errorf("%w: proof identity drift", ErrInvalid)
		}
		if p.SchemaVersion != old.SchemaVersion || p.StrategistFamily != old.StrategistFamily || !slices.Equal(p.ContributingFamilies, old.ContributingFamilies) ||
			p.CriticReviewsSHA256 != old.CriticReviewsSHA256 || p.ColabEgressSHA256 != old.ColabEgressSHA256 ||
			!reflect.DeepEqual(p.OpenProverModels, old.OpenProverModels) || !reflect.DeepEqual(p.InheritedOpenProverModels, old.InheritedOpenProverModels) {
			return fmt.Errorf("%w: immutable contribution or compute drift", ErrInvalid)
		}
	} else if prev[provenanceName] != nil {
		return fmt.Errorf("%w: existing terminal run", ErrInvalid)
	}
	var before, after ProofGraph
	if prev[graphName] != nil && (Decode(prev[graphName], &before) != nil || Decode(next[graphName], &after) != nil || after.GraphVersion <= before.GraphVersion) {
		return fmt.Errorf("%w: graph version did not increase", ErrInvalid)
	}
	return m.seal(auth, p, next)
}

func (files generationFiles) writeSnapshot(d *PinnedDir, manifestName string, includeSolution bool) (string, error) {
	for _, name := range slices.Sorted(maps.Keys(files)) {
		if !includeSolution && solutionFile(name) {
			continue
		}
		if err := d.WriteAtomic(name, files[name]); err != nil {
			return "", err
		}
	}
	raw, err := novelty.Canonical(files.manifest())
	if err != nil {
		return "", err
	}
	return digest(raw), d.WriteAtomic(manifestName, raw)
}
