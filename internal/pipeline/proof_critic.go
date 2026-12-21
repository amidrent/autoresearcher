package pipeline

import (
	"bytes"
	"context"
	"encoding/json/jsontext"
	json "encoding/json/v2"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"slices"
	"strings"
	"syscall"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
)

const (
	criticReviewDir        = proofDir + "/critic_reviews"
	candidateBlueprintPath = proofDir + "/candidate_blueprint.json"
	criticTask             = `You are the isolated read-only pre-Lean Proof Critic. Review 04_proof/candidate_blueprint.json against the exact Challenge target, the proof graph and available evidence. Check for logic gaps, missing assumptions, circular reasoning, dependency defects, condition defects and Lean feasibility. Return only this closed structured_json object with no extra keys: {"verdict":"PASS","findings":[]}. Use verdict PASS, REVISE_SKETCH, CONDITION_DEFECT or INCONCLUSIVE_FALLBACK. Findings entries are {"category":"logic_gap","severity":"major","node_id":"...","detail":"..."} with category in logic_gap, condition_defect, missing_assumption, circular_reasoning, dependency_gap, lean_feasibility and severity in minor, major, critical. REVISE_SKETCH and CONDITION_DEFECT require at least one finding; INCONCLUSIVE_FALLBACK requires no findings.`
)

var errCriticTransactionInterrupted = errors.New("critic transaction interrupted")

type criticReviewOutcome struct {
	branch    proof.BlueprintBranch
	revision  int
	verdict   string
	findings  []proof.CriticFinding
	tabID     string
	published *bool
}

type criticReviewState struct {
	hasR0, hasR1 bool
	r0, r1       proof.CriticReviewRecord
	r0SHA, r1SHA string
}

func criticReviewPath(wave int, lineage string, rev int) string {
	return fmt.Sprintf("%s/%d_%s_r%d.json", criticReviewDir, wave, lineage, rev)
}

func criticModelForFamily(family string) (string, error) {
	switch family {
	case "openai":
		return "gpt-6.3-astra", nil
	case "google":
		return "gemini-4-neon", nil
	case "deepseek":
		return "deepseek-v4.1-flash", nil
	default:
		return "", fmt.Errorf("%w: unknown critic family", proof.ErrInvalid)
	}
}

func parseCriticOutput(raw []byte) (string, []proof.CriticFinding, error) {
	var fields map[string]jsontext.Value
	if len(raw) == 0 || json.Unmarshal(raw, &fields, jsontext.AllowDuplicateNames(false)) != nil || fields == nil {
		return "", nil, proof.ErrInvalid
	}
	for key := range fields {
		if !slices.Contains([]string{"schema_version", "verdict", "findings"}, key) {
			return "", nil, proof.ErrInvalid
		}
	}
	if sv, ok := fields["schema_version"]; ok {
		if bytes.Equal(bytes.TrimSpace(sv), []byte("null")) {
			return "", nil, proof.ErrInvalid
		}
		var value string
		if json.Unmarshal(sv, &value) != nil || value != proof.CriticReviewSchema {
			return "", nil, proof.ErrInvalid
		}
	}
	verdictRaw, ok := fields["verdict"]
	if !ok || bytes.Equal(bytes.TrimSpace(verdictRaw), []byte("null")) {
		return "", nil, proof.ErrInvalid
	}
	var verdict string
	if json.Unmarshal(verdictRaw, &verdict) != nil || !slices.Contains([]string{"PASS", "REVISE_SKETCH", "CONDITION_DEFECT", "INCONCLUSIVE_FALLBACK"}, verdict) {
		return "", nil, proof.ErrInvalid
	}
	findings := []proof.CriticFinding{}
	if rawFindings, ok := fields["findings"]; ok {
		if bytes.Equal(bytes.TrimSpace(rawFindings), []byte("null")) ||
			json.Unmarshal(rawFindings, &findings, json.RejectUnknownMembers(true), jsontext.AllowDuplicateNames(false)) != nil {
			return "", nil, proof.ErrInvalid
		}
	}
	if findings == nil {
		findings = []proof.CriticFinding{}
	}
	if len(findings) > 16 {
		return "", nil, proof.ErrInvalid
	}
	for _, finding := range findings {
		if finding.Validate() != nil {
			return "", nil, proof.ErrInvalid
		}
	}
	if slices.Contains([]string{"REVISE_SKETCH", "CONDITION_DEFECT"}, verdict) && len(findings) == 0 {
		return "", nil, proof.ErrInvalid
	}
	if verdict == "INCONCLUSIVE_FALLBACK" && len(findings) != 0 {
		return "", nil, proof.ErrInvalid
	}
	return verdict, findings, nil
}

// criticProjection returns the canonical candidate branch with every
// controller-owned review binding cleared. Its bytes hash to CanonicalDigest.
func criticProjection(b proof.BlueprintBranch) []byte {
	b.CriticReviewSHA256, b.ExhaustedPriorCriticSHA256, b.SplitParentCriticSHA256 = "", "", ""
	b.LineageExhausted = false
	raw, err := novelty.Canonical(b)
	if err != nil || digest(raw) != b.CanonicalDigest() {
		return nil
	}
	return raw
}

func (e *proofEngine) loadCriticReview(wave int, lineage string, rev int) (proof.CriticReviewRecord, string, bool, error) {
	path := criticReviewPath(wave, lineage, rev)
	raw, err := e.pin.ReadFile(path, maxSource)
	if errors.Is(err, fs.ErrNotExist) {
		return proof.CriticReviewRecord{}, "", false, nil
	}
	if err != nil {
		return proof.CriticReviewRecord{}, "", false, err
	}
	var record proof.CriticReviewRecord
	if proof.Decode(raw, &record) != nil || record.RunID != e.problem.RunID || record.WaveEpoch != wave ||
		record.LineageID != lineage || record.Revision != rev || record.CriticFamily != e.problem.ProverFamily ||
		record.Verify(e.policy, e.families) != nil {
		return proof.CriticReviewRecord{}, "", false, fmt.Errorf("%w: invalid critic review %s", proof.ErrInvalid, path)
	}
	return record, digest(raw), true, nil
}

// verifyCriticReviewDir rejects an absent or symlinked critic review tree.
func verifyCriticReviewDir(root *os.Root) error {
	err := checkDir(root, criticReviewDir)
	if errors.Is(err, fs.ErrNotExist) {
		return nil
	}
	return err
}

// openCriticReviews pins a real critic_reviews directory and a syncing fd.
func openCriticReviews(root *os.Root) (*os.Root, *os.File, error) {
	if err := checkDir(root, criticReviewDir); err != nil {
		return nil, nil, err
	}
	before, err := root.Lstat(criticReviewDir)
	if err != nil {
		return nil, nil, err
	}
	if !before.IsDir() || before.Mode()&os.ModeSymlink != 0 {
		return nil, nil, errUnsafe
	}
	dir, err := root.OpenRoot(criticReviewDir)
	if err != nil {
		return nil, nil, err
	}
	after, err := dir.Stat(".")
	if err != nil || !os.SameFile(before, after) {
		dir.Close()
		if err != nil {
			return nil, nil, err
		}
		return nil, nil, errUnsafe
	}
	syncFile, err := root.OpenFile(criticReviewDir, os.O_RDONLY|syscall.O_DIRECTORY|syscall.O_NOFOLLOW, 0)
	if err != nil {
		dir.Close()
		return nil, nil, err
	}
	st, err := syncFile.Stat()
	if err != nil || !os.SameFile(before, st) {
		syncFile.Close()
		dir.Close()
		if err != nil {
			return nil, nil, err
		}
		return nil, nil, errUnsafe
	}
	return dir, syncFile, nil
}

func (e *proofEngine) loadCriticState(wave int, lineage string) (criticReviewState, error) {
	var state criticReviewState
	if err := verifyCriticReviewDir(e.root); err != nil {
		return state, err
	}
	var err error
	state.r0, state.r0SHA, state.hasR0, err = e.loadCriticReview(wave, lineage, 0)
	if err != nil {
		return state, err
	}
	state.r1, state.r1SHA, state.hasR1, err = e.loadCriticReview(wave, lineage, 1)
	if err != nil {
		return state, err
	}
	if state.hasR1 && !state.hasR0 {
		return state, fmt.Errorf("%w: critic revision without initial review", proof.ErrInvalid)
	}
	return state, nil
}

func (e *proofEngine) callCritic(ctx context.Context, b proof.BlueprintBranch) (string, []proof.CriticFinding, string, error) {
	candidate := criticProjection(b)
	if len(candidate) == 0 || e.pin.WriteAtomic(candidateBlueprintPath, candidate) != nil {
		return "", nil, "", proof.ErrInvalid
	}
	evidence, err := e.evidence()
	if err != nil {
		return "", nil, "", err
	}
	req := runnerRequest{Role: "critic", Family: e.problem.ProverFamily, Task: criticTask, Evidence: evidence}
	out, callErr := e.callRunnerWithOutcome(ctx, req)
	if !out.Retired {
		if callErr == nil {
			return "", nil, "", fmt.Errorf("%w: critic runner did not retire", proof.ErrInvalid)
		}
		return "", nil, "", fmt.Errorf("critic runner did not retire: %w", callErr)
	}
	if out.TabID == "" {
		return "", nil, "", fmt.Errorf("%w: missing critic controller tab", proof.ErrInvalid)
	}
	if callErr != nil {
		return "INCONCLUSIVE_FALLBACK", []proof.CriticFinding{}, out.TabID, nil
	}
	verdict, findings, parseErr := parseCriticOutput(out.Raw)
	if parseErr != nil {
		return "INCONCLUSIVE_FALLBACK", []proof.CriticFinding{}, out.TabID, nil
	}
	return verdict, findings, out.TabID, nil
}

func (e *proofEngine) publishCriticReview(out criticReviewOutcome) (proof.CriticReviewRecord, string, error) {
	b := out.branch
	findings := out.findings
	if findings == nil {
		findings = []proof.CriticFinding{}
	}
	family := e.problem.ProverFamily
	model, err := criticModelForFamily(family)
	if err != nil {
		return proof.CriticReviewRecord{}, "", err
	}
	record := proof.CriticReviewRecord{
		SchemaVersion: proof.CriticReviewSchema, RunID: e.problem.RunID, WaveEpoch: e.guard.WavesCompleted,
		LineageID: b.LineageID, BranchID: b.BranchID, Revision: out.revision, BlueprintSHA256: b.CanonicalDigest(),
		CriticFamily: family, CriticModel: model, ControllerTabID: out.tabID, Verdict: out.verdict, Findings: findings,
		TimestampUTC: timestamp(),
	}
	if err := record.Validate(); err != nil {
		return proof.CriticReviewRecord{}, "", err
	}
	record.Signature, err = novelty.SignV3(e.auth.TrustDir, e.policy, novelty.V4CriticReview, record)
	if err != nil || record.Verify(e.policy, e.families) != nil {
		return proof.CriticReviewRecord{}, "", fmt.Errorf("%w: critic signature", proof.ErrInvalid)
	}
	raw, err := novelty.Canonical(record)
	if err != nil {
		return proof.CriticReviewRecord{}, "", err
	}
	hash := digest(raw)
	path := criticReviewPath(e.guard.WavesCompleted, b.LineageID, out.revision)
	if err := e.pin.WriteImmutable(path, raw); err != nil {
		return proof.CriticReviewRecord{}, "", err
	}
	if out.published != nil {
		*out.published = true
	}
	if err := e.appendEvent(proof.RunLedgerEntry{
		Event: "critic_reviewed", Family: record.CriticFamily, Epoch: record.WaveEpoch,
		ControllerTabID: record.ControllerTabID, Role: record.LedgerRole(), ArtifactSHA256: hash,
	}); err != nil {
		return proof.CriticReviewRecord{}, "", err
	}
	return record, hash, nil
}

func setDirectCriticBinding(b *proof.BlueprintBranch, sha string) {
	b.CriticReviewSHA256 = sha
	b.LineageExhausted = false
	b.ExhaustedPriorCriticSHA256 = ""
	b.SplitParentCriticSHA256 = ""
}

func setExhaustedCriticBinding(b *proof.BlueprintBranch, sha string) {
	b.CriticReviewSHA256 = ""
	b.LineageExhausted = true
	b.ExhaustedPriorCriticSHA256 = sha
	b.SplitParentCriticSHA256 = ""
}

func setSplitCriticBinding(b *proof.BlueprintBranch, sha string) {
	b.CriticReviewSHA256 = ""
	b.LineageExhausted = false
	b.ExhaustedPriorCriticSHA256 = ""
	b.SplitParentCriticSHA256 = sha
}

func directCriticMatches(b proof.BlueprintBranch, r proof.CriticReviewRecord, sha string) bool {
	return r.BranchID == b.BranchID && r.BlueprintSHA256 == b.CanonicalDigest() &&
		(r.Revision == 1 || slices.Contains([]string{"PASS", "INCONCLUSIVE_FALLBACK"}, r.Verdict)) && sha != ""
}

func splitCriticMatches(b proof.BlueprintBranch, r proof.CriticReviewRecord, sha string) bool {
	return sha != "" && (r.Revision == 1 || r.BranchID == b.BranchID && slices.Contains([]string{"PASS", "INCONCLUSIVE_FALLBACK"}, r.Verdict))
}

func (e *proofEngine) reuseCriticBinding(b *proof.BlueprintBranch, prior proof.BlueprintBranch, state criticReviewState) bool {
	if prior.LineageID != b.LineageID || prior.CanonicalDigest() != b.CanonicalDigest() {
		return false
	}
	if prior.CriticReviewSHA256 != "" {
		for _, item := range []struct {
			ok  bool
			r   proof.CriticReviewRecord
			sha string
		}{{state.hasR0, state.r0, state.r0SHA}, {state.hasR1, state.r1, state.r1SHA}} {
			if item.ok && item.sha == prior.CriticReviewSHA256 && directCriticMatches(*b, item.r, item.sha) {
				setDirectCriticBinding(b, item.sha)
				return true
			}
		}
	}
	if prior.LineageExhausted && prior.ExhaustedPriorCriticSHA256 != "" && state.hasR1 &&
		state.r1SHA == prior.ExhaustedPriorCriticSHA256 && state.r1.Revision == 1 {
		setExhaustedCriticBinding(b, state.r1SHA)
		return true
	}
	if prior.SplitParentCriticSHA256 != "" {
		for _, item := range []struct {
			ok  bool
			r   proof.CriticReviewRecord
			sha string
		}{{state.hasR0, state.r0, state.r0SHA}, {state.hasR1, state.r1, state.r1SHA}} {
			if item.ok && item.sha == prior.SplitParentCriticSHA256 && splitCriticMatches(*b, item.r, item.sha) {
				setSplitCriticBinding(b, item.sha)
				return true
			}
		}
	}
	return false
}

// reviewCandidateBranch applies the exact (wave_epoch, lineage_id) critic
// state machine. It returns true only when the controller must invoke the
// single permitted Strategist revision after an r0 REVISE/CONDITION verdict.
func (e *proofEngine) reviewCandidateBranch(ctx context.Context, b *proof.BlueprintBranch, revisionTried map[string]bool, published *bool) (bool, error) {
	if e.mode != portfolio || e.guard.WavesCompleted < 1 || b.BranchID == fastPass || b.LineageID == "" {
		return false, proof.ErrInvalid
	}
	state, err := e.loadCriticState(e.guard.WavesCompleted, b.LineageID)
	if err != nil {
		return false, err
	}
	if prior := e.schedule.active[b.BranchID]; prior != nil && e.reuseCriticBinding(b, prior.plan, state) {
		return false, nil
	}
	switch {
	case !state.hasR0 && !state.hasR1:
		verdict, findings, tab, err := e.callCritic(ctx, *b)
		if err != nil {
			return false, err
		}
		_, sha, err := e.publishCriticReview(criticReviewOutcome{branch: *b, revision: 0, verdict: verdict, findings: findings, tabID: tab, published: published})
		if err != nil {
			return false, err
		}
		if slices.Contains([]string{"REVISE_SKETCH", "CONDITION_DEFECT"}, verdict) {
			b.CriticReviewSHA256, b.LineageExhausted, b.ExhaustedPriorCriticSHA256, b.SplitParentCriticSHA256 = "", false, "", ""
			return true, nil
		}
		setDirectCriticBinding(b, sha)
		return false, nil
	case state.hasR0 && !state.hasR1:
		if state.r0.BranchID == b.BranchID && state.r0.BlueprintSHA256 == b.CanonicalDigest() {
			if slices.Contains([]string{"PASS", "INCONCLUSIVE_FALLBACK"}, state.r0.Verdict) {
				setDirectCriticBinding(b, state.r0SHA)
				return false, nil
			}
			if slices.Contains([]string{"REVISE_SKETCH", "CONDITION_DEFECT"}, state.r0.Verdict) && !revisionTried[b.LineageID] {
				b.CriticReviewSHA256, b.LineageExhausted, b.ExhaustedPriorCriticSHA256, b.SplitParentCriticSHA256 = "", false, "", ""
				return true, nil
			}
		}
		verdict, findings, tab, err := e.callCritic(ctx, *b)
		if err != nil {
			return false, err
		}
		_, sha, err := e.publishCriticReview(criticReviewOutcome{branch: *b, revision: 1, verdict: verdict, findings: findings, tabID: tab, published: published})
		if err != nil {
			return false, err
		}
		setDirectCriticBinding(b, sha)
		return false, nil
	case state.hasR1:
		if directCriticMatches(*b, state.r1, state.r1SHA) {
			setDirectCriticBinding(b, state.r1SHA)
			return false, nil
		}
		setExhaustedCriticBinding(b, state.r1SHA)
		return false, nil
	default:
		return false, proof.ErrInvalid
	}
}

func planHasCriticBranch(p proof.BlueprintPlan, branchID string) bool {
	for _, b := range p.Branches {
		if b.BranchID == branchID {
			return true
		}
	}
	return false
}

func (e *proofEngine) askStrategistRevision(ctx context.Context, mode string, b proof.BlueprintBranch, reviewRel string) (proof.BlueprintPlan, error) {
	note := fmt.Sprintf("The pre-Lean Proof Critic reviewed branch %s (lineage %s) and requested a revision in %s. Return the complete closed ar.blueprint_plan.v1 object for mode %s, preserving the branch identity and addressing the critic findings.", b.BranchID, b.LineageID, reviewRel, mode)
	return e.askStrategistNote(ctx, mode, nil, note)
}

func mergeDispositions(dst, src []proof.QueryDisposition) []proof.QueryDisposition {
	if dst == nil {
		dst = []proof.QueryDisposition{}
	}
	seen := make(map[string]bool, len(dst))
	for _, q := range dst {
		seen[q.QueryID] = true
	}
	for _, q := range src {
		if seen[q.QueryID] {
			continue
		}
		seen[q.QueryID] = true
		dst = append(dst, q)
	}
	return dst
}

func wrapCriticInterrupted(published *bool, err error) error {
	if published != nil && *published {
		return fmt.Errorf("%w: interrupted after critic review publication (%v)", errCriticTransactionInterrupted, err)
	}
	return err
}

func (e *proofEngine) criticReviewPlan(ctx context.Context, p proof.BlueprintPlan, mode string, published *bool) (out proof.BlueprintPlan, err error) {
	if e.mode != portfolio {
		return p, nil
	}
	if err := ctx.Err(); err != nil {
		return p, wrapCriticInterrupted(published, err)
	}
	if published == nil {
		published = new(bool)
	}
	defer func() {
		if err != nil && !errors.Is(err, errCriticTransactionInterrupted) {
			err = wrapCriticInterrupted(published, err)
		}
	}()
	revisionTried := map[string]bool{}
	dispositions := mergeDispositions(nil, p.QueryDispositions)
	for range 8 {
		plans, _, err := e.previewPlan(p, nil)
		if err != nil {
			return p, err
		}
		p.Branches = plans
		if err := e.schedule.assignLineages(p.Branches); err != nil {
			return p, err
		}
		revised := false
		for i := range p.Branches {
			needRevision, err := e.reviewCandidateBranch(ctx, &p.Branches[i], revisionTried, published)
			if err != nil {
				return p, err
			}
			if !needRevision {
				continue
			}
			b := p.Branches[i]
			revisionTried[b.LineageID] = true
			reviewRel := criticReviewPath(e.guard.WavesCompleted, b.LineageID, 0)
			next, err := e.askStrategistRevision(ctx, mode, b, reviewRel)
			if err != nil {
				return p, err
			}
			if !planHasCriticBranch(next, b.BranchID) {
				return p, fmt.Errorf("%w: critic revision dropped candidate branch", proof.ErrInvalid)
			}
			dispositions = mergeDispositions(dispositions, next.QueryDispositions)
			p = next
			p.QueryDispositions = dispositions
			revised = true
			break
		}
		if revised {
			continue
		}
		p.QueryDispositions = dispositions
		if err := p.Validate(); err != nil {
			return p, err
		}
		if err := ctx.Err(); err != nil {
			return p, wrapCriticInterrupted(published, err)
		}
		return p, nil
	}
	return p, fmt.Errorf("%w: critic revision loop", proof.ErrInvalid)
}

func (e *proofEngine) deriveSplitCriticBinding(plans []proof.BlueprintBranch, branchID string, prior proof.BlueprintBranch) error {
	parent := prior.CriticReviewSHA256
	if parent == "" {
		parent = prior.ExhaustedPriorCriticSHA256
	}
	if parent == "" {
		parent = prior.SplitParentCriticSHA256
	}
	if parent == "" || len(parent) != 64 || strings.Trim(parent, "0123456789abcdef") != "" || prior.LineageID == "" {
		return fmt.Errorf("%w: split requires a reviewed parent binding", proof.ErrInvalid)
	}
	for i := range plans {
		if plans[i].BranchID != branchID {
			continue
		}
		plans[i].LineageID = prior.LineageID
		plans[i].CriticReviewSHA256 = ""
		plans[i].LineageExhausted = false
		plans[i].ExhaustedPriorCriticSHA256 = ""
		plans[i].SplitParentCriticSHA256 = parent
		return nil
	}
	return fmt.Errorf("%w: missing split branch", proof.ErrInvalid)
}

// reconcileOrphanCriticReviews idempotently appends critic_reviewed ledger
// entries for signed critic review files published before a crash. It never
// launches model compute and never rewrites or deletes an existing review.
func (e *proofEngine) reconcileOrphanCriticReviews() error {
	entries, err := proof.VerifyRunLedger(e.root.Name(), e.policy, e.problem.RunID)
	if err != nil {
		return err
	}
	dir, syncFile, err := openCriticReviews(e.root)
	if errors.Is(err, fs.ErrNotExist) {
		return nil
	}
	if err != nil {
		return err
	}
	defer dir.Close()
	defer syncFile.Close()
	entriesList, err := fs.ReadDir(dir.FS(), ".")
	if err != nil {
		return err
	}
	cleaned := false
	remaining := make([]fs.DirEntry, 0, len(entriesList))
	for _, item := range entriesList {
		name := item.Name()
		if strings.HasPrefix(name, ".publish-") && !strings.HasSuffix(name, ".json") {
			info, err := dir.Lstat(name)
			if err != nil || !criticPublishTemp(info) {
				return fmt.Errorf("%w: unexpected critic review entry", proof.ErrInvalid)
			}
			if err := dir.Remove(name); err != nil {
				return err
			}
			cleaned = true
			continue
		}
		remaining = append(remaining, item)
	}
	if cleaned {
		if err := syncFile.Sync(); err != nil {
			return err
		}
	}
	contributors := []string{}
	for _, entry := range entries {
		if entry.Event == "contributor_enrolled" && entry.Family != "" && !slices.Contains(contributors, entry.Family) {
			contributors = append(contributors, entry.Family)
		}
	}
	if len(contributors) == 0 {
		contributors = slices.Clone(e.families)
	}
	slices.Sort(contributors)
	existing := map[string]proof.RunLedgerEntry{}
	for _, entry := range entries {
		if entry.Event == "critic_reviewed" {
			if _, duplicate := existing[entry.ArtifactSHA256]; duplicate {
				return fmt.Errorf("%w: duplicate critic ledger commitment", proof.ErrInvalid)
			}
			existing[entry.ArtifactSHA256] = entry
		}
	}
	for _, item := range remaining {
		name := item.Name()
		info, err := dir.Lstat(name)
		if err != nil || !regular(info) || !strings.HasSuffix(name, ".json") {
			return fmt.Errorf("%w: unexpected critic review entry", proof.ErrInvalid)
		}
		raw, err := e.pin.ReadFile(criticReviewDir+"/"+name, maxSource)
		if err != nil {
			return err
		}
		var record proof.CriticReviewRecord
		if proof.Decode(raw, &record) != nil || record.RunID != e.problem.RunID || record.CriticFamily != e.problem.ProverFamily || record.Verify(e.policy, contributors) != nil {
			return fmt.Errorf("%w: invalid orphan critic review %s", proof.ErrInvalid, name)
		}
		if name != fmt.Sprintf("%d_%s_r%d.json", record.WaveEpoch, record.LineageID, record.Revision) {
			return fmt.Errorf("%w: mismatched critic review filename", proof.ErrInvalid)
		}
		hash := digest(raw)
		event := proof.RunLedgerEntry{
			Event: "critic_reviewed", Family: record.CriticFamily, Epoch: record.WaveEpoch,
			ControllerTabID: record.ControllerTabID, Role: record.LedgerRole(), ArtifactSHA256: hash,
		}
		if prior, ok := existing[hash]; ok {
			if prior.Event != event.Event || prior.Family != event.Family || prior.Epoch != event.Epoch ||
				prior.ControllerTabID != event.ControllerTabID || prior.Role != event.Role || prior.ArtifactSHA256 != hash {
				return fmt.Errorf("%w: mismatched critic ledger binding", proof.ErrInvalid)
			}
			continue
		}
		if _, err := proof.ReplayRunLedger(append(slices.Clone(entries), event)); err != nil {
			return err
		}
		if err := e.appendEvent(event); err != nil {
			return err
		}
		entries = append(entries, event)
		existing[hash] = event
	}
	return nil
}

// criticPublishTemp accepts a regular .publish-* temp left by WriteImmutable.
// A crash between Link and Remove leaves Nlink==2; symlinks and directories
// are still rejected via Lstat without following.
func criticPublishTemp(info os.FileInfo) bool {
	stat, ok := info.Sys().(*syscall.Stat_t)
	return info.Mode().IsRegular() && ok && stat != nil && stat.Nlink <= 2
}

func reconcileOrphanCriticReviews(e *proofEngine) error {
	if e == nil {
		return proof.ErrInvalid
	}
	return e.reconcileOrphanCriticReviews()
}
