package proof

import (
	"cmp"
	"crypto/ed25519"
	"encoding/json/jsontext"
	json "encoding/json/v2"
	"errors"
	"fmt"
	"math"
	"regexp"
	"slices"
	"strings"
	"time"
	"unicode/utf8"

	"autoresearcher/internal/novelty"
)

const (
	ProofGraphSchema           = "ar.proof_graph.v1"
	ObstructionSchema          = "ar.obstruction.v1"
	SubLemmaCheckSchema        = "ar.sublemma_check.v1"
	SubLemmaScreenSchemaV1     = "ar.sublemma_screen.v1"
	SubLemmaScreenSchema       = "ar.sublemma_screen.v2"
	FalsifyWarningSchema       = "ar.falsify_warning.v1"
	BlueprintPlanSchema        = "ar.blueprint_plan.v1"
	SimplifyStateSchema        = "ar.simplify_state.v1"
	SimplifyFindingsSchema     = "ar.simplify_findings.v1"
	SimplifyReceiptSchema      = "ar.simplify_receipt.v1"
	CitationsTraceSchema       = "ar.citations_trace.v1"
	ProofProvenanceSchemaV1    = "ar.proof_provenance.v1"
	ProofProvenanceSchema      = "ar.proof_provenance.v2"
	CriticReviewSchema         = "ar.critic_review.v1"
	LeafAuditReceiptSchema     = "ar.leaf_audit_receipt.v1"
	ColabEgressSchema          = "ar.colab_egress.v1"
	RunLedgerSchema            = "ar.run_ledger.v1"
	ImportEventSchema          = "ar.import_event.v1"
	LegacyRunAttestationSchema = "ar.legacy_run_attestation.v1"
)

var (
	ErrInvalid       = errors.New("invalid proof record")
	shaPattern       = regexp.MustCompile(`^[0-9a-f]{64}$`)
	slugPattern      = regexp.MustCompile(`^[a-z][a-z0-9_]{0,31}$`)
	branchPattern    = regexp.MustCompile(`^(fast_pass|b(0[1-9]|[1-9][0-9]))$`)
	lineagePattern   = regexp.MustCompile(`^l(0[1-9]|[1-9][0-9])$`)
	callPattern      = regexp.MustCompile(`^[a-z0-9]{8,32}$`)
	sessionPattern   = regexp.MustCompile(`^ar-leaf-[a-z0-9]{8}-[a-z0-9]{8}$`)
	workerTabPattern = regexp.MustCompile(`^[a-z0-9][a-z0-9._-]{0,31}$`)
	queryPattern     = regexp.MustCompile(`^q-(00[1-9]|0[1-9][0-9]|[1-9][0-9]{2})$`)
	legacyVersion    = regexp.MustCompile(`^v?0\.[23]\.[0-9]+$`)
)

// Decode requires exact spelling, member presence (including empty arrays),
// lossless round-trip and semantic validation. There are no open JSON blobs.
func Decode(raw []byte, dst interface{ Validate() error }) error {
	if err := novelty.Decode(raw, dst); err != nil {
		return err
	}
	return dst.Validate()
}

func oneOf(s string, choices ...string) bool { return slices.Contains(choices, s) }
func nonempty(s string) bool                 { return strings.TrimSpace(s) != "" }
func hashes(values ...string) bool {
	for _, v := range values {
		if !shaPattern.MatchString(v) {
			return false
		}
	}
	return true
}
func validTime(s string) bool {
	_, err := time.Parse(time.RFC3339Nano, s)
	return err == nil && strings.HasSuffix(s, "Z")
}
func unique(values []string) bool {
	seen := map[string]bool{}
	for _, v := range values {
		if !nonempty(v) || seen[v] {
			return false
		}
		seen[v] = true
	}
	return true
}

// LeanNode is the physical-line, inclusive Studio projection. Deps point to
// prerequisites, not consumers. Node IDs need not be filesystem slugs.
type LeanNode struct {
	ID    string   `json:"id"`
	Name  string   `json:"name"`
	Kind  string   `json:"kind"`
	File  string   `json:"file"`
	Start int      `json:"start"`
	End   int      `json:"end"`
	Deps  []string `json:"deps"`
}

type ProofNode struct {
	LeanNode
	NodeRevision        int      `json:"node_revision"`
	LeanStatementSHA256 string   `json:"lean_statement_sha256"`
	BlueprintID         string   `json:"blueprint_id"`
	LeanDeclID          string   `json:"lean_decl_id"`
	ParentNodeID        string   `json:"parent_node_id"`
	Depth               int      `json:"depth"`
	Status              string   `json:"status"`
	BranchID            string   `json:"branch_id"`
	Critical            bool     `json:"critical"`
	LiveSourcePath      string   `json:"live_source_path"`
	SourceSHA256        string   `json:"source_sha256"`
	SorryCount          int      `json:"sorry_count"`
	ObstructionIDs      []string `json:"obstruction_ids"`
	VaultRef            string   `json:"vault_ref"`
	UpdatedUTC          string   `json:"updated_utc"`
}

type ProofGraph struct {
	SchemaVersion          string      `json:"schema_version"`
	GraphVersion           int         `json:"graph_version"`
	CheckpointEvent        string      `json:"checkpoint_event"`
	Phase                  string      `json:"phase"`
	MaxConcurrentLeanProcs int         `json:"max_concurrent_lean_procs"`
	Nodes                  []ProofNode `json:"nodes"`
}

// StatementRef is the indivisible identity shared by a screen, obstruction
// and the exact revision of a graph node, even before it has a source file.
type StatementRef struct {
	NodeID              string `json:"node_id"`
	NodeRevision        int    `json:"node_revision"`
	LeanStatementSHA256 string `json:"lean_statement_sha256"`
}

func (s StatementRef) valid() bool {
	return nonempty(s.NodeID) && s.NodeRevision >= 1 && hashes(s.LeanStatementSHA256)
}
func (n ProofNode) StatementRef() StatementRef {
	return StatementRef{n.ID, n.NodeRevision, n.LeanStatementSHA256}
}

type ObstructionEvent struct {
	SchemaVersion string `json:"schema_version"`
	StatementRef
	ObstructionID string `json:"obstruction_id"`
	BranchID      string `json:"branch_id"`
	Reason        string `json:"reason"`
	Detail        string `json:"detail"`
	TimestampUTC  string `json:"timestamp_utc"`
}

func (e ObstructionEvent) Validate() error {
	if e.SchemaVersion != ObstructionSchema || !e.valid() || !nonempty(e.ObstructionID) || !branchPattern.MatchString(e.BranchID) || !nonempty(e.Reason) || !validTime(e.TimestampUTC) {
		return ErrInvalid
	}
	return nil
}

type SolverVariable struct {
	Name string   `json:"name"`
	Sort string   `json:"sort"`
	Grid []string `json:"grid"`
}

type SubLemmaCheckSpec struct {
	SchemaVersion string `json:"schema_version"`
	StatementRef
	LeanStatement  string           `json:"lean_statement"`
	Kind           string           `json:"kind"`
	Variables      []SolverVariable `json:"variables"`
	Assumptions    []string         `json:"assumptions"`
	Conclusion     string           `json:"conclusion"`
	SMT2Conclusion string           `json:"smt2_conclusion"`
}

func (s SubLemmaCheckSpec) Validate() error {
	if s.SchemaVersion != SubLemmaCheckSchema || !s.valid() || !nonempty(s.LeanStatement) || digest([]byte(s.LeanStatement)) != s.LeanStatementSHA256 ||
		!oneOf(s.Kind, "smt2_structured", "sympy", "finite_grid", "unsupported_abstract", "auto", "numeric", "plausible") {
		return ErrInvalid
	}
	return nil
}

type SubLemmaScreenRecord struct {
	SchemaVersion string `json:"schema_version"`
	StatementRef
	BranchID                string            `json:"branch_id"`
	Verdict                 string            `json:"verdict"`
	SolverBackend           string            `json:"solver_backend"`
	SandboxEnforced         bool              `json:"sandbox_enforced"`
	IRSHA256                string            `json:"ir_sha256"`
	Witness                 map[string]string `json:"witness"`
	WitnessReplayed         bool              `json:"witness_replayed"`
	KernelReplaySHA256      string            `json:"kernel_replay_sha256,omitzero"`
	EvaluatedFeasiblePoints int               `json:"evaluated_feasible_points"`
	ElapsedMS               int64             `json:"elapsed_ms"`
	TimestampUTC            string            `json:"timestamp_utc"`
}

func (r SubLemmaScreenRecord) Validate() error {
	if !oneOf(r.SchemaVersion, SubLemmaScreenSchema, SubLemmaScreenSchemaV1) || !r.valid() || !branchPattern.MatchString(r.BranchID) || !validTime(r.TimestampUTC) || r.ElapsedMS < 0 || r.EvaluatedFeasiblePoints < 0 {
		return ErrInvalid
	}
	if !oneOf(r.Verdict, "falsified", "survived", "inconclusive_unsupported", "inconclusive_translation_mismatch", "inconclusive_empty_domain", "inconclusive_timeout", "inconclusive_error", "inconclusive_unknown", "inconclusive_unreplayed") {
		return ErrInvalid
	}
	b := r.SolverBackend
	if b != "" && (!oneOf(b, "plausible", "numeric", "z3", "sympy", "finite_grid") || oneOf(r.Verdict, "inconclusive_unsupported", "inconclusive_translation_mismatch")) {
		return ErrInvalid
	}
	if oneOf(r.Verdict, "falsified", "survived") && (!r.SandboxEnforced || !hashes(r.IRSHA256) || b == "" || b == "finite_grid" && r.EvaluatedFeasiblePoints == 0 || r.Verdict == "survived" && !oneOf(b, "z3", "sympy", "finite_grid")) {
		return ErrInvalid
	}
	if r.Verdict == "falsified" {
		if !r.WitnessReplayed || r.SchemaVersion == SubLemmaScreenSchema && (!hashes(r.KernelReplaySHA256) || r.Witness == nil) || r.SchemaVersion == SubLemmaScreenSchemaV1 && r.KernelReplaySHA256 != "" {
			return ErrInvalid
		}
	} else if r.WitnessReplayed || r.KernelReplaySHA256 != "" || len(r.Witness) != 0 {
		return ErrInvalid
	}
	return nil
}

type FalsifyWarning struct {
	SchemaVersion string `json:"schema_version"`
	StatementRef
	BranchID                     string            `json:"branch_id"`
	WarningID                    string            `json:"warning_id"`
	DefectClass                  string            `json:"defect_class"`
	EvidenceKind                 string            `json:"evidence_kind"`
	SolverBackend                string            `json:"solver_backend"`
	IRSHA256                     string            `json:"ir_sha256"`
	NormalizedMargin             float64           `json:"normalized_margin"`
	NormalizedHypothesisResidual float64           `json:"normalized_hypothesis_residual"`
	PointScale                   float64           `json:"point_scale"`
	CandidatePoint               map[string]string `json:"candidate_point,omitzero"`
	Detail                       string            `json:"detail"`
	TimestampUTC                 string            `json:"timestamp_utc"`
}

func (w FalsifyWarning) id() string {
	return "warn-" + digest(fmt.Appendf(nil, "%s:%s:%d:%s:%s", w.BranchID, w.NodeID, w.NodeRevision, w.LeanStatementSHA256, w.DefectClass))
}

var functionPoint = regexp.MustCompile(`^fn:[a-z0-9_.,:=()+*/^ -]{1,96}$`)

func (w FalsifyWarning) Validate() error {
	if w.SchemaVersion != FalsifyWarningSchema || !w.valid() || !branchPattern.MatchString(w.BranchID) || w.WarningID != w.id() || !hashes(w.IRSHA256) || !validTime(w.TimestampUTC) || len(w.Detail) > 512 || !utf8.ValidString(w.Detail) {
		return ErrInvalid
	}
	for _, v := range w.CandidatePoint {
		if strings.HasPrefix(v, "fn:") && !functionPoint.MatchString(v) {
			return ErrInvalid
		}
	}
	m, r, p := w.NormalizedMargin, w.NormalizedHypothesisResidual, w.PointScale
	if math.IsNaN(m+r+p) || math.IsInf(m, 0) || math.IsInf(r, 0) || math.IsInf(p, 0) || p < 1 {
		return ErrInvalid
	}
	switch w.EvidenceKind {
	case "exact_unsat":
		if w.DefectClass == "infeasible_hypotheses" && oneOf(w.SolverBackend, "z3", "sympy") && m == 0 && r == 0 && p == 1 {
			return nil
		}
	case "numerical_phase1":
		if w.DefectClass == "infeasible_hypotheses" && w.SolverBackend == "numeric" && m == 0 && r > 1e-3 {
			return nil
		}
	case "numerical_violation":
		if oneOf(w.DefectClass, "boundary_only_failure", "direction_inverted", "general_numeric_violation") && w.SolverBackend == "numeric" && m > 1e-3 && r >= 0 && r < 1e-9 {
			return nil
		}
	}
	return ErrInvalid
}

type BlueprintNode struct {
	NodeID        string            `json:"node_id"`
	NodeRevision  int               `json:"node_revision"`
	ParentNodeID  string            `json:"parent_node_id"`
	Depth         int               `json:"depth"`
	Deps          []string          `json:"deps"`
	Critical      bool              `json:"critical"`
	LeanStatement string            `json:"lean_statement"`
	TacticFamily  string            `json:"tactic_family"`
	FalsifySpec   SubLemmaCheckSpec `json:"falsify_spec"`
}

type BlueprintBranch struct {
	BranchID                   string          `json:"branch_id"`
	StrategySummary            string          `json:"strategy_summary"`
	Nodes                      []BlueprintNode `json:"nodes"`
	LineageID                  string          `json:"lineage_id,omitzero"`
	CriticReviewSHA256         string          `json:"critic_review_sha256,omitzero"`
	LineageExhausted           bool            `json:"lineage_exhausted,omitzero"`
	ExhaustedPriorCriticSHA256 string          `json:"exhausted_prior_critic_sha256,omitzero"`
	SplitParentCriticSHA256    string          `json:"split_parent_critic_sha256,omitzero"`
}

func canonicalDigest(value any) string {
	raw, err := novelty.Canonical(value)
	if err != nil {
		return ""
	}
	return digest(raw)
}

// CanonicalDigest commits to the aligned candidate, including its lineage,
// without introducing a cycle through the subsequently signed review.
func (b BlueprintBranch) CanonicalDigest() string {
	b.CriticReviewSHA256, b.ExhaustedPriorCriticSHA256, b.SplitParentCriticSHA256 = "", "", ""
	b.LineageExhausted = false
	return canonicalDigest(b)
}

func portfolioBranch(id string) bool { return id != "fast_pass" && branchPattern.MatchString(id) }

func (b BlueprintBranch) unbound() bool {
	return b.CriticReviewSHA256 == "" && b.ExhaustedPriorCriticSHA256 == "" && b.SplitParentCriticSHA256 == "" && !b.LineageExhausted
}

// Only committed snapshots need a review. A strategist candidate is decoded
// before controller assignment, and historical snapshots have no lineage.
func (b BlueprintBranch) reviewDigest() string {
	if !portfolioBranch(b.BranchID) || !lineagePattern.MatchString(b.LineageID) || b.LineageExhausted != (b.ExhaustedPriorCriticSHA256 != "") {
		return ""
	}
	var found string
	for _, h := range []string{b.CriticReviewSHA256, b.ExhaustedPriorCriticSHA256, b.SplitParentCriticSHA256} {
		if h != "" {
			if found != "" || !hashes(h) {
				return ""
			}
			found = h
		}
	}
	return found
}

type CriticFinding struct {
	Category string `json:"category"`
	Severity string `json:"severity"`
	NodeID   string `json:"node_id"`
	Detail   string `json:"detail"`
}

func (f CriticFinding) Validate() error {
	if !oneOf(f.Category, "logic_gap", "condition_defect", "missing_assumption", "circular_reasoning", "dependency_gap", "lean_feasibility") ||
		!oneOf(f.Severity, "minor", "major", "critical") || len(f.NodeID) > 128 || !utf8.ValidString(f.NodeID) ||
		!nonempty(f.Detail) || len(f.Detail) > 2048 || !utf8.ValidString(f.Detail) {
		return ErrInvalid
	}
	return nil
}

type CriticReviewRecord struct {
	SchemaVersion   string          `json:"schema_version"`
	RunID           string          `json:"run_id"`
	WaveEpoch       int             `json:"wave_epoch"`
	LineageID       string          `json:"lineage_id"`
	BranchID        string          `json:"branch_id"`
	Revision        int             `json:"revision"`
	BlueprintSHA256 string          `json:"blueprint_sha256"`
	CriticFamily    string          `json:"critic_family"`
	CriticModel     string          `json:"critic_model"`
	ControllerTabID string          `json:"controller_tab_id"`
	Verdict         string          `json:"verdict"`
	Findings        []CriticFinding `json:"findings"`
	TimestampUTC    string          `json:"timestamp_utc"`
	Signature       []byte          `json:"signature"`
}

type criticLedgerCommitment struct {
	LineageID       string `json:"lineage_id"`
	BranchID        string `json:"branch_id"`
	Revision        int    `json:"revision"`
	BlueprintSHA256 string `json:"blueprint_sha256"`
	Verdict         string `json:"verdict"`
}

func (c criticLedgerCommitment) Validate() error {
	if !lineagePattern.MatchString(c.LineageID) || !portfolioBranch(c.BranchID) || c.Revision < 0 || c.Revision > 1 ||
		!hashes(c.BlueprintSHA256) || !oneOf(c.Verdict, "PASS", "REVISE_SKETCH", "CONDITION_DEFECT", "INCONCLUSIVE_FALLBACK") {
		return ErrInvalid
	}
	return nil
}

func (r CriticReviewRecord) commitment() criticLedgerCommitment {
	return criticLedgerCommitment{r.LineageID, r.BranchID, r.Revision, r.BlueprintSHA256, r.Verdict}
}

// LedgerRole is the exact canonical commitment carried in critic_reviewed.
func (r CriticReviewRecord) LedgerRole() string {
	raw, err := novelty.Canonical(r.commitment())
	if err != nil {
		return ""
	}
	return string(raw)
}

func (r CriticReviewRecord) Validate() error {
	if r.SchemaVersion != CriticReviewSchema || !nonempty(r.RunID) || r.WaveEpoch < 1 || r.commitment().Validate() != nil ||
		!oneOf(r.CriticFamily, "openai", "google", "deepseek") || !nonempty(r.CriticModel) || !workerTabPattern.MatchString(r.ControllerTabID) || !validTime(r.TimestampUTC) {
		return ErrInvalid
	}
	if len(r.Findings) > 16 || oneOf(r.Verdict, "REVISE_SKETCH", "CONDITION_DEFECT") && len(r.Findings) == 0 ||
		r.Verdict == "INCONCLUSIVE_FALLBACK" && len(r.Findings) != 0 {
		return ErrInvalid
	}
	for _, f := range r.Findings {
		if err := f.Validate(); err != nil {
			return err
		}
	}
	return nil
}

func (r CriticReviewRecord) Verify(policy novelty.Policy, contributors []string) error {
	if r.Validate() != nil || !slices.Contains(contributors, r.CriticFamily) || policy.ModelToFamily(r.CriticModel) != r.CriticFamily ||
		policy.RedTeamPubs[r.CriticFamily] == nil || !novelty.VerifyV3(policy, novelty.V4CriticReview, r, r.Signature) {
		return fmt.Errorf("%w: critic authority", ErrInvalid)
	}
	return nil
}

type HintPlanBinding struct {
	HintID   string   `json:"hint_id"`
	Action   string   `json:"action"`
	BranchID string   `json:"branch_id"`
	NodeIDs  []string `json:"node_ids"`
}

type MidproofQuery struct {
	Source   string `json:"source"`
	Query    string `json:"query"`
	BranchID string `json:"branch_id"`
	TopK     int    `json:"top_k"`
}

type QueryDisposition struct {
	QueryID       string `json:"query_id"`
	Disposition   string `json:"disposition"`
	CitationKey   string `json:"citation_key"`
	CanonicalID   string `json:"canonical_id"`
	DiscardReason string `json:"discard_reason"`
}

func (q QueryDisposition) Validate() error {
	if !queryPattern.MatchString(q.QueryID) {
		return ErrInvalid
	}
	switch q.Disposition {
	case "used_in_plan":
		if (nonempty(q.CitationKey) || nonempty(q.CanonicalID)) && q.DiscardReason == "" {
			return nil
		}
	case "discarded":
		if nonempty(q.DiscardReason) && q.CitationKey == "" && q.CanonicalID == "" {
			return nil
		}
	}
	return ErrInvalid
}

type BlueprintPlan struct {
	SchemaVersion       string             `json:"schema_version"`
	Mode                string             `json:"mode"`
	AcknowledgedHintIDs []string           `json:"acknowledged_hint_ids"`
	HintPlanBindings    []HintPlanBinding  `json:"hint_plan_bindings"`
	MidproofQueries     []MidproofQuery    `json:"midproof_queries"`
	QueryDispositions   []QueryDisposition `json:"query_dispositions"`
	Branches            []BlueprintBranch  `json:"branches"`
}

func (b BlueprintBranch) validate() error {
	if !branchPattern.MatchString(b.BranchID) || len(b.Nodes) == 0 || !b.unbound() && b.reviewDigest() == "" ||
		b.LineageID != "" && (!portfolioBranch(b.BranchID) || !lineagePattern.MatchString(b.LineageID)) {
		return ErrInvalid
	}
	ids := map[string]bool{}
	for _, n := range b.Nodes {
		if ids[n.NodeID] || n.Depth < 0 || n.Depth > 3 || !unique(n.Deps) || slices.Contains(n.Deps, n.NodeID) {
			return ErrInvalid
		}
		ids[n.NodeID] = true
		s := n.FalsifySpec
		if s.Validate() != nil || n.LeanStatement != s.LeanStatement || n.NodeID != s.NodeID || n.NodeRevision != s.NodeRevision {
			return ErrInvalid
		}
	}
	return nil
}
func (p BlueprintPlan) Validate() error {
	if p.SchemaVersion != BlueprintPlanSchema || !nonempty(p.Mode) || len(p.Branches) > 3 || !unique(p.AcknowledgedHintIDs) {
		return ErrInvalid
	}
	ids := map[string]bool{}
	for _, q := range p.QueryDispositions {
		if ids[q.QueryID] || q.Validate() != nil {
			return fmt.Errorf("%w: query disposition", ErrInvalid)
		}
		ids[q.QueryID] = true
	}
	for _, h := range p.HintPlanBindings {
		if !slices.Contains(p.AcknowledgedHintIDs, h.HintID) || !oneOf(h.Action, "augment_constraints", "pivot_branch", "spawn_branch") {
			return ErrInvalid
		}
	}
	for _, b := range p.Branches {
		if ids[b.BranchID] || b.validate() != nil {
			return ErrInvalid
		}
		ids[b.BranchID] = true
	}
	return nil
}

type SimplifyState struct {
	SchemaVersion string `json:"schema_version"`
	Status        string `json:"status"`
	Attempted     bool   `json:"attempted"`
}

func (s SimplifyState) Validate() error {
	if s.SchemaVersion != SimplifyStateSchema || !simplifyOutcome(s.Status) || !s.Attempted && s.Status != "pending" {
		return ErrInvalid
	}
	return nil
}
func simplifyOutcome(s string) bool {
	return oneOf(s, "pending", "promoted", "tier1_only", "no_gain", "rolled_back", "skipped_budget")
}

type SimplifyFinding struct {
	FindingID      string `json:"finding_id"`
	Axis           string `json:"axis"`
	File           string `json:"file"`
	Start          int    `json:"start"`
	End            int    `json:"end"`
	Recommendation string `json:"recommendation"`
}
type SimplifyFindings struct {
	SchemaVersion string            `json:"schema_version"`
	Findings      []SimplifyFinding `json:"findings"`
}

func (s SimplifyFindings) Validate() error {
	if s.SchemaVersion != SimplifyFindingsSchema {
		return ErrInvalid
	}
	ids := map[string]bool{}
	for _, f := range s.Findings {
		if ids[f.FindingID] || !nonempty(f.FindingID) || !nonempty(f.Axis) || !solutionFile(f.File) || f.Start < 1 || f.End < f.Start || !nonempty(f.Recommendation) {
			return ErrInvalid
		}
		ids[f.FindingID] = true
	}
	return nil
}

type SimplifyReceipt struct {
	SchemaVersion       string   `json:"schema_version"`
	Outcome             string   `json:"outcome"`
	Attempted           bool     `json:"attempted"`
	FindingsApplied     []string `json:"findings_applied"`
	Tier1LOCBefore      int      `json:"tier1_loc_before"`
	Tier1LOCAfter       int      `json:"tier1_loc_after"`
	Tier2Triggered      bool     `json:"tier2_triggered"`
	Tier2Passes         int      `json:"tier2_passes"`
	Tier2LOCBefore      int      `json:"tier2_loc_before"`
	Tier2LOCAfter       int      `json:"tier2_loc_after"`
	DeclsBefore         int      `json:"decls_before"`
	DeclsAfter          int      `json:"decls_after"`
	AntiGolfPass        bool     `json:"anti_golf_pass"`
	ComparatorPass      bool     `json:"comparator_pass"`
	LeancheckerPass     bool     `json:"leanchecker_pass"`
	SandboxEnforced     bool     `json:"sandbox_enforced"`
	SorryCount          int      `json:"sorry_count"`
	BaselineAuditSHA256 string   `json:"baseline_audit_sha256"`
	FinalAuditSHA256    string   `json:"final_audit_sha256"`
	ElapsedMS           int64    `json:"elapsed_ms"`
}

func (r SimplifyReceipt) Validate() error {
	if r.SchemaVersion != SimplifyReceiptSchema || !simplifyOutcome(r.Outcome) || r.Attempted == (r.Outcome == "pending") || r.ElapsedMS < 0 || r.Tier2Passes < 0 || r.Tier2Passes > 2 || r.SorryCount != 0 {
		return ErrInvalid
	}
	if r.Attempted && !hashes(r.BaselineAuditSHA256, r.FinalAuditSHA256) {
		return ErrInvalid
	}
	if r.Outcome == "promoted" && (!r.Tier2Triggered || r.Tier2Passes == 0 || len(r.FindingsApplied) == 0 || !unique(r.FindingsApplied) || !r.AntiGolfPass || !r.ComparatorPass || !r.LeancheckerPass || !r.SandboxEnforced) {
		return ErrInvalid
	}
	return nil
}

type CitationEntry struct {
	QueryID                string `json:"query_id"`
	BranchID               string `json:"branch_id"`
	Source                 string `json:"source"`
	QuerySHA256            string `json:"query_sha256"`
	Status                 string `json:"status"`
	Disposition            string `json:"disposition"`
	CitationKey            string `json:"citation_key"`
	CanonicalID            string `json:"canonical_id"`
	UsedInWinningProof     bool   `json:"used_in_winning_proof"`
	SecretRedactionChecked bool   `json:"secret_redaction_checked"`
	ResultSHA256           string `json:"result_sha256"`
	TimestampUTC           string `json:"timestamp_utc"`
}
type CitationsTrace struct {
	SchemaVersion string          `json:"schema_version"`
	MaxQueries    int             `json:"max_queries"`
	Entries       []CitationEntry `json:"entries"`
}

func (c CitationsTrace) Validate() error {
	if c.SchemaVersion != CitationsTraceSchema || c.MaxQueries < 1 || c.MaxQueries > 12 || len(c.Entries) > c.MaxQueries {
		return ErrInvalid
	}
	seen := map[string]bool{}
	for _, q := range c.Entries {
		if seen[q.QueryID] || !queryPattern.MatchString(q.QueryID) || !hashes(q.QuerySHA256) || !validTime(q.TimestampUTC) || !oneOf(q.Status, "reserved", "failed", "delivered") {
			return ErrInvalid
		}
		if !oneOf(q.Disposition, "consulted", "abandoned", "used_in_winning_proof") || q.UsedInWinningProof != (q.Disposition == "used_in_winning_proof") {
			return ErrInvalid
		}
		if q.UsedInWinningProof && q.Status != "delivered" || q.Status == "delivered" && (!q.SecretRedactionChecked || !hashes(q.ResultSHA256)) {
			return ErrInvalid
		}
		seen[q.QueryID] = true
	}
	return nil
}

// LeafAuditReceipt is published first. It cannot refer to an egress digest:
// the complete record already commits to the canonical bytes of this receipt.
type LeafAuditReceipt struct {
	SchemaVersion       string   `json:"schema_version"`
	RunID               string   `json:"run_id"`
	CallID              string   `json:"call_id"`
	Round               int      `json:"round"`
	BranchID            string   `json:"branch_id"`
	NodeID              string   `json:"node_id"`
	NodeRevision        int      `json:"node_revision"`
	LeafDecl            string   `json:"leaf_decl"`
	GoalSHA256          string   `json:"goal_sha256"`
	CandidateIndex      int      `json:"candidate_index"`
	CandidateSHA256     string   `json:"candidate_sha256"`
	AssembledFile       string   `json:"assembled_file"`
	AssembledFileSHA256 string   `json:"assembled_file_sha256"`
	SorryBefore         int      `json:"sorry_before"`
	SorryAfter          int      `json:"sorry_after"`
	IsolatedPassed      bool     `json:"isolated_passed"`
	AssembledPassed     bool     `json:"assembled_passed"`
	Axioms              []string `json:"axioms"`
	ModelRepo           string   `json:"model_repo"`
	ModelRevisionSHA    string   `json:"model_revision_sha"`
	GPU                 string   `json:"gpu"`
	EffectiveDtype      string   `json:"effective_dtype"`
	VerifiedUTC         string   `json:"verified_utc"`
}

type VerifiedLeafBinding struct {
	CallID                  string `json:"call_id"`
	LeafDecl                string `json:"leaf_decl"`
	BranchID                string `json:"branch_id"`
	NodeID                  string `json:"node_id"`
	NodeRevision            int    `json:"node_revision"`
	GoalSHA256              string `json:"goal_sha256"`
	CandidateSHA256         string `json:"candidate_sha256"`
	AssembledFile           string `json:"assembled_file"`
	AssembledFileSHA256     string `json:"assembled_file_sha256"`
	LocalAuditReceiptSHA256 string `json:"local_audit_receipt_sha256"`
	ModelRepo               string `json:"model_repo"`
	ModelRevisionSHA        string `json:"model_revision_sha"`
	Round                   int    `json:"round"`
	EgressEventSHA256       string `json:"egress_event_sha256"`
}

func validLeaf(call, branch, node, decl string, revision, round int) bool {
	return callPattern.MatchString(call) && portfolioBranch(branch) && nonempty(node) && nonempty(decl) && revision >= 1 && round >= 0 && round <= 3
}

func (r LeafAuditReceipt) Validate() error {
	if r.SchemaVersion != LeafAuditReceiptSchema || !nonempty(r.RunID) || !validTime(r.VerifiedUTC) ||
		!validLeaf(r.CallID, r.BranchID, r.NodeID, r.LeafDecl, r.NodeRevision, r.Round) || r.CandidateIndex < 0 ||
		!hashes(r.GoalSHA256, r.CandidateSHA256, r.AssembledFileSHA256) || !solutionFile(r.AssembledFile) {
		return ErrInvalid
	}
	if !r.IsolatedPassed || !r.AssembledPassed || r.SorryBefore < 1 || r.SorryAfter != r.SorryBefore-1 ||
		!slices.IsSorted(r.Axioms) || !standardAxioms(r.Axioms) || r.EffectiveDtype == "uninitialized" ||
		colabRate(r.ModelRepo, r.ModelRevisionSHA, r.GPU, r.EffectiveDtype) == 0 {
		return ErrInvalid
	}
	return nil
}

func (r LeafAuditReceipt) Binding(eventSHA256 string) VerifiedLeafBinding {
	return VerifiedLeafBinding{
		CallID: r.CallID, BranchID: r.BranchID, NodeID: r.NodeID, NodeRevision: r.NodeRevision, LeafDecl: r.LeafDecl,
		GoalSHA256: r.GoalSHA256, CandidateSHA256: r.CandidateSHA256, AssembledFile: r.AssembledFile,
		AssembledFileSHA256: r.AssembledFileSHA256, LocalAuditReceiptSHA256: canonicalDigest(r), ModelRepo: r.ModelRepo,
		ModelRevisionSHA: r.ModelRevisionSHA, Round: r.Round, EgressEventSHA256: eventSHA256,
	}
}

func (b VerifiedLeafBinding) Validate() error {
	if !validLeaf(b.CallID, b.BranchID, b.NodeID, b.LeafDecl, b.NodeRevision, b.Round) || !solutionFile(b.AssembledFile) ||
		!hashes(b.GoalSHA256, b.CandidateSHA256, b.AssembledFileSHA256, b.LocalAuditReceiptSHA256, b.EgressEventSHA256) ||
		!nonempty(b.ModelRepo) || !hfRevision.MatchString(b.ModelRevisionSHA) {
		return ErrInvalid
	}
	return nil
}

type OpenProverAttribution struct {
	ModelID              string                `json:"model_id"`
	ModelRevisionSHA     string                `json:"model_revision_sha"`
	GPU                  string                `json:"gpu"`
	EffectiveDtype       string                `json:"effective_dtype"`
	Calls                int                   `json:"calls"`
	VerifiedLeaves       int                   `json:"verified_leaves"`
	CumulativeCUMilli    int64                 `json:"cumulative_cu_milli"`
	CumulativeCU         float64               `json:"cumulative_cu"`
	VerifiedLeafBindings []VerifiedLeafBinding `json:"verified_leaf_bindings"`
}

type proverTuple struct{ repo, revision, gpu, dtype string }

func (a OpenProverAttribution) tuple() proverTuple {
	return proverTuple{a.ModelID, a.ModelRevisionSHA, a.GPU, a.EffectiveDtype}
}

func (t proverTuple) compare(u proverTuple) int {
	return cmp.Or(cmp.Compare(t.repo, u.repo), cmp.Compare(t.revision, u.revision), cmp.Compare(t.gpu, u.gpu), cmp.Compare(t.dtype, u.dtype))
}

func (a OpenProverAttribution) Validate() error {
	if colabRate(a.ModelID, a.ModelRevisionSHA, a.GPU, a.EffectiveDtype) == 0 || a.VerifiedLeaves != len(a.VerifiedLeafBindings) ||
		a.Calls < a.VerifiedLeaves || a.CumulativeCUMilli < 0 || a.CumulativeCU != float64(a.CumulativeCUMilli)/1000 {
		return ErrInvalid
	}
	if a.Calls == 0 && a.CumulativeCUMilli == 0 || a.EffectiveDtype == "uninitialized" && a.Calls != 0 {
		return ErrInvalid
	}
	for _, b := range a.VerifiedLeafBindings {
		if b.Validate() != nil || b.ModelRepo != a.ModelID || b.ModelRevisionSHA != a.ModelRevisionSHA {
			return ErrInvalid
		}
	}
	return nil
}

func validateAttributions(models []OpenProverAttribution) error {
	calls, events, receipts := map[string]bool{}, map[string]bool{}, map[string]bool{}
	for i, a := range models {
		if a.Validate() != nil || i > 0 && models[i-1].tuple().compare(a.tuple()) >= 0 {
			return fmt.Errorf("%w: invalid or unsorted attribution", ErrInvalid)
		}
		for _, b := range a.VerifiedLeafBindings {
			if calls[b.CallID] || events[b.EgressEventSHA256] || receipts[b.LocalAuditReceiptSHA256] {
				return fmt.Errorf("%w: duplicate leaf credit", ErrInvalid)
			}
			calls[b.CallID], events[b.EgressEventSHA256], receipts[b.LocalAuditReceiptSHA256] = true, true, true
		}
	}
	return nil
}

type ColabEgressRecord struct {
	SchemaVersion                string `json:"schema_version"`
	Phase                        string `json:"phase"`
	RunID                        string `json:"run_id"`
	Epoch                        int    `json:"epoch"`
	SessionName                  string `json:"session_name"`
	CallID                       string `json:"call_id,omitzero"`
	BranchID                     string `json:"branch_id,omitzero"`
	NodeID                       string `json:"node_id,omitzero"`
	NodeRevision                 int    `json:"node_revision,omitzero"`
	LeafDecl                     string `json:"leaf_decl,omitzero"`
	GoalSHA256                   string `json:"goal_sha256,omitzero"`
	Round                        int    `json:"round,omitzero"`
	AllowColabProver             bool   `json:"allow_colab_prover"`
	AuthorizationSource          string `json:"authorization_source"`
	SanitizedOK                  bool   `json:"sanitized_ok,omitzero"`
	PromptSHA256                 string `json:"prompt_sha256,omitzero"`
	WorkerScriptSHA256           string `json:"worker_script_sha256,omitzero"`
	ModelRepo                    string `json:"model_repo"`
	ModelRevisionSHA             string `json:"model_revision_sha"`
	GPU                          string `json:"gpu"`
	EffectiveDtype               string `json:"effective_dtype"`
	GPUCascadeReason             string `json:"gpu_cascade_reason,omitzero"`
	ElapsedMS                    int64  `json:"elapsed_ms,omitzero"`
	CandidatesReturned           int    `json:"candidates_returned,omitzero"`
	CandidatesStaticallyRejected int    `json:"candidates_statically_rejected,omitzero"`
	CandidatesAttemptedCompile   int    `json:"candidates_attempted_compile,omitzero"`
	CandidatesVerified           int    `json:"candidates_verified,omitzero"`
	SelectedCandidateIndex       *int   `json:"selected_candidate_index,omitzero"`
	LocalAuditReceiptSHA256      string `json:"local_audit_receipt_sha256,omitzero"`
	OrphanReceiptSHA256          string `json:"orphan_receipt_sha256,omitzero"`
	SessionStartedUTC            string `json:"session_started_utc,omitzero"`
	SessionStoppedUTC            string `json:"session_stopped_utc,omitzero"`
	ElapsedSec                   int64  `json:"elapsed_sec,omitzero"`
	ConservativeRateMCUPerHr     int64  `json:"conservative_rate_mcu_per_hr,omitzero"`
	StartBalanceMCU              int64  `json:"start_balance_mcu,omitzero"`
	StopBalanceMCU               int64  `json:"stop_balance_mcu,omitzero"`
	SessionCUMilli               int64  `json:"session_cu_milli,omitzero"`
	EgressEventSHA256            string `json:"egress_event_sha256,omitzero"`
	TimestampUTC                 string `json:"timestamp_utc"`
}

// EventDigest omits, rather than serializes an empty, self-reference.
func (r ColabEgressRecord) EventDigest() string {
	r.EgressEventSHA256 = ""
	return canonicalDigest(r)
}

func (r ColabEgressRecord) tuple() proverTuple {
	return proverTuple{r.ModelRepo, r.ModelRevisionSHA, r.GPU, r.EffectiveDtype}
}

func validGPUCascadeReason(gpu, reason string) bool {
	switch gpu {
	case "H100", "A100":
		return reason == ""
	case "L4":
		return oneOf(reason, "", "tier_32b_unverified_preflight", "tier_32b_capacity_503")
	case "T4":
		return reason == "tier_8b_capacity_503"
	}
	return false
}

func (r ColabEgressRecord) Validate() error {
	if r.SchemaVersion != ColabEgressSchema || !nonempty(r.RunID) || r.Epoch < 1 || !sessionPattern.MatchString(r.SessionName) ||
		!r.AllowColabProver || !oneOf(r.AuthorizationSource, "intake_opt_in", "cli_flag") || !validTime(r.TimestampUTC) || r.ElapsedMS < 0 {
		return ErrInvalid
	}
	rate := colabRate(r.ModelRepo, r.ModelRevisionSHA, r.GPU, r.EffectiveDtype)
	if rate == 0 || !validGPUCascadeReason(r.GPU, r.GPUCascadeReason) || !r.validCandidates() || !r.validEvent() {
		return ErrInvalid
	}
	if r.Phase == "session_settled" {
		return r.validateSettlement(rate)
	}
	if !r.validInference() || r.SessionStartedUTC != "" || r.SessionStoppedUTC != "" || r.ElapsedSec != 0 ||
		r.ConservativeRateMCUPerHr != 0 || r.StartBalanceMCU != 0 || r.StopBalanceMCU != 0 || r.SessionCUMilli != 0 {
		return ErrInvalid
	}
	return nil
}

func (r ColabEgressRecord) validInference() bool {
	return validLeaf(r.CallID, r.BranchID, r.NodeID, r.LeafDecl, r.NodeRevision, r.Round) && r.SanitizedOK &&
		r.EffectiveDtype != "uninitialized" && hashes(r.GoalSHA256, r.PromptSHA256, r.WorkerScriptSHA256) &&
		validWorkerScriptDigest(r.WorkerScriptSHA256, r.ModelRepo, r.GPU)
}

func (r ColabEgressRecord) validEvent() bool {
	if r.OrphanReceiptSHA256 != "" && (r.Phase != "interrupted" || !hashes(r.OrphanReceiptSHA256)) {
		return false
	}
	switch r.Phase {
	case "intent":
		return r.ElapsedMS == 0 && r.EgressEventSHA256 == ""
	case "complete", "interrupted", "session_settled":
		return hashes(r.EgressEventSHA256) && r.EgressEventSHA256 == r.EventDigest()
	}
	return false
}

func (r ColabEgressRecord) validCandidates() bool {
	n, rejected, compiled := r.CandidatesReturned, r.CandidatesStaticallyRejected, r.CandidatesAttemptedCompile
	if min(n, rejected, compiled) < 0 || rejected > n || compiled > n-rejected || r.Phase != "complete" && n != 0 {
		return false
	}
	if r.CandidatesVerified == 0 {
		return r.SelectedCandidateIndex == nil && r.LocalAuditReceiptSHA256 == ""
	}
	return r.CandidatesVerified == 1 && compiled > 0 && r.SelectedCandidateIndex != nil && *r.SelectedCandidateIndex >= 0 &&
		*r.SelectedCandidateIndex < n && hashes(r.LocalAuditReceiptSHA256)
}

func (r ColabEgressRecord) validateSettlement(rate int64) error {
	if r.CallID != "" || r.BranchID != "" || r.NodeID != "" || r.NodeRevision != 0 || r.LeafDecl != "" || r.GoalSHA256 != "" ||
		r.Round != 0 || r.SanitizedOK || r.PromptSHA256 != "" || r.WorkerScriptSHA256 != "" {
		return ErrInvalid
	}
	if r.ConservativeRateMCUPerHr != rate || min(r.StartBalanceMCU, r.StopBalanceMCU, r.SessionCUMilli) < 0 ||
		!validTime(r.SessionStartedUTC) || !validTime(r.SessionStoppedUTC) {
		return ErrInvalid
	}
	start, _ := time.Parse(time.RFC3339Nano, r.SessionStartedUTC)
	stop, _ := time.Parse(time.RFC3339Nano, r.SessionStoppedUTC)
	// Use Unix seconds rather than a float or Duration: even extreme RFC3339
	// dates and a one-nanosecond positive interval are charged exactly.
	elapsed := stop.Unix() - start.Unix()
	if stop.Nanosecond() > start.Nanosecond() {
		elapsed++
	}
	floor := max(r.StartBalanceMCU-r.StopBalanceMCU, (elapsed*rate+3599)/3600)
	if stop.Before(start) || r.ElapsedSec != elapsed || r.SessionCUMilli < floor || r.EffectiveDtype == "uninitialized" && r.SessionCUMilli == 0 {
		return fmt.Errorf("%w: Colab settlement", ErrInvalid)
	}
	return nil
}

type ProofProvenance struct {
	SchemaVersion             string                  `json:"schema_version"`
	EngineVersion             string                  `json:"engine_version"`
	RunID                     string                  `json:"run_id"`
	ChallengeSHA256           string                  `json:"challenge_sha256"`
	ProverFamily              string                  `json:"prover_family"`
	StrategistFamily          string                  `json:"strategist_family"`
	ContributingFamilies      []string                `json:"contributing_families"`
	Stage4Mode                string                  `json:"stage_4_mode"`
	Status                    string                  `json:"status"`
	Authoritative             bool                    `json:"authoritative"`
	LedgerHeadSeq             uint64                  `json:"ledger_head_seq"`
	LedgerHeadSHA256          string                  `json:"ledger_head_sha256"`
	RunMetaSHA256             string                  `json:"run_meta_sha256"`
	GuardStateSHA256          string                  `json:"guard_state_sha256"`
	ProofGraphSHA256          string                  `json:"proof_graph_sha256"`
	FalsifyLogSHA256          string                  `json:"falsify_log_sha256"`
	ObstructionsSHA256        string                  `json:"obstructions_sha256"`
	LemmaVaultIndexSHA256     string                  `json:"lemma_vault_index_sha256"`
	AuditReceiptSHA256        string                  `json:"audit_receipt_sha256"`
	SimplifyReceiptSHA256     string                  `json:"simplify_receipt_sha256"`
	CitationsTraceSHA256      string                  `json:"citations_trace_sha256"`
	BarrierReportSHA256       string                  `json:"barrier_report_sha256"`
	OpenProverModels          []OpenProverAttribution `json:"open_prover_models,omitzero"`
	InheritedOpenProverModels []OpenProverAttribution `json:"inherited_open_prover_models,omitzero"`
	CriticReviewsSHA256       string                  `json:"critic_reviews_sha256,omitzero"`
	ColabEgressSHA256         string                  `json:"colab_egress_sha256,omitzero"`
}

// UnmarshalJSON also protects envelopes decoded through novelty.Decode. The
// distinction between an absent member and [] or "" must survive projection.
func (p *ProofProvenance) UnmarshalJSON(raw []byte) error {
	var fields map[string]jsontext.Value
	if err := json.Unmarshal(raw, &fields); err != nil {
		return err
	}
	var schema string
	if json.Unmarshal(fields["schema_version"], &schema) != nil {
		return ErrInvalid
	}
	if schema == ProofProvenanceSchemaV1 {
		for _, key := range []string{"open_prover_models", "inherited_open_prover_models", "critic_reviews_sha256", "colab_egress_sha256"} {
			if _, exists := fields[key]; exists {
				return fmt.Errorf("%w: v2 field in v1 proof", ErrInvalid)
			}
		}
	}
	type wire ProofProvenance
	var decoded wire
	if err := json.Unmarshal(raw, &decoded, json.RejectUnknownMembers(true)); err != nil {
		return err
	}
	*p = ProofProvenance(decoded)
	return nil
}

type ProofEnvelope struct {
	Provenance ProofProvenance `json:"provenance"`
	Signature  []byte          `json:"signature"`
}

type RunLedgerEntry struct {
	SchemaVersion   string `json:"schema_version"`
	RunID           string `json:"run_id"`
	Seq             uint64 `json:"seq"`
	PrevEntrySHA256 string `json:"prev_entry_sha256"`
	Event           string `json:"event"`
	Family          string `json:"family"`
	Epoch           int    `json:"epoch"`
	ControllerTabID string `json:"controller_tab_id"`
	Role            string `json:"role"`
	ArtifactSHA256  string `json:"artifact_sha256,omitzero"`
	TimestampUTC    string `json:"timestamp_utc"`
	Signature       []byte `json:"signature"`
}

type LegacyRunAttestation struct {
	SchemaVersion              string   `json:"schema_version"`
	RunID                      string   `json:"run_id"`
	ChallengeSHA256            string   `json:"challenge_sha256"`
	AuditReceiptSHA256         string   `json:"audit_receipt_sha256"`
	RunMetaSHA256              string   `json:"run_meta_sha256"`
	GuardStateSHA256           string   `json:"guard_state_sha256"`
	SourceSolutionSHA256       string   `json:"source_solution_sha256"`
	SourceProverFamily         string   `json:"source_prover_family"`
	SourceContributingFamilies []string `json:"source_contributing_families"`
	SourceAuthoritative        bool     `json:"source_authoritative"`
	LegacyEngineVersion        string   `json:"legacy_engine_version"`
}
type LegacyEnvelope struct {
	Attestation LegacyRunAttestation `json:"attestation"`
	Signature   []byte               `json:"signature"`
}

func validFamilies(prover string, families []string) bool {
	if len(families) > 2 || !unique(families) || !slices.Contains(families, prover) {
		return false
	}
	if slices.Contains(families, "deepseek") {
		return len(families) == 1
	}
	for _, f := range families {
		if !oneOf(f, "openai", "google") {
			return false
		}
	}
	return true
}
func (a LegacyRunAttestation) Validate() error {
	if a.SchemaVersion != LegacyRunAttestationSchema || !nonempty(a.RunID) || !a.SourceAuthoritative || !legacyVersion.MatchString(a.LegacyEngineVersion) ||
		!oneOf(a.SourceProverFamily, "openai", "google") || !validFamilies(a.SourceProverFamily, a.SourceContributingFamilies) || !hashes(a.ChallengeSHA256, a.AuditReceiptSHA256, a.RunMetaSHA256, a.GuardStateSHA256, a.SourceSolutionSHA256) {
		return ErrInvalid
	}
	return nil
}
func (a LegacyEnvelope) Validate() error {
	if len(a.Signature) != ed25519.SignatureSize {
		return ErrInvalid
	}
	return a.Attestation.Validate()
}
func (a LegacyEnvelope) Verify(policy novelty.Policy) error {
	if a.Validate() != nil || !novelty.VerifyV3(policy, novelty.V4LegacyRunAttestation, a.Attestation, a.Signature) {
		return ErrInvalid
	}
	return nil
}
