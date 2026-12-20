package proof

import (
	"crypto/ed25519"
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
	ProofProvenanceSchema      = "ar.proof_provenance.v1"
	RunLedgerSchema            = "ar.run_ledger.v1"
	ImportEventSchema          = "ar.import_event.v1"
	LegacyRunAttestationSchema = "ar.legacy_run_attestation.v1"
)

var (
	ErrInvalid    = errors.New("invalid proof record")
	shaPattern    = regexp.MustCompile(`^[0-9a-f]{64}$`)
	slugPattern   = regexp.MustCompile(`^[a-z][a-z0-9_]{0,31}$`)
	branchPattern = regexp.MustCompile(`^(fast_pass|b(0[1-9]|[1-9][0-9]))$`)
	queryPattern  = regexp.MustCompile(`^q-(00[1-9]|0[1-9][0-9]|[1-9][0-9]{2})$`)
	legacyVersion = regexp.MustCompile(`^v?0\.[23]\.[0-9]+$`)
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
	BranchID        string          `json:"branch_id"`
	StrategySummary string          `json:"strategy_summary"`
	Nodes           []BlueprintNode `json:"nodes"`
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
	if !branchPattern.MatchString(b.BranchID) || len(b.Nodes) == 0 {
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

type ProofProvenance struct {
	SchemaVersion         string   `json:"schema_version"`
	EngineVersion         string   `json:"engine_version"`
	RunID                 string   `json:"run_id"`
	ChallengeSHA256       string   `json:"challenge_sha256"`
	ProverFamily          string   `json:"prover_family"`
	StrategistFamily      string   `json:"strategist_family"`
	ContributingFamilies  []string `json:"contributing_families"`
	Stage4Mode            string   `json:"stage_4_mode"`
	Status                string   `json:"status"`
	Authoritative         bool     `json:"authoritative"`
	LedgerHeadSeq         uint64   `json:"ledger_head_seq"`
	LedgerHeadSHA256      string   `json:"ledger_head_sha256"`
	RunMetaSHA256         string   `json:"run_meta_sha256"`
	GuardStateSHA256      string   `json:"guard_state_sha256"`
	ProofGraphSHA256      string   `json:"proof_graph_sha256"`
	FalsifyLogSHA256      string   `json:"falsify_log_sha256"`
	ObstructionsSHA256    string   `json:"obstructions_sha256"`
	LemmaVaultIndexSHA256 string   `json:"lemma_vault_index_sha256"`
	AuditReceiptSHA256    string   `json:"audit_receipt_sha256"`
	SimplifyReceiptSHA256 string   `json:"simplify_receipt_sha256"`
	CitationsTraceSHA256  string   `json:"citations_trace_sha256"`
	BarrierReportSHA256   string   `json:"barrier_report_sha256"`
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
	if !unique(families) || !slices.Contains(families, prover) {
		return false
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
		!validFamilies(a.SourceProverFamily, a.SourceContributingFamilies) || !hashes(a.ChallengeSHA256, a.AuditReceiptSHA256, a.RunMetaSHA256, a.GuardStateSHA256, a.SourceSolutionSHA256) {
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
