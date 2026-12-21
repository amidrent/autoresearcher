// Package paper defines the closed wire formats and deterministic checks shared
// by manuscript production, independent replay and the proof explorer.
package paper

// Every field is explicit: in particular, an omitted zero, false, empty list or
// empty prior digest must not decode as a signed assertion of that value.
const (
	ProofProfileSchema    = "ar.proof_profile.v1"
	ModeDecisionSchema    = "ar.mode_decision.v1"
	BibVerificationSchema = "ar.bib_verification.v1"
	PDFVisualLintSchema   = "ar.pdf_visual_lint.v1"
	BuildMetaV2Schema     = "ar.paper_build.v2"
	Contour0ReceiptSchema = "ar.contour0_receipt.v1"
	StatementAuditSchema  = "ar.statement_audit.v1"
	AStarAuditSchema      = "ar.a_star_audit.v1"
	EditorAuditSchema     = "ar.editor_audit.v1"
	PCReviewSchema        = "ar.pc_review.v1"
	RebuttalDeltaSchema   = "ar.rebuttal_delta.v1"
	Contour0AttemptSchema = "ar.contour0_attempt.v1"
	RoundCheckpointSchema = "ar.round_checkpoint.v1"
	RoundReceiptSchema    = "ar.round_receipt.v1"
	PCDecisionSchema      = "ar.pc_decision.v1"
	PaperStateSchema      = "ar.paper_state.v1"
	OwnerOverrideSchema   = "ar.owner_override.v1"
)

type ProofProfile struct {
	SchemaVersion      string            `json:"schema_version"`
	AuditReceiptSHA256 string            `json:"audit_receipt_sha256"`
	ChallengeSHA256    string            `json:"challenge_sha256"`
	TargetDecl         string            `json:"target_decl"`
	ResolvedProofDecl  string            `json:"resolved_proof_decl"`
	ModuleCount        int               `json:"module_count"`
	DeclarationCounts  DeclarationCounts `json:"declaration_counts"`
	DAGMetrics         DAGMetrics        `json:"dag_metrics"`
	TacticMetrics      TacticMetrics     `json:"tactic_metrics"`
	Declarations       []LeanDecl        `json:"declarations"`
}

type DeclarationCounts struct {
	Total       int `json:"total"`
	Theorems    int `json:"theorems"`
	Lemmas      int `json:"lemmas"`
	Definitions int `json:"definitions"`
	Abbrevs     int `json:"abbrevs"`
	Structures  int `json:"structures"`
	Inductives  int `json:"inductives"`
	Instances   int `json:"instances"`
	Private     int `json:"private"`
	Protected   int `json:"protected"`
}

type DAGMetrics struct {
	NodeCount          int     `json:"node_count"`
	EdgeCount          int     `json:"edge_count"`
	MaxDepDepth        int     `json:"max_dep_depth"`
	AvgBranchingFactor float64 `json:"avg_branching_factor"`
	MaxBranchingFactor int     `json:"max_branching_factor"`
	LeafLemmaCount     int     `json:"leaf_lemma_count"`
	TargetFanIn        int     `json:"target_fan_in"`
}

type TacticMetrics struct {
	TotalTacticSteps     int               `json:"total_tactic_steps"`
	DecisionTacticSteps  int               `json:"decision_tactic_steps"`
	DecisionTacticRatio  float64           `json:"decision_tactic_ratio"`
	DecisionBreakdown    DecisionBreakdown `json:"decision_breakdown"`
	AlgebraicTacticSteps int               `json:"algebraic_tactic_steps"`
	StructuredProofSteps int               `json:"structured_proof_steps"`
	CaseSplitCount       int               `json:"case_split_count"`
	CalcBlockCount       int               `json:"calc_block_count"`
}

type DecisionBreakdown struct {
	Decide       int `json:"decide"`
	Omega        int `json:"omega"`
	BVDecide     int `json:"bv_decide"`
	NativeDecide int `json:"native_decide"`
}

// File is run-relative. Name and Dependencies are fully qualified source
// names, not compiler-generated names for private declarations.
type LeanDecl struct {
	Name                  string   `json:"name"`
	Kind                  string   `json:"kind"`
	Visibility            string   `json:"visibility"`
	File                  string   `json:"file"`
	LineStart             int      `json:"line_start"`
	LineEnd               int      `json:"line_end"`
	Signature             string   `json:"signature"`
	Dependencies          []string `json:"dependencies"`
	RecursiveDependencies []string `json:"recursive_dependencies"`
	DepDepth              int      `json:"dep_depth"`
}

type ModeDecision struct {
	SchemaVersion           string          `json:"schema_version"`
	ProofProfileSHA256      string          `json:"proof_profile_sha256"`
	VenueProfile            string          `json:"venue_profile"`
	Family                  string          `json:"family"`
	Model                   string          `json:"model"`
	SessionID               string          `json:"session_id"`
	Mode                    string          `json:"mode"`
	Rationale               string          `json:"rationale"`
	ProofAllocation         ProofAllocation `json:"proof_allocation"`
	DowngradeCount          int             `json:"downgrade_count"`
	PreviousMode            string          `json:"previous_mode"`
	PriorModeDecisionSHA256 string          `json:"prior_mode_decision_sha256"`
	C3ReviewSHA256          string          `json:"c3_review_sha256"`
}

type ProofAllocation struct {
	MainText  []string `json:"main_text"`
	Appendix  []string `json:"appendix"`
	Blueprint []string `json:"blueprint"`
}

type ModeDecisionEnvelope struct {
	Decision  ModeDecision `json:"decision"`
	Signature []byte       `json:"signature"`
}

type BibVerification struct {
	SchemaVersion        string                    `json:"schema_version"`
	PaperTeXSHA256       string                    `json:"paper_tex_sha256"`
	ReferencesBibSHA256  string                    `json:"references_bib_sha256"`
	SourceExtractsSHA256 string                    `json:"source_extracts_sha256"`
	Entries              map[string]BibEntryResult `json:"entries"`
	Occurrences          []CitationOccurrence      `json:"occurrences"`
	Findings             []Contour0Finding         `json:"findings"`
}

type BibEntryResult struct {
	BibKey               string               `json:"bib_key"`
	CanonicalID          string               `json:"canonical_id"`
	Registry             string               `json:"registry"`
	Title                string               `json:"title"`
	Authors              []string             `json:"authors"`
	Year                 int                  `json:"year"`
	Abstract             string               `json:"abstract"`
	TitleJaccard         float64              `json:"title_jaccard"`
	Verified             bool                 `json:"verified"`
	ExtractSourceBinding ExtractSourceBinding `json:"extract_source_binding"`
}

type ExtractSourceBinding struct {
	CanonicalID     string `json:"canonical_id"`
	SourcePDFSHA256 string `json:"source_pdf_sha256"`
	VerifiedPages   []int  `json:"verified_pages"`
}

type CitationOccurrence struct {
	OccurrenceID   string `json:"occurrence_id"`
	BibKey         string `json:"bib_key"`
	TeXLine        int    `json:"tex_line"`
	ContextSnippet string `json:"context_snippet"`
}

type PDFVisualLint struct {
	SchemaVersion      string            `json:"schema_version"`
	PaperTeXSHA256     string            `json:"paper_tex_sha256"`
	PaperPDFSHA256     string            `json:"paper_pdf_sha256"`
	PageCount          int               `json:"page_count"`
	Pages              []PageRender      `json:"pages"`
	ChkTeXErrorCount   int               `json:"chktex_error_count"`
	ChkTeXWarningCount int               `json:"chktex_warning_count"`
	RasterImageCount   int               `json:"raster_image_count"`
	MarginViolations   int               `json:"margin_violations"`
	TextOverlapCount   int               `json:"text_overlap_count"`
	Findings           []Contour0Finding `json:"findings"`
}

type PageRender struct {
	Page   int    `json:"page"`
	Path   string `json:"path"`
	SHA256 string `json:"sha256"`
}

type Contour0Code string

const (
	C0ChkTeXWarn                Contour0Code = "C0_CHKTEX_WARN"
	C0ChkTeXError               Contour0Code = "C0_CHKTEX_ERROR"
	C0LaTeXCompileError         Contour0Code = "C0_LATEX_COMPILE_ERROR"
	C0LaTeXUndefRef             Contour0Code = "C0_LATEX_UNDEF_REF"
	C0LaTeXUndefCite            Contour0Code = "C0_LATEX_UNDEF_CITE"
	C0LaTeXMultiplyDef          Contour0Code = "C0_LATEX_MULTIPLY_DEF"
	C0LaTeXMissingChar          Contour0Code = "C0_LATEX_MISSING_CHAR"
	C0LaTeXUnsupportedEnv       Contour0Code = "C0_LATEX_UNSUPPORTED_ENV"
	C0LaTeXOverfullMajor        Contour0Code = "C0_LATEX_OVERFULL_MAJOR"
	C0LaTeXOverfullMicro        Contour0Code = "C0_LATEX_OVERFULL_MICRO"
	C0RasterTeX                 Contour0Code = "C0_RASTER_TEX"
	C0RasterPDF                 Contour0Code = "C0_RASTER_PDF"
	C0MarginOutOfBounds         Contour0Code = "C0_MARGIN_OUT_OF_BOUNDS"
	C0TextOverlap               Contour0Code = "C0_TEXT_OVERLAP"
	C0BibInline                 Contour0Code = "C0_BIB_INLINE"
	C0BibPhantom                Contour0Code = "C0_BIB_PHANTOM"
	C0BibMismatch               Contour0Code = "C0_BIB_MISMATCH"
	C0BibConflict               Contour0Code = "C0_BIB_CONFLICT"
	C0BibInvalid                Contour0Code = "C0_BIB_INVALID"
	C0TableUnauthorizedProducer Contour0Code = "C0_TABLE_UNAUTHORIZED_PRODUCER"
	C0TableCheckFail            Contour0Code = "C0_TABLE_CHECK_FAIL"
	C0DefenseInvalid            Contour0Code = "C0_DEFENSE_INVALID"
	C0SecretLeak                Contour0Code = "C0_SECRET_LEAK"
)

type Contour0Finding struct {
	FindingID  string       `json:"finding_id"`
	Code       Contour0Code `json:"code"`
	Severity   string       `json:"severity"`
	OverfullPt float64      `json:"overfull_pt"`
	Location   string       `json:"location"`
	Detail     string       `json:"detail"`
}

type BuildMetaV2 struct {
	SchemaVersion         string         `json:"schema_version"`
	VenueProfile          string         `json:"venue_profile"`
	PaperTeXSHA256        string         `json:"paper_tex_sha256"`
	ReferencesBibSHA256   string         `json:"references_bib_sha256"`
	PaperPDFSHA256        string         `json:"paper_pdf_sha256"`
	ClaimMapSHA256        string         `json:"claim_map_sha256"`
	TableMetricsSHA256    string         `json:"table_metrics_sha256"`
	DefenseRUSHA256       string         `json:"defense_ru_sha256"`
	SourceExtractsSHA256  string         `json:"source_extracts_sha256"`
	ProofProfileSHA256    string         `json:"proof_profile_sha256"`
	ModeDecisionSHA256    string         `json:"mode_decision_sha256"`
	BibVerificationSHA256 string         `json:"bib_verification_sha256"`
	PDFVisualLintSHA256   string         `json:"pdf_visual_lint_sha256"`
	ExplorerDraftSHA256   string         `json:"explorer_draft_sha256"`
	FigureInputs          []FigureInput  `json:"figure_inputs"`
	TableChecks           []TableCheckV2 `json:"table_checks"`
}

type FigureInput struct {
	Path   string `json:"path"`
	SHA256 string `json:"sha256"`
}

type TableAuthority string

const (
	BuiltinGo            TableAuthority = "builtin_go"
	Stage3FalsifyOracle  TableAuthority = "stage3_falsify_oracle"
	AroBenchOracle       TableAuthority = "aro_bench_oracle"
	AroBenchScript                      = "scripts/ar-aro-bench.py"
	AroBenchScriptSHA256                = "551eb07e61ba6f7acf5a6db29d3b4f397e4554ac952aaa8f961a35609e59487c"
)

// IsAuthorizedAroBenchSHA256 is independent of the checkout and replay receipts.
func IsAuthorizedAroBenchSHA256(sha string) bool { return sha == AroBenchScriptSHA256 }

type TableCheckV2 struct {
	Authority      TableAuthority `json:"authority"`
	Producer       string         `json:"producer"`
	ProducerScript string         `json:"producer_script"`
	ScriptSHA256   string         `json:"script_sha256"`
	MetricsPath    string         `json:"metrics_path"`
	MetricsSHA256  string         `json:"metrics_sha256"`
	Label          string         `json:"label"`
}

type Contour0Receipt struct {
	SchemaVersion          string              `json:"schema_version"`
	RunID                  string              `json:"run_id"`
	Round                  int                 `json:"round"`
	BuildMetaSHA256        string              `json:"build_meta_sha256"`
	C0AttemptSHA256        string              `json:"c0_attempt_sha256"`
	C0Status               string              `json:"c0_status"`
	TableReplays           []TableReplayRecord `json:"table_replays"`
	SecretRedactionChecked bool                `json:"secret_redaction_checked"`
	Pages                  []PageRender        `json:"pages"`
}

type TableReplayRecord struct {
	Authority              TableAuthority `json:"authority"`
	Producer               string         `json:"producer"`
	Label                  string         `json:"label"`
	ScriptSHA256           string         `json:"script_sha256"`
	MetricsSHA256          string         `json:"metrics_sha256"`
	OptimizedMetricsSHA256 string         `json:"optimized_metrics_sha256"`
}

type Contour0Envelope struct {
	Receipt   Contour0Receipt `json:"receipt"`
	Signature []byte          `json:"signature"`
}

// Deliberately comparable: build_meta binds the figure and table inventories,
// contour0_receipt binds the ordered page renders and replay records.
type ReviewBindingsV2 struct {
	RunID                    string `json:"run_id"`
	Round                    int    `json:"round"`
	VenueProfile             string `json:"venue_profile"`
	AuditReceiptSHA256       string `json:"audit_receipt_sha256"`
	ChallengeSHA256          string `json:"challenge_sha256"`
	PaperTeXSHA256           string `json:"paper_tex_sha256"`
	ReferencesBibSHA256      string `json:"references_bib_sha256"`
	PaperPDFSHA256           string `json:"paper_pdf_sha256"`
	ClaimMapSHA256           string `json:"claim_map_sha256"`
	TableMetricsSHA256       string `json:"table_metrics_sha256"`
	DefenseRUSHA256          string `json:"defense_ru_sha256"`
	SourceExtractsSHA256     string `json:"source_extracts_sha256"`
	CitationsTraceSHA256     string `json:"citations_trace_sha256,omitzero"`
	ProofProfileSHA256       string `json:"proof_profile_sha256"`
	ModeDecisionSHA256       string `json:"mode_decision_sha256"`
	BibVerificationSHA256    string `json:"bib_verification_sha256"`
	PDFVisualLintSHA256      string `json:"pdf_visual_lint_sha256"`
	ExplorerDraftSHA256      string `json:"explorer_draft_sha256"`
	BuildMetaSHA256          string `json:"build_meta_sha256"`
	Contour0ReceiptSHA256    string `json:"contour0_receipt_sha256"`
	PriorRoundReceiptSHA256  string `json:"prior_round_receipt_sha256"`
	PriorRebuttalDeltaSHA256 string `json:"prior_rebuttal_delta_sha256"`
}

type ResolutionStatus string

const (
	Closed                ResolutionStatus = "CLOSED"
	Waived                ResolutionStatus = "WAIVED"
	SupersededByDowngrade ResolutionStatus = "SUPERSEDED_BY_DOWNGRADE"
	Open                  ResolutionStatus = "OPEN"
	Regressed             ResolutionStatus = "REGRESSED"
)

type PriorFindingResolution struct {
	PriorRound              int              `json:"prior_round"`
	FindingID               string           `json:"finding_id"`
	FindingSHA256           string           `json:"finding_sha256"`
	Status                  ResolutionStatus `json:"status"`
	Rationale               string           `json:"rationale"`
	AuthorizingWaiverSHA256 string           `json:"authorizing_waiver_sha256"`
}

type StatementAudit struct {
	SchemaVersion           string                    `json:"schema_version"`
	Entries                 []StatementAuditEntry     `json:"entries"`
	CitationSemantics       []CitationOccurrenceAudit `json:"citation_semantics"`
	PriorFindingResolutions []PriorFindingResolution  `json:"prior_finding_resolutions"`
	Verdict                 string                    `json:"verdict"`
}

type StatementAuditEntry struct {
	FindingID          string `json:"finding_id"`
	TeXLabel           string `json:"tex_label"`
	LeanDecl           string `json:"lean_decl"`
	LeanFile           string `json:"lean_file"`
	LeanLineStart      int    `json:"lean_line_start"`
	LeanLineEnd        int    `json:"lean_line_end"`
	HypothesesMatch    bool   `json:"hypotheses_match"`
	QuantifiersMatch   bool   `json:"quantifiers_match"`
	ConstantsMatch     bool   `json:"constants_match"`
	VacuousnessCheck   string `json:"vacuousness_check"`
	VacuousnessWitness string `json:"vacuousness_witness"`
	Severity           string `json:"severity"`
	Verdict            string `json:"verdict"`
}

type CitationOccurrenceAudit struct {
	FindingID       string `json:"finding_id"`
	OccurrenceID    string `json:"occurrence_id"`
	BibKey          string `json:"bib_key"`
	TeXLine         int    `json:"tex_line"`
	ClaimedFact     string `json:"claimed_fact"`
	EvidenceQuote   string `json:"evidence_quote"`
	CitationRole    string `json:"citation_role"`
	SourcePDFSHA256 string `json:"source_pdf_sha256"`
	PhysicalPage    int    `json:"physical_page"`
	SemanticStatus  string `json:"semantic_status"`
}

type PageVisualCheck struct {
	Page       int    `json:"page"`
	PageSHA256 string `json:"page_sha256"`
	Verdict    string `json:"verdict"`
	Detail     string `json:"detail"`
}

type AStarFinding struct {
	FindingID string `json:"finding_id"`
	Category  string `json:"category"`
	Severity  string `json:"severity"`
	Location  string `json:"location"`
	Detail    string `json:"detail"`
}

type AStarAudit struct {
	SchemaVersion             string                   `json:"schema_version"`
	PageVisualChecks          []PageVisualCheck        `json:"page_visual_checks"`
	Findings                  []AStarFinding           `json:"findings"`
	SignificanceBelowVenueBar bool                     `json:"significance_below_venue_bar"`
	PriorFindingResolutions   []PriorFindingResolution `json:"prior_finding_resolutions"`
	Verdict                   string                   `json:"verdict"`
}

type EditorFinding struct {
	FindingID string `json:"finding_id"`
	Severity  string `json:"severity"`
	Location  string `json:"location"`
	Detail    string `json:"detail"`
}

type EditorAudit struct {
	SchemaVersion           string                   `json:"schema_version"`
	PageVisualChecks        []PageVisualCheck        `json:"page_visual_checks"`
	Findings                []EditorFinding          `json:"findings"`
	PriorFindingResolutions []PriorFindingResolution `json:"prior_finding_resolutions"`
	Verdict                 string                   `json:"verdict"`
	DowngradeTo             string                   `json:"downgrade_to"`
}

type PCReviewEnvelope struct {
	SchemaVersion          string           `json:"schema_version"`
	Role                   string           `json:"role"`
	Round                  int              `json:"round"`
	Family                 string           `json:"family"`
	Model                  string           `json:"model"`
	SessionID              string           `json:"session_id"`
	Bindings               ReviewBindingsV2 `json:"bindings"`
	Verdict                string           `json:"verdict"`
	ReportSHA256           string           `json:"report_sha256"`
	StructuredOutputSHA256 string           `json:"structured_output_sha256"`
	StructuredOutputSchema string           `json:"structured_output_schema"`
	Signature              []byte           `json:"signature"`
}

type RebuttalDelta struct {
	SchemaVersion           string               `json:"schema_version"`
	RunID                   string               `json:"run_id"`
	PriorRound              int                  `json:"prior_round"`
	Round                   int                  `json:"round"`
	PriorRoundReceiptSHA256 string               `json:"prior_round_receipt_sha256"`
	PriorPaperTeXSHA256     string               `json:"prior_paper_tex_sha256"`
	PaperTeXSHA256          string               `json:"paper_tex_sha256"`
	TeXDiffSHA256           string               `json:"tex_diff_sha256"`
	ReportSHA256            string               `json:"report_sha256"`
	Entries                 []RebuttalDeltaEntry `json:"entries"`
}

type RebuttalDeltaEntry struct {
	Contour       int    `json:"contour"`
	FindingID     string `json:"finding_id"`
	FindingSHA256 string `json:"finding_sha256"`
	Response      string `json:"response"`
	Location      string `json:"location"`
}

type Contour0AttemptReceipt struct {
	SchemaVersion     string            `json:"schema_version"`
	RunID             string            `json:"run_id"`
	Round             int               `json:"round"`
	Attempt           int               `json:"attempt"`
	PrevAttemptSHA256 string            `json:"prev_attempt_sha256"`
	InputSHA256       map[string]string `json:"input_sha256"`
	Status            string            `json:"status"`
	Findings          []Contour0Finding `json:"findings"`
	Signature         []byte            `json:"signature"`
}

type RoundCheckpoint struct {
	SchemaVersion           string `json:"schema_version"`
	RunID                   string `json:"run_id"`
	Round                   int    `json:"round"`
	Sequence                int    `json:"sequence"`
	Event                   string `json:"event"`
	ExecutedContours        []int  `json:"executed_contours"`
	UnexecutedContours      []int  `json:"unexecuted_contours"`
	PrevCheckpointSHA256    string `json:"prev_checkpoint_sha256"`
	BuildMetaSHA256         string `json:"build_meta_sha256"`
	C0AttemptSHA256         string `json:"c0_attempt_sha256"`
	Contour0ReceiptSHA256   string `json:"contour0_receipt_sha256"`
	ReviewSHA256            string `json:"review_sha256"`
	AuthorizingWaiverSHA256 string `json:"authorizing_waiver_sha256"`
	Signature               []byte `json:"signature"`
}

type RoundReceipt struct {
	SchemaVersion           string `json:"schema_version"`
	RunID                   string `json:"run_id"`
	Round                   int    `json:"round"`
	PrevRoundReceiptSHA256  string `json:"prev_round_receipt_sha256"`
	CheckpointSHA256        string `json:"checkpoint_sha256"`
	BuildMetaSHA256         string `json:"build_meta_sha256"`
	ExecutedContours        []int  `json:"executed_contours"`
	UnexecutedContours      []int  `json:"unexecuted_contours"`
	DowngradeAppliedInRound bool   `json:"downgrade_applied_in_round"`
	NextAction              string `json:"next_action"`
	Signature               []byte `json:"signature"`
}

// RejectedAtContour is -1 for a non-rejection: zero is a real contour.
type PCDecision struct {
	SchemaVersion           string            `json:"schema_version"`
	RunID                   string            `json:"run_id"`
	Sequence                int               `json:"sequence"`
	Round                   int               `json:"round"`
	Outcome                 string            `json:"outcome"`
	RejectedAtContour       int               `json:"rejected_at_contour"`
	Waivable                bool              `json:"waivable"`
	ExecutedContours        []int             `json:"executed_contours"`
	UnexecutedContours      []int             `json:"unexecuted_contours"`
	PrevDecisionSHA256      string            `json:"prev_decision_sha256"`
	AuthorizingWaiverSHA256 string            `json:"authorizing_waiver_sha256"`
	CheckpointSHA256        string            `json:"checkpoint_sha256"`
	RoundReceiptSHA256      string            `json:"round_receipt_sha256"`
	BuildMetaSHA256         string            `json:"build_meta_sha256"`
	ExplorerHTMLSHA256      string            `json:"explorer_html_sha256"`
	PromotedSHA256          map[string]string `json:"promoted_sha256"`
	Signature               []byte            `json:"signature"`
}

// PaperState is a resume hint, never a replacement for signed history.
type PaperState struct {
	SchemaVersion    string `json:"schema_version"`
	RunID            string `json:"run_id"`
	VenueProfile     string `json:"venue_profile"`
	MaxRounds        int    `json:"max_rounds"`
	Round            int    `json:"round"`
	Attempt          int    `json:"attempt"`
	DowngradeCount   int    `json:"downgrade_count"`
	NextAction       string `json:"next_action"`
	CheckpointSHA256 string `json:"checkpoint_sha256"`
	DecisionSHA256   string `json:"decision_sha256"`
}

type OwnerOverride struct {
	SchemaVersion        string              `json:"schema_version"`
	RunID                string              `json:"run_id"`
	Round                int                 `json:"round"`
	TargetArtifactSHA256 string              `json:"target_artifact_sha256"`
	AuditReceiptSHA256   string              `json:"audit_receipt_sha256"`
	BuildMetaSHA256      string              `json:"build_meta_sha256"`
	PaperTeXSHA256       string              `json:"paper_tex_sha256"`
	PaperPDFSHA256       string              `json:"paper_pdf_sha256"`
	OverriddenFindings   []OverriddenFinding `json:"overridden_findings"`
	TargetOutcome        string              `json:"target_outcome"`
	Rationale            string              `json:"rationale"`
	SignedAtUTC          string              `json:"signed_at_utc"`
}

type OverriddenFinding struct {
	Contour       int    `json:"contour"`
	FindingID     string `json:"finding_id"`
	FindingCode   string `json:"finding_code"`
	FindingSHA256 string `json:"finding_sha256"`
}

type OwnerOverrideEnvelope struct {
	Override       OwnerOverride `json:"override"`
	OwnerSignature []byte        `json:"owner_signature"`
}
