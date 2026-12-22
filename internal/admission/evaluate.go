package admission

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"time"

	"autoresearcher/internal/novelty"
)

const (
	ScorecardSchema  = "ar.admission.v1"
	Admitted         = "ADMIT"
	AdmittedMoonshot = "ADMIT_BOUNDED_MOONSHOT"
	Hold             = "HOLD"
	Reject           = "REJECT"
)

type Criterion struct {
	Score       int    `json:"score"`
	Rationale   string `json:"rationale"`
	EvidenceRef string `json:"evidence_ref"`
	RiskLevel   string `json:"risk_level,omitzero"`
}

type StructuredCriteria struct {
	ScientificImpact Criterion `json:"scientific_impact"`
	MathlibReadiness Criterion `json:"mathlib_readiness"`
	PublicationFit   Criterion `json:"publication_fit"`
	ScoopSafety      Criterion `json:"scoop_safety"`
}

func (c Criterion) validRisk() bool {
	switch c.RiskLevel {
	case "low":
		return c.Score >= 8 && c.Score <= 10
	case "medium":
		return c.Score >= 5 && c.Score <= 7
	case "high":
		return c.Score >= 0 && c.Score <= 4
	}
	return false
}

func (c StructuredCriteria) valid(root *os.Root) bool {
	if !c.ScoopSafety.validRisk() || c.ScientificImpact.RiskLevel != "" || c.MathlibReadiness.RiskLevel != "" || c.PublicationFit.RiskLevel != "" {
		return false
	}
	for _, v := range []Criterion{c.ScientificImpact, c.MathlibReadiness, c.PublicationFit, c.ScoopSafety} {
		if v.Score < 0 || v.Score > 10 || strings.TrimSpace(v.Rationale) == "" || !evidence(root, v.EvidenceRef) {
			return false
		}
	}
	return true
}

func evidence(root *os.Root, ref string) bool {
	// Only earlier artifacts may justify admission, never the scorecard or
	// problem itself, even if a prior run has already materialized them.
	stage, _, ok := strings.Cut(ref, "/")
	if !ok || ref == ScorecardPath || ref == ProblemPath {
		return false
	}
	switch stage {
	case "01_intake", "02_novelty", "03_falsify":
		_, err := read(root, ref, 32<<20)
		return err == nil
	}
	return false
}

// No clock, absolute paths or launch arguments in the replayable scorecard.
type Scorecard struct {
	SchemaVersion        string             `json:"schema_version"`
	RunID                string             `json:"run_id"`
	ProblemID            string             `json:"problem_id"`
	ProblemSHA256        string             `json:"problem_sha256"`
	SourceExtractsSHA256 string             `json:"source_extracts_sha256,omitzero"`
	Mode                 string             `json:"mode"`
	ProverFamily         string             `json:"prover_family"`
	NoveltyClearance     bool               `json:"novelty_clearance"`
	SpecIntegrity        bool               `json:"spec_integrity"`
	FalsifySignal        bool               `json:"falsify_signal"`
	StructuredCriteria   StructuredCriteria `json:"structured_criteria"`
	CriteriaValid        bool               `json:"criteria_valid"`
	BudgetValid          bool               `json:"budget_valid"`
	Sum                  int                `json:"sum"`
	HardFail             bool               `json:"hard_fail"`
	Verdict              string             `json:"verdict"`
	WorkerTemplate       string             `json:"worker_template"`
}

func (s Scorecard) Admitted() bool {
	return s.Verdict == Admitted || s.Verdict == AdmittedMoonshot
}

func (s *Scorecard) decide(p Problem) {
	c := s.StructuredCriteria
	impact, readiness := c.ScientificImpact.Score, c.MathlibReadiness.Score
	fit, safety := c.PublicationFit.Score, c.ScoopSafety.Score
	if s.CriteriaValid {
		s.Sum = impact + readiness + fit + safety
	}
	s.HardFail = !s.NoveltyClearance || !s.SpecIntegrity || !s.FalsifySignal || !s.CriteriaValid || p.WorkerTemplate() == ""
	switch {
	case s.HardFail:
		s.Verdict = Reject
	case !s.BudgetValid:
		s.Verdict = Hold
	case s.Mode == Standard && min(impact, readiness, fit, safety) >= 6 && s.Sum >= 30:
		s.Verdict = Admitted
	case s.Mode == Moonshot && impact >= 8:
		s.Verdict = AdmittedMoonshot
	default:
		s.Verdict = Hold
	}
	if s.Admitted() {
		s.WorkerTemplate = p.WorkerTemplate()
	}
}

type clearanceCheck func(novelty.ClearanceBundle, novelty.Policy, string) error

func live(b novelty.ClearanceBundle, policy novelty.Policy, family string) error {
	return novelty.VerifyClearance(b, policy, family, time.Now())
}

type intake struct {
	problem Problem
	policy  novelty.Policy
	source  []byte
}

func outside(dir, path string) bool {
	rel, err := filepath.Rel(dir, path)
	return err == nil && !filepath.IsLocal(rel)
}

// LoadExternalPolicy pins a trusted policy outside both the run and checkout.
func LoadExternalPolicy(runDir, policyPath string) (novelty.Policy, error) {
	runRoot, err := cleanPath(runDir)
	if err != nil {
		return novelty.Policy{}, err
	}
	path, err := cleanPath(policyPath)
	if err != nil || !outside(runRoot, path) {
		return novelty.Policy{}, errors.New("--clearance-policy must name an external, non-symlinked file")
	}
	policy, err := novelty.LoadPolicy(path)
	if err != nil {
		return novelty.Policy{}, fmt.Errorf("invalid --clearance-policy: %w", err)
	}
	return policy, nil
}

func readIntake(root *os.Root, policyPath string) (intake, error) {
	policy, err := LoadExternalPolicy(root.Name(), policyPath)
	if err != nil {
		return intake{}, err
	}
	return readIntakeWithPolicy(root, policy)
}

func readIntakeWithPolicy(root *os.Root, policy novelty.Policy) (intake, error) {
	p, err := loadProblem(root)
	if err != nil {
		return intake{}, err
	}
	src, err := read(root, ChallengePath, 32<<20)
	return intake{p, policy, src}, err
}

func (i intake) specBinding(root *os.Root) (string, bool) {
	if !i.problem.validFamilies(i.policy) || !specIntegrity(i.problem, i.source) {
		return "", false
	}
	return sourceIntegrity(root, i.problem)
}

func (i intake) validSpec(root *os.Root) bool {
	_, ok := i.specBinding(root)
	return ok
}

func (i intake) cleared(root *os.Root, verify clearanceCheck) bool {
	var b novelty.ClearanceBundle
	if decode(root, ClearancePath, 32<<20, &b) != nil {
		return false
	}
	m, err := i.problem.ToCandidateManifest()
	if err != nil || !reflect.DeepEqual(m, b.Manifest) || verify(b, i.policy, i.problem.ProverFamily) != nil {
		return false
	}
	v, err := novelty.Layer1Challenge(m, "", i.source)
	return err == nil && v.Verdict == novelty.Pass
}

// ValidateIntake checks Stage 1 without reading any novelty or proof artifacts.
func ValidateIntake(runDir, policyPath string) (Problem, error) {
	policy, err := LoadExternalPolicy(runDir, policyPath)
	if err != nil {
		return Problem{}, err
	}
	return ValidateIntakeWithPolicy(runDir, policy)
}

// ValidateIntakeWithPolicy checks Stage 1 against a policy already authenticated
// by LoadExternalPolicy or selected for read-only replay by ResolveArchivalPolicy.
func ValidateIntakeWithPolicy(runDir string, policy novelty.Policy) (Problem, error) {
	root, err := openDir(runDir)
	if err != nil {
		return Problem{}, err
	}
	defer root.Close()
	i, err := readIntakeWithPolicy(root, policy)
	if err != nil || !i.validSpec(root) || !i.problem.BudgetCap.Valid(i.problem.Mode) {
		return Problem{}, errors.New("invalid intake")
	}
	return i.problem, nil
}

func evaluate(root *os.Root, p Problem, policy novelty.Policy, verify clearanceCheck) (Scorecard, error) {
	data, err := novelty.Canonical(p)
	if err != nil {
		return Scorecard{}, err
	}
	src, err := read(root, ChallengePath, 32<<20)
	hasChallenge := err == nil
	i := intake{p, policy, src}
	extractsHash, valid := i.specBinding(root)
	s := Scorecard{
		SchemaVersion: ScorecardSchema, RunID: p.RunID, ProblemID: p.ProblemID, ProblemSHA256: sha(data),
		Mode: p.Mode, ProverFamily: p.ProverFamily, StructuredCriteria: p.StructuredCriteria,
		SpecIntegrity: hasChallenge && valid, SourceExtractsSHA256: extractsHash,
		NoveltyClearance: hasChallenge && i.cleared(root, verify),
		FalsifySignal:    validReceipt(root, p, policy), CriteriaValid: p.StructuredCriteria.valid(root),
		BudgetValid: p.BudgetCap.Valid(p.Mode),
	}
	s.decide(p)
	return s, nil
}

// Evaluate recomputes admission read-only with live clearance. A failed gate
// returns REJECT; an inaccessible run directory or invalid policy is an error.
func Evaluate(runDir, policyPath string) (Scorecard, error) {
	return evaluateDir(runDir, policyPath, live)
}

// EvaluateWithPolicy recomputes live admission using the active policy pinned
// at intake. Like Evaluate, this never resolves a historical clearance.
func EvaluateWithPolicy(runDir string, policy novelty.Policy) (Scorecard, error) {
	return evaluateWithPolicy(runDir, policy, live)
}

// EvaluateArchival is exclusively for historical pipeline-check AFTER verifying
// owner-signed ArchiveManifest v3 membership. It never writes or launches work.
func EvaluateArchival(runDir, policyPath string) (Scorecard, error) {
	policy, err := LoadExternalPolicy(runDir, policyPath)
	if err != nil {
		return Scorecard{}, err
	}
	if len(policy.PriorPolicies) != 0 {
		root, err := openDir(runDir)
		if err != nil {
			return Scorecard{}, err
		}
		defer root.Close()
		var b novelty.ClearanceBundle
		if err := decode(root, ClearancePath, 32<<20, &b); err != nil {
			return Scorecard{SchemaVersion: ScorecardSchema, Verdict: Reject, HardFail: true}, nil
		}
		policy, err = policy.ResolveArchivalPolicy(b)
		if err != nil {
			return Scorecard{SchemaVersion: ScorecardSchema, Verdict: Reject, HardFail: true}, nil
		}
	}
	return EvaluateArchivalWithPolicy(runDir, policy)
}

// EvaluateArchivalWithPolicy replays Stage 3 under the exact policy established
// at Stage 2. A swapped bundle cannot select another snapshot during replay.
func EvaluateArchivalWithPolicy(runDir string, policy novelty.Policy) (Scorecard, error) {
	return evaluateWithPolicy(runDir, policy, func(b novelty.ClearanceBundle, p novelty.Policy, family string) error {
		if b.Sweep.PolicySHA256 != p.Digest() {
			return errors.New("archival policy changed during admission")
		}
		return novelty.VerifyClearanceArchival(b, p, family)
	})
}

func evaluateDir(runDir, policyPath string, verify clearanceCheck) (Scorecard, error) {
	policy, err := LoadExternalPolicy(runDir, policyPath)
	if err != nil {
		return Scorecard{}, err
	}
	return evaluateWithPolicy(runDir, policy, verify)
}

func evaluateWithPolicy(runDir string, policy novelty.Policy, verify clearanceCheck) (Scorecard, error) {
	root, err := openDir(runDir)
	if err != nil {
		return Scorecard{}, err
	}
	defer root.Close()
	p, err := loadProblem(root)
	if err != nil {
		return Scorecard{SchemaVersion: ScorecardSchema, Verdict: Reject, HardFail: true}, nil
	}
	return evaluate(root, p, policy, verify)
}

// Admit is the only scorecard writer and cannot select archival verification.
func Admit(runDir, policyPath string) (Scorecard, error) {
	root, err := openDir(runDir)
	if err != nil {
		return Scorecard{}, err
	}
	defer root.Close()
	policy, err := LoadExternalPolicy(root.Name(), policyPath)
	if err != nil {
		return Scorecard{}, err
	}
	p, err := loadProblem(root)
	if err != nil {
		return Scorecard{}, fmt.Errorf("invalid %s: %w", ProblemPath, err)
	}
	s, err := evaluate(root, p, policy, live)
	if err != nil {
		return Scorecard{}, err
	}
	return s, publish(root, ScorecardPath, s)
}

// CheckScorecard compares the closed, canonical on-disk document to a freshly
// evaluated result. A scorecard supplied by a run is never an authority.
func CheckScorecard(runDir string, expected Scorecard) error {
	root, err := openDir(runDir)
	if err != nil {
		return err
	}
	defer root.Close()
	data, err := read(root, ScorecardPath, maxInput)
	var got Scorecard
	want, encErr := novelty.Canonical(expected)
	if err != nil || encErr != nil || novelty.Decode(data, &got) != nil || got.SchemaVersion != ScorecardSchema || !bytes.Equal(data, want) {
		return errors.New("invalid or stale admission scorecard")
	}
	return nil
}
