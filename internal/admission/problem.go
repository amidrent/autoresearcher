package admission

import (
	"errors"
	"os"
	"reflect"
	"regexp"
	"strings"
	"unicode/utf8"

	sources "autoresearcher/internal/intake/evidence"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
)

const (
	ProblemSchema = "ar.run.problem.v1"
	Standard      = "STANDARD"
	Moonshot      = "BOUNDED_MOONSHOT"
)

type Problem struct {
	SchemaVersion       string             `json:"schema_version"`
	RunID               string             `json:"run_id"`
	Title               string             `json:"title"`
	Statement           string             `json:"statement"`
	Mode                string             `json:"mode"`
	DomainProfile       string             `json:"domain_profile"`
	Track               string             `json:"track"`
	ProblemID           string             `json:"problem_id"`
	ExecutionKind       string             `json:"execution_kind"`
	ProverFamily        string             `json:"prover_family"`
	ProverModel         string             `json:"prover_model"`
	ReviewerFamily      string             `json:"reviewer_family"`
	RefereeFamily       string             `json:"referee_family"`
	TargetDecl          string             `json:"target_decl"`
	ChallengeDecl       string             `json:"challenge_decl"`
	ChallengeFile       string             `json:"challenge_file"`
	ChallengeSHA256     string             `json:"challenge_sha256"`
	CanonicalParams     map[string]any     `json:"canonical_params"`
	ParentDOIs          []string           `json:"parent_dois"`
	PublicSearchTerms   []string           `json:"public_search_terms"`
	ExplicitGitHubRepos []string           `json:"explicit_github_repos"`
	PublicBenchmark     bool               `json:"public_benchmark"`
	AllowColabProver    *bool              `json:"allow_colab_prover,omitzero"`
	PrivateSource       *bool              `json:"private_source,omitzero"`
	Comparators         []Comparator       `json:"comparators"`
	TargetVenue         string             `json:"target_venue"`
	BudgetCap           BudgetCap          `json:"budget_cap"`
	StructuredCriteria  StructuredCriteria `json:"structured_criteria"`
}

var (
	ErrColabExplicitlyDenied           = errors.New("intake explicitly denies Colab")
	ErrColabPrivateRequiresIntakeOptIn = errors.New("private Colab use requires explicit intake opt-in")
	errConflictingSource               = errors.New("private source cannot be a public benchmark")
)

type ColabAuthDecision struct {
	Allowed bool
	Source  string
}

func (p Problem) IsPrivateSource() bool { return p.PrivateSource != nil && *p.PrivateSource }

// ResolveColabAuth keeps an omitted decision distinct from an explicit veto.
func ResolveColabAuth(p Problem, cliAllow bool) (ColabAuthDecision, error) {
	switch {
	case p.IsPrivateSource() && p.PublicBenchmark:
		return ColabAuthDecision{}, errConflictingSource
	case p.AllowColabProver != nil && *p.AllowColabProver:
		return ColabAuthDecision{true, "intake_opt_in"}, nil
	case p.AllowColabProver != nil:
		if cliAllow {
			return ColabAuthDecision{}, ErrColabExplicitlyDenied
		}
		return ColabAuthDecision{false, "intake_denied"}, nil
	case p.IsPrivateSource():
		if cliAllow {
			return ColabAuthDecision{}, ErrColabPrivateRequiresIntakeOptIn
		}
		return ColabAuthDecision{false, "private_default_denied"}, nil
	case cliAllow:
		return ColabAuthDecision{true, "cli_flag"}, nil
	default:
		return ColabAuthDecision{false, "default_denied"}, nil
	}
}

type Comparator struct {
	Citation       string `json:"citation"`
	DOI            string `json:"doi"`
	BaselineResult string `json:"baseline_result"`
}

type BudgetCap struct {
	MaxWallMinutes               int  `json:"max_wall_minutes"`
	MaxWaves                     int  `json:"max_waves"`
	StallWaves                   int  `json:"stall_waves"`
	RequireBarrierArtifactOnStop bool `json:"require_barrier_artifact_on_stop"`
}

func (b BudgetCap) Valid(mode string) bool {
	if b.MaxWallMinutes < 1 || b.MaxWaves < 1 || b.StallWaves < 1 {
		return false
	}
	switch mode {
	case Standard:
		return b.MaxWallMinutes <= 240 && b.MaxWaves <= 8 && b.StallWaves <= 2
	case Moonshot:
		return b.MaxWallMinutes <= 90 && b.MaxWaves <= 3 && b.StallWaves == 1 && b.RequireBarrierArtifactOnStop
	}
	return false
}

// WorkerTemplate is a frozen scorecard label, not a template path or launch argument.
func (p Problem) WorkerTemplate() string {
	switch p.ProverFamily {
	case "openai":
		return "pi-astra-persist"
	case "google":
		return "pi-neon-persist"
	case "deepseek":
		if p.Mode == Standard {
			return "pi-deepseek-persist"
		}
	}
	return ""
}

func (p Problem) validFamilies(policy novelty.Policy) bool {
	return p.WorkerTemplate() != "" && policy.ModelToFamily(p.ProverModel) == p.ProverFamily &&
		policy.RedTeamPubs[p.ReviewerFamily] != nil && p.ReviewerFamily != p.ProverFamily &&
		policy.RedTeamPubs[p.RefereeFamily] != nil && p.RefereeFamily != p.ProverFamily
}

const namePattern = `[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*`

var leanName = regexp.MustCompile(`^` + namePattern + `$`)

// ToCandidateManifest constructs exactly the Lean parameters used by
// verifier.Options.Preflight. Do not copy arbitrary caller-provided parameters.
func (p Problem) ToCandidateManifest() (novelty.CandidateManifest, error) {
	params := map[string]any{}
	if p.ChallengeDecl != "" {
		if !leanName.MatchString(p.ChallengeDecl) {
			return novelty.CandidateManifest{}, errors.New("invalid challenge declaration")
		}
		params["challenge_decl"] = p.ChallengeDecl
	}
	if p.ExecutionKind != novelty.Lean || !reflect.DeepEqual(p.CanonicalParams, params) {
		return novelty.CandidateManifest{}, errors.New("invalid Lean execution parameters")
	}
	m := novelty.CandidateManifest{
		SchemaVersion: "ar.candidate.v2", ProblemID: p.ProblemID, Title: p.Title, Statement: p.Statement,
		Track: p.Track, DomainProfile: p.DomainProfile, ExecutionKind: p.ExecutionKind,
		TargetDecl: p.TargetDecl, ChallengeSHA256: p.ChallengeSHA256, CanonicalParams: params,
		PublicSearchTerms: append([]string{}, p.PublicSearchTerms...), PublicBenchmark: p.PublicBenchmark,
		ParentWorkDOIs: append([]string{}, p.ParentDOIs...), ExplicitGitHubRepos: append([]string{}, p.ExplicitGitHubRepos...),
		Bounds: []novelty.Bound{},
	}
	return m, m.Validate()
}

func loadProblem(root *os.Root) (Problem, error) {
	var p Problem
	if err := decode(root, ProblemPath, maxInput, &p); err != nil {
		return Problem{}, err
	}
	if err := p.Validate(); err != nil {
		return Problem{}, err
	}
	return p, nil
}

func (p Problem) Validate() error {
	if p.SchemaVersion != ProblemSchema || p.ChallengeFile != ChallengePath || p.Mode != Standard && p.Mode != Moonshot {
		return errors.New("invalid problem schema, challenge path or mode")
	}
	if p.IsPrivateSource() && p.PublicBenchmark {
		return errConflictingSource
	}
	for _, s := range []string{p.RunID, p.Title, p.Statement, p.TargetVenue} {
		if strings.TrimSpace(s) == "" {
			return errors.New("missing problem metadata")
		}
	}
	_, err := p.ToCandidateManifest()
	return err
}

// LoadProblem decodes the closed intake schema; it does not authorize work.
func LoadProblem(runDir string) (Problem, error) {
	root, err := openDir(runDir)
	if err != nil {
		return Problem{}, err
	}
	defer root.Close()
	return loadProblem(root)
}

// A universe binder (foo.{u}) is not a component of the declaration name.
var declaration = regexp.MustCompile(`^(?:@\[[^]]+\]\s+)*(?:(?:public|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|opaque)\s+(` + namePattern + `)(?:\.\{|\s|:|\(|\{|\[|$)`)

// The verifier intentionally retains executable interpolation bodies to scan
// for forbidden terms. They cannot introduce top-level commands. Mask them
// here, ignoring nested quote delimiters until the matching brace closes.
func declarationText(src string) string {
	clean := []byte(verifier.StripLeanCommentsAndStrings(src))
	quoted, depth := false, 0
	for i, ch := range clean {
		if !quoted {
			quoted = ch == '"'
			continue
		}
		clean[i] = ' '
		switch ch {
		case '{':
			depth++
		case '}':
			if depth > 0 {
				depth--
			}
		case '"':
			quoted = depth != 0
		}
	}
	return string(clean)
}

type leanScope struct {
	name      string
	namespace bool
}

type leanScopes []leanScope

func (s leanScopes) qualify(name string) string {
	var prefix strings.Builder
	for _, frame := range s {
		if frame.namespace {
			prefix.WriteString(frame.name)
			prefix.WriteByte('.')
		}
	}
	return prefix.String() + name
}

// namespace A.B introduces two scopes: end B leaves A, end A.B closes both.
func (s *leanScopes) close(label string) bool {
	parts := strings.Split(label, ".")
	for j := len(parts) - 1; j >= 0; j-- {
		n := len(*s)
		if n == 0 || label != "" && (*s)[n-1].name != parts[j] {
			return false
		}
		*s = (*s)[:n-1]
	}
	return true
}

func (s *leanScopes) command(words []string) bool {
	if words[0] == "noncomputable" {
		if len(words) < 2 || words[1] != "section" {
			return true
		}
		words = words[1:]
	}
	var label string
	if len(words) > 1 {
		label = words[1]
	}
	switch words[0] {
	case "namespace":
		if len(words) != 2 {
			return false
		}
		for _, name := range strings.Split(label, ".") {
			*s = append(*s, leanScope{name: name, namespace: true})
		}
	case "section":
		*s = append(*s, leanScope{name: label})
	case "end":
		return s.close(label)
	}
	return true
}

// Match exactly one goal using auditor.lean's explicit/fallback namespace rules.
func declares(src string, p Problem) bool {
	goal := p.ChallengeDecl
	implicit := !strings.Contains(goal, ".")
	if goal == "" {
		goal = p.TargetDecl
	}
	var scopes leanScopes
	matches := 0
	for line := range strings.SplitSeq(declarationText(src), "\n") {
		line = strings.TrimSpace(line)
		if m := declaration.FindStringSubmatch(line); m != nil {
			name := scopes.qualify(m[1])
			if name == goal || implicit && name == "Challenge."+goal {
				matches++
			}
		} else if words := strings.Fields(line); len(words) > 0 && !scopes.command(words) {
			return false
		}
	}
	return matches == 1
}

// Bind new records into the scorecard without changing the wire of legacy
// runs. The Markdown commits to the complete manifest and exact problem bytes.
func sourceIntegrity(root *os.Root, p Problem) (string, bool) {
	md, err := read(root, ExtractsPath, 32<<20)
	if err != nil {
		return "", false
	}
	if _, err := root.Lstat(sources.Path); errors.Is(err, os.ErrNotExist) {
		return "", sources.Check(nil, nil, md) == nil
	}
	manifest, err := read(root, sources.Path, sources.MaxManifest)
	if err != nil {
		return "", false
	}
	raw, err := read(root, ProblemPath, maxInput)
	var snapshot Problem
	if err != nil || novelty.Decode(raw, &snapshot) != nil || !reflect.DeepEqual(snapshot, p) || sources.Check(raw, manifest, md) != nil {
		return "", false
	}
	return sha(md), true
}

func specIntegrity(p Problem, src []byte) bool {
	if !utf8.Valid(src) || sha(src) != p.ChallengeSHA256 {
		return false
	}
	sorry, forbidden := verifier.ScanStaticForbidden(string(src))
	return sorry == 0 && len(forbidden) == 0 && declares(string(src), p)
}
