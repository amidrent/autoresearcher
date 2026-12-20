package novelty

import (
	"bytes"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/json/jsontext"
	json "encoding/json/v2"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"syscall"
	"time"

	"autoresearcher/internal/v6/tracks"
)

const (
	manifestDomain       = "autoresearcher/v6/candidate-manifest/v2\x00"
	policyDomain         = "autoresearcher/v6/novelty-policy/v2\x00"
	sweepDomain          = "autoresearcher/v6/novelty-sweep/v2\x00"
	voteDomain           = "autoresearcher/v6/novelty-redteam/v2\x00"
	archiveDomain        = "autoresearcher/v6/archive-manifest/v3\x00"
	privateBindingDomain = "autoresearcher/v6/private-challenge-binding/v1\x00"
	Lean                 = "lean_proof"
	Evolution            = "evolutionary_search"
)

var (
	hashPattern = regexp.MustCompile(`^[0-9a-f]{64}$`)
	benchmark   = regexp.MustCompile(`^(fc|wowii|erdos|graphconjecture)-[a-z0-9-]+$`)
	repository  = regexp.MustCompile(`^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$`)
	declPattern = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$`)
)

func sha(raw []byte) string { return fmt.Sprintf("%x", sha256.Sum256(raw)) }
func Canonical(v any) ([]byte, error) {
	b, err := json.Marshal(v)
	if err != nil {
		return nil, err
	}
	r := jsontext.Value(b)
	err = r.Canonicalize(jsontext.AllowDuplicateNames(false))
	return r, err
}
func digest(domain string, v any) string {
	b, err := Canonical(v)
	if err != nil {
		return ""
	}
	return sha(append([]byte(domain), b...))
}

// Round-trip in addition to closed decoding: omitted fields, nulls, and case
// aliases cannot acquire the semantics of explicit zeroes in signed data.
func Decode(b []byte, v any) error {
	if err := json.Unmarshal(b, v, json.RejectUnknownMembers(true), jsontext.AllowDuplicateNames(false)); err != nil {
		return errors.New("invalid or unknown JSON member")
	}
	raw := jsontext.Value(b).Clone()
	enc, err := json.Marshal(v)
	normalized := jsontext.Value(enc)
	sort := jsontext.ReorderRawObjects(true)
	if err != nil || raw.Format(sort) != nil || normalized.Format(sort) != nil || !bytes.Equal(raw, normalized) {
		return errors.New("missing, null, lossy or noncanonical JSON member")
	}
	return nil
}
func readFile(path string, limit int64, owner, secret bool) ([]byte, error) {
	f, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, errors.New("required file unavailable")
	}
	defer f.Close()
	st, err := f.Stat()
	if err != nil || !st.Mode().IsRegular() ||
		owner && (st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) || st.Mode().Perm()&022 != 0) ||
		secret && (st.Mode() != 0600 || st.Sys().(*syscall.Stat_t).Nlink != 1) {
		return nil, errors.New("unsafe file owner, type or permissions")
	}
	b, err := io.ReadAll(io.LimitReader(f, limit+1))
	if err != nil || len(b) == 0 || int64(len(b)) > limit {
		return nil, errors.New("empty, oversized or unreadable file")
	}
	return b, nil
}
func external(path string) bool {
	a, err := filepath.Abs(path)
	if err != nil {
		return false
	}
	real, err := filepath.EvalSymlinks(a)
	if err != nil || a != real {
		return false
	}
	root, err := tracks.FindRepoRoot("")
	if err != nil {
		return false
	}
	root, err = filepath.EvalSymlinks(root)
	if err != nil {
		return false
	}
	rel, err := filepath.Rel(root, real)
	return err == nil && !filepath.IsLocal(rel)
}

type Bound struct {
	Direction string `json:"direction"`
	Value     string `json:"value"`
}
type CandidateManifest struct {
	SchemaVersion       string         `json:"schema_version"`
	ProblemID           string         `json:"problem_id"`
	Title               string         `json:"title"`
	Statement           string         `json:"statement"`
	DomainProfile       string         `json:"domain_profile"`
	Track               string         `json:"track"`
	ExecutionKind       string         `json:"execution_kind"`
	TargetDecl          string         `json:"target_decl"`
	ChallengeSHA256     string         `json:"challenge_sha256"`
	EvaluatorID         string         `json:"evaluator_id"`
	EvaluatorSHA256     string         `json:"evaluator_sha256"`
	CanonicalParams     map[string]any `json:"canonical_params"`
	PublicBenchmark     bool           `json:"public_benchmark"`
	PublicSearchTerms   []string       `json:"public_search_terms"`
	ExplicitGitHubRepos []string       `json:"explicit_github_repos"`
	ParentWorkDOIs      []string       `json:"parent_work_dois"`
	LeanTypeQuery       string         `json:"lean_type_query"`
	Bounds              []Bound        `json:"bounds"`
}

func (m CandidateManifest) Digest() string { return digest(manifestDomain, m) }
func Profile(track, explicit string) (string, error) {
	def, ok := map[string]string{"track0": "", "track1": "bsu-control", "track2": "general-math", "track3": "conjectures-graphs", "track4": "optimization", "track5": "general-math"}[track]
	if explicit == "" {
		explicit = def
	}
	if !ok || !slices.Contains([]string{"optimization", "bsu-control", "conjectures-graphs", "general-math"}, explicit) || def != "" && def != "general-math" && explicit != def {
		return "", errors.New("missing --domain or track profile mismatch")
	}
	return explicit, nil
}
func normalizePrivateField(s string) string {
	return strings.Join(strings.Fields(s), " ")
}

func matchesPrivateField(candidate string, privates ...string) bool {
	nc := normalizePrivateField(candidate)
	if nc == "" {
		return false
	}
	for _, priv := range privates {
		np := normalizePrivateField(priv)
		if np != "" && strings.EqualFold(nc, np) {
			return true
		}
	}
	return false
}

func (m CandidateManifest) validateSearch() error {
	profile, err := Profile(m.Track, m.DomainProfile)
	if err != nil || profile != m.DomainProfile || words(m.ProblemID) == "" {
		return errors.New("invalid problem or domain")
	}
	if m.PublicBenchmark && !benchmark.MatchString(m.ProblemID) || !m.PublicBenchmark && len(m.PublicSearchTerms) == 0 {
		return errors.New("invalid benchmark or missing public search terms")
	}
	for _, s := range m.PublicSearchTerms {
		if strings.TrimSpace(s) == "" || len(s) > 512 || !m.PublicBenchmark && matchesPrivateField(s, m.ProblemID, m.Statement, m.Title) {
			return errors.New("invalid search terms")
		}
	}
	for i, r := range m.ExplicitGitHubRepos {
		if !repository.MatchString(r) || i > 0 && r <= m.ExplicitGitHubRepos[i-1] {
			return errors.New("invalid or unsorted repositories")
		}
	}
	for _, d := range m.ParentWorkDOIs {
		if doi(d) == "" {
			return errors.New("invalid parent DOI")
		}
	}
	if m.LeanTypeQuery != "" {
		if !validType(m.LeanTypeQuery) || !m.PublicBenchmark && matchesPrivateField(m.LeanTypeQuery, m.ProblemID, m.Statement, m.Title) {
			return errors.New("invalid Mathlib type query")
		}
	}
	for _, b := range m.Bounds {
		if _, err := rational(b.Value); err != nil || b.Direction != "upper" && b.Direction != "lower" {
			return errors.New("invalid bound")
		}
	}
	return nil
}
func (m CandidateManifest) Validate() error {
	if err := m.validateSearch(); err != nil {
		return err
	}
	if m.SchemaVersion != "ar.candidate.v2" || m.CanonicalParams == nil || m.Digest() == "" {
		return errors.New("invalid candidate schema")
	}
	switch m.ExecutionKind {
	case Lean:
		if hashPattern.MatchString(m.ChallengeSHA256) && declPattern.MatchString(m.TargetDecl) && m.EvaluatorID == "" && m.EvaluatorSHA256 == "" {
			return nil
		}
	case Evolution:
		method, _ := m.CanonicalParams["method"].(string)
		dim, err := Canonical(m.CanonicalParams["problemDim"])
		if err != nil {
			return err
		}
		if m.ChallengeSHA256 == "" && m.TargetDecl == "" && strings.TrimSpace(m.EvaluatorID) != "" && hashPattern.MatchString(m.EvaluatorSHA256) && method != "" && regexp.MustCompile(`^[1-9][0-9]*$`).Match(dim) {
			return nil
		}
	}
	return errors.New("invalid execution binding")
}

// PriorPolicy carries only the historical configuration. A snapshot cannot
// introduce keys: all five must come from the active trust root.
type PriorPolicy struct {
	SchemaVersion          int               `json:"schema_version"`
	ArchiveManifestSHA256  string            `json:"archive_manifest_sha256,omitempty"`
	Families               []string          `json:"families"`
	ModelFamilyMap         map[string]string `json:"model_family_map"`
	RequireAlphaXiv        bool              `json:"require_alphaxiv"`
	RequireSemanticScholar bool              `json:"require_semantic_scholar,omitzero"`
	RequireOpenAlexKey     bool              `json:"require_openalex_key,omitzero"`
	RequireCrossref        bool              `json:"require_crossref,omitzero"`
	AllowedRedTeamFamilies []string          `json:"allowed_redteam_families,omitzero"`
	AlphaXivToolNames      []string          `json:"alphaxiv_tool_names"`
	AllowPrivate           bool              `json:"allow_private_statement_to_redteam"`
	MaxTTLHours            int               `json:"max_ttl_hours"`
	Skew                   int               `json:"max_clock_skew_sec"`
}

func (pp PriorPolicy) reconstructV2(p Policy) Policy {
	keys := make(map[string][]byte, len(pp.Families))
	for _, f := range pp.Families {
		keys[f] = p.RedTeamPubs[f]
	}
	return Policy{
		SchemaVersion: pp.SchemaVersion, OwnerPub: p.OwnerPub, SweepPub: p.SweepPub, RedTeamPubs: keys,
		ArchiveManifestSHA256: pp.ArchiveManifestSHA256, ModelFamilyMap: pp.ModelFamilyMap,
		RequireAlphaXiv: pp.RequireAlphaXiv, RequireSemanticScholar: pp.RequireSemanticScholar,
		RequireOpenAlexKey: pp.RequireOpenAlexKey, RequireCrossref: pp.RequireCrossref,
		AllowedRedTeamFamilies: pp.AllowedRedTeamFamilies, AlphaXivToolNames: pp.AlphaXivToolNames,
		AllowPrivate: pp.AllowPrivate, MaxTTLHours: pp.MaxTTLHours, Skew: pp.Skew,
	}
}

type Policy struct {
	SchemaVersion          int               `json:"schema_version"`
	SweepPub               []byte            `json:"sweep_pub"`
	OwnerPub               []byte            `json:"owner_pub"`
	ArchiveManifestSHA256  string            `json:"archive_manifest_sha256,omitempty"`
	RedTeamPubs            map[string][]byte `json:"redteam_pubs"`
	ModelFamilyMap         map[string]string `json:"model_family_map"`
	RequireAlphaXiv        bool              `json:"require_alphaxiv"`
	RequireSemanticScholar bool              `json:"require_semantic_scholar,omitzero"`
	RequireOpenAlexKey     bool              `json:"require_openalex_key,omitzero"`
	RequireCrossref        bool              `json:"require_crossref,omitzero"`
	AllowedRedTeamFamilies []string          `json:"allowed_redteam_families,omitzero"`
	AlphaXivToolNames      []string          `json:"alphaxiv_tool_names"`
	AllowPrivate           bool              `json:"allow_private_statement_to_redteam"`
	MaxTTLHours            int               `json:"max_ttl_hours"`
	Skew                   int               `json:"max_clock_skew_sec"`
	PriorPolicies          []PriorPolicy     `json:"prior_policies,omitempty"`
	AuxModelFamilyMap      map[string]string `json:"aux_model_family_map,omitempty"`
}

func (p Policy) Digest() string { return digest(policyDomain, p) }

// ModelToFamily is for scientific roles only. Never fall back to the aux map.
func (p Policy) ModelToFamily(model string) string {
	if strings.Contains(strings.ToLower(model), "gemini-helium") {
		return ""
	}
	return p.ModelFamilyMap[model]
}

// AllowsAuxModel checks an exact, auxiliary-only model identity.
func (p Policy) AllowsAuxModel(model string) (string, bool) {
	family, ok := p.AuxModelFamilyMap[model]
	_, scientific := p.ModelFamilyMap[model]
	if p.SchemaVersion != 3 || !ok || scientific || strings.TrimSpace(model) == "" || p.RedTeamPubs[family] == nil {
		return "", false
	}
	return family, true
}

func (p Policy) allowsRedTeam(family string) bool {
	return p.AllowedRedTeamFamilies == nil || slices.Contains(p.AllowedRedTeamFamilies, family)
}

func (p Policy) validate() error {
	if len(p.PriorPolicies) > 8 || p.SchemaVersion != 3 && (len(p.PriorPolicies) != 0 || len(p.AuxModelFamilyMap) != 0) {
		return errors.New("invalid policy extensions")
	}
	if p.Skew != 300 || p.MaxTTLHours < 1 || p.MaxTTLHours > 24 || p.ArchiveManifestSHA256 != "" && !hashPattern.MatchString(p.ArchiveManifestSHA256) || p.Digest() == "" {
		return errors.New("invalid policy")
	}
	if err := validatePolicyKeys(p); err != nil {
		return err
	}
	if err := p.validateRoles(); err != nil {
		return err
	}
	return p.validateHistory()
}

func (p Policy) validateRoles() error {
	keys := p.RedTeamPubs
	if p.AllowedRedTeamFamilies != nil && len(p.AllowedRedTeamFamilies) == 0 {
		return errors.New("empty red-team family allowlist")
	}
	for i, family := range p.AllowedRedTeamFamilies {
		if keys[family] == nil || slices.Contains(p.AllowedRedTeamFamilies[:i], family) {
			return errors.New("invalid red-team family allowlist")
		}
	}
	for model, f := range p.ModelFamilyMap {
		if strings.TrimSpace(model) == "" || keys[f] == nil || p.ModelToFamily(model) != f {
			return errors.New("invalid model family")
		}
	}
	for model := range p.AuxModelFamilyMap {
		if _, ok := p.AllowsAuxModel(model); !ok {
			return errors.New("invalid auxiliary model family")
		}
	}
	return nil
}

func (p Policy) validateHistory() error {
	seen := make(map[string]bool, len(p.PriorPolicies))
	for _, pp := range p.PriorPolicies {
		if pp.SchemaVersion != 2 || !slices.Equal(pp.Families, policyFamilies(2)) {
			return errors.New("invalid prior policy inventory")
		}
		prior := pp.reconstructV2(p)
		if err := prior.validate(); err != nil {
			return fmt.Errorf("invalid prior policy: %w", err)
		}
		hash := prior.Digest()
		if seen[hash] {
			return errors.New("duplicate prior policy")
		}
		seen[hash] = true
	}
	return nil
}

func LoadPolicy(path string) (Policy, error) {
	var p Policy
	if !external(path) {
		return p, errors.New("trusted --clearance-policy required outside workspace")
	}
	b, err := readFile(path, 1<<20, true, false)
	if err != nil {
		return p, err
	}
	if err = Decode(b, &p); err != nil {
		return p, err
	}
	return p, p.validate()
}

type SweepReceipt struct {
	SchemaVersion  int            `json:"schema_version"`
	ManifestSHA256 string         `json:"manifest_sha256"`
	PolicySHA256   string         `json:"policy_sha256"`
	CheckedAt      string         `json:"checked_at"`
	TTLHours       int            `json:"ttl_hours"`
	Layer1Verdict  Status         `json:"layer1_verdict"`
	Layer2State    string         `json:"layer2_state"`
	Sources        []SourceResult `json:"required_sources"`
	EvidenceSHA256 string         `json:"evidence_sha256"`
}
type RedTeamVote struct {
	SchemaVersion  int      `json:"schema_version"`
	ManifestSHA256 string   `json:"manifest_sha256"`
	PolicySHA256   string   `json:"policy_sha256"`
	SweepSHA256    string   `json:"sweep_receipt_sha256"`
	EvidenceSHA256 string   `json:"evidence_sha256"`
	RequestSHA256  string   `json:"request_sha256"`
	ResponseSHA256 string   `json:"response_sha256"`
	Family         string   `json:"family"`
	ServedModel    string   `json:"served_model"`
	CheckedAt      string   `json:"checked_at"`
	Verdict        string   `json:"verdict"`
	Summary        string   `json:"summary"`
	KilledByURLs   []string `json:"killed_by_urls"`
}
type PrivateChallengeBinding struct {
	SchemaVersion     int      `json:"schema_version"`
	ChallengeSHA256   string   `json:"challenge_sha256"`
	TargetDecl        string   `json:"target_decl"`
	PublicSearchTerms []string `json:"public_search_terms"`
}

type PrivateChallengeBindingEnvelope struct {
	Binding   PrivateChallengeBinding `json:"private_binding"`
	Signature []byte                  `json:"private_binding_signature"`
}

type ClearanceBundle struct {
	Manifest                CandidateManifest        `json:"manifest"`
	Sweep                   SweepReceipt             `json:"sweep"`
	SweepSignature          []byte                   `json:"sweep_signature"`
	Vote                    RedTeamVote              `json:"vote"`
	VoteSignature           []byte                   `json:"vote_signature"`
	PrivateBinding          *PrivateChallengeBinding `json:"private_binding,omitempty"`
	PrivateBindingSignature []byte                   `json:"private_binding_signature,omitempty"`
}

func verifyPrivateBinding(binding *PrivateChallengeBinding, sig []byte, m CandidateManifest, p Policy) error {
	need := !p.AllowPrivate && m.ExecutionKind == Lean
	if !need {
		if binding != nil || len(sig) != 0 {
			return errors.New("unexpected private challenge binding")
		}
		return nil
	}
	if binding == nil || len(sig) == 0 {
		return errors.New("missing private challenge binding")
	}
	if binding.SchemaVersion != 1 ||
		!hashPattern.MatchString(binding.ChallengeSHA256) ||
		!declPattern.MatchString(binding.TargetDecl) ||
		binding.ChallengeSHA256 != m.ChallengeSHA256 ||
		binding.TargetDecl != m.TargetDecl ||
		!slices.Equal(binding.PublicSearchTerms, m.PublicSearchTerms) {
		return errors.New("private challenge binding mismatch")
	}
	if !authentic(p.OwnerPub, privateBindingDomain, *binding, sig) {
		return errors.New("invalid private challenge binding signature")
	}
	return nil
}

func authentic(key []byte, domain string, value any, sig []byte) bool {
	raw, err := Canonical(value)
	return err == nil && len(key) == 32 && ed25519.Verify(key, append([]byte(domain), raw...), sig)
}

type clearanceClock struct {
	now      time.Time
	archival bool
}

// Only present-day freshness is optional. The signed vote must have been
// possible during the signed sweep's lifetime even for an archival replay.
func (clock clearanceClock) valid(s SweepReceipt, v RedTeamVote, p Policy) bool {
	st, se := time.Parse(time.RFC3339, s.CheckedAt)
	vt, ve := time.Parse(time.RFC3339, v.CheckedAt)
	if se != nil || ve != nil || !strings.HasSuffix(s.CheckedAt, "Z") || !strings.HasSuffix(v.CheckedAt, "Z") ||
		s.TTLHours < 1 || s.TTLHours > p.MaxTTLHours {
		return false
	}
	expires := st.Add(time.Duration(s.TTLHours) * time.Hour)
	return !vt.Before(st) && vt.Before(expires) && !vt.After(clock.now.Add(time.Duration(p.Skew)*time.Second)) &&
		(clock.archival || clock.now.Before(expires))
}

func VerifyClearance(b ClearanceBundle, p Policy, prover string, now time.Time) error {
	return verifyClearance(b, p, prover, clearanceClock{now: now})
}

// ResolveArchivalPolicy selects a single validated policy for read-only replay.
// Matching the two digest fields alone does not authenticate the bundle.
func (p Policy) ResolveArchivalPolicy(b ClearanceBundle) (Policy, error) {
	if err := p.validate(); err != nil {
		return Policy{}, err
	}
	if hash := b.Sweep.PolicySHA256; hash == b.Vote.PolicySHA256 {
		if hash == p.Digest() {
			return p, nil
		}
		// validate has already established v3 membership and uniqueness.
		for _, pp := range p.PriorPolicies {
			prior := pp.reconstructV2(p)
			if hash == prior.Digest() {
				return prior, nil
			}
		}
	}
	return Policy{}, errors.New("clearance digest mismatch")
}

// VerifyClearanceArchival is for read-only replay AFTER the caller has verified
// owner-signed ArchiveManifest v3 membership. It never authorizes new work.
func VerifyClearanceArchival(b ClearanceBundle, p Policy, proverFamily string) error {
	eff, err := p.ResolveArchivalPolicy(b)
	if err != nil {
		return err
	}
	return verifyClearance(b, eff, proverFamily, clearanceClock{now: time.Now(), archival: true})
}

func verifyClearance(b ClearanceBundle, p Policy, prover string, clock clearanceClock) error {
	if err := p.validate(); err != nil {
		return err
	}
	if err := b.Manifest.Validate(); err != nil {
		return err
	}
	if err := verifyPrivateBinding(b.PrivateBinding, b.PrivateBindingSignature, b.Manifest, p); err != nil {
		return err
	}
	s, v := b.Sweep, b.Vote
	if !authentic(p.SweepPub, sweepDomain, s, b.SweepSignature) || !authentic(p.RedTeamPubs[v.Family], voteDomain, v, b.VoteSignature) {
		return errors.New("invalid sweep or red-team signature")
	}
	if !p.allowsRedTeam(v.Family) || p.RedTeamPubs[prover] == nil || prover == v.Family || p.ModelToFamily(v.ServedModel) != v.Family {
		return errors.New("untrusted or non-independent transport")
	}
	policyHash := p.Digest()
	if s.SchemaVersion != 2 || v.SchemaVersion != 2 || s.PolicySHA256 != policyHash || v.PolicySHA256 != policyHash || s.ManifestSHA256 != b.Manifest.Digest() || v.ManifestSHA256 != s.ManifestSHA256 || v.SweepSHA256 != digest("", s) || v.EvidenceSHA256 != s.EvidenceSHA256 || s.EvidenceSHA256 != digest("", s.Sources) || !hashPattern.MatchString(v.RequestSHA256) || !hashPattern.MatchString(v.ResponseSHA256) {
		return errors.New("clearance digest mismatch")
	}
	if !clock.valid(s, v, p) {
		return errors.New("expired or invalid chronology")
	}
	if s.Layer1Verdict != Pass || v.Verdict != "NO_PRIOR_ART_FOUND" || len(v.KilledByURLs) != 0 || !complete(s.Layer2State) {
		return errors.New("novelty not cleared")
	}
	required := RequiredSources(b.Manifest, p)
	seen := map[string]bool{}
	for _, r := range s.Sources {
		if seen[r.Name] || !slices.Contains(required, r.Name) || !covered(r) || r.Query == "" {
			return errors.New("invalid source coverage")
		}
		if strings.HasPrefix(r.Name, "openalex_") && (r.ReportedCount == nil || r.CollectedCount == nil) {
			return errors.New("missing OpenAlex source counts")
		}
		if (r.ReportedCount != nil) != (r.CollectedCount != nil) ||
			r.ReportedCount != nil && (*r.ReportedCount < 0 || *r.CollectedCount < 0) {
			return errors.New("invalid source counts")
		}
		seen[r.Name] = true
	}
	state, _ := classify(Pass, s.Sources)
	if len(seen) != len(required) || state != s.Layer2State {
		return errors.New("missing sources or inconsistent state")
	}
	return nil
}
