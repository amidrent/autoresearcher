package studio

import (
	"bytes"
	"cmp"
	"context"
	"crypto/sha256"
	"database/sql"
	"encoding/json"
	"encoding/json/jsontext"
	jsonv2 "encoding/json/v2"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"math"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"slices"
	"strings"
	"syscall"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/pipeline"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
)

const (
	guardFile     = "04_proof/guard_state.json"
	waveFile      = "04_proof/wave_state.json"
	metaFile      = "04_proof/run_meta.json"
	barrierFile   = "04_proof/BARRIER_REPORT.md"
	solutionDir   = "04_proof/Solution"
	auditFile     = "05_verify/audit-receipt.json"
	buildFile     = "06_paper/build_meta.json"
	texFile       = "06_paper/paper.tex"
	pdfFile       = "06_paper/paper.pdf"
	explorerFile  = "06_paper/explorer/index.html"
	draftHTMLFile = "06_paper/explorer/draft.html"
	claimsFile    = "06_paper/claim_map.json"
	tablesFile    = "06_paper/table_metrics.json"
	formalFile    = "07_referee/formalist_audit.json"
	formalReport  = "07_referee/FORMALIST_AUDIT.md"
	refereeFile   = "07_referee/siam_referee_audit.json"
	refereeReport = "07_referee/REFEREE_AUDIT.md"
	defenseFile   = "07_referee/DEFENSE_RU.md"
	maxRunBytes   = 256 << 20

	// Relative to the pinned proof directory, never part of the evidence inventory.
	warningLog         = "falsify_warnings.jsonl"
	proofGraph         = "proof_graph.json"
	provenanceFile     = "proof_provenance.json"
	criticDir          = "critic_reviews"
	maxProjectionBytes = 4 << 20
	maxWarnings        = 500
)

var (
	errArtifact   = errors.New("unsafe run artifact")
	errRotation   = errors.New("run artifact rotated")
	errConflict   = errors.New("artifact integrity conflict")
	runtimeWords  = regexp.MustCompile("(?i), session `[^`\\n]+`|/home/[^\\s\"'`]*|\\b(?:herdr|bb|ssh|cloud-worker|cloud-hub|hc-space)\\b")
	runtimeFields = regexp.MustCompile(`(?i)\b(?:session_id|worker_template|sandbox_backend)\b`)
	signatureWord = regexp.MustCompile(`(?i)\b(?:\w+_)?signature\b`)
	privateField  = regexp.MustCompile(`(?i)\b(?:\w+_)?(?:tab_id|signatures?|payload|candidate_points?|verified_leaf_bindings|secrets?|token|password|api_key|private_key)\b`)
	privateValue  = regexp.MustCompile(privateField.String() + `["']?\s*[:=][^\n]*`)
	hostPath      = regexp.MustCompile(`(?i)(^|[\s=:"'\x60(\[{,])(?:[a-z]:[/\\]|\\\\[^\s\\]+\\|(?:~|\.\.?)?/[^/\s"'\x60]+/|var/private/)[^\s"'\x60]*`)
	publicID      = regexp.MustCompile(`^[\p{L}\p{M}\p{N}_.:'-]{1,256}$`)
	helperPath    = regexp.MustCompile(`^[\p{L}\p{M}\p{N}_'/-]+$`)
	helperDecl    = regexp.MustCompile(`^[\p{L}_][\p{L}\p{M}\p{N}_'!?]*(?:\.[\p{L}_][\p{L}\p{M}\p{N}_'!?]*)*$`)
	stageFiles    = [7][]string{
		{admission.ProblemPath, admission.ChallengePath}, {admission.ClearancePath},
		{admission.ScriptPath, admission.ReceiptPath, admission.ScorecardPath},
		{guardFile, metaFile, waveFile, barrierFile}, {auditFile},
		{buildFile, pdfFile, texFile, claimsFile, tablesFile, explorerFile, draftHTMLFile},
		{formalFile, formalReport, refereeFile, refereeReport, defenseFile},
	}
)

func sha(b []byte) string { return fmt.Sprintf("%x", sha256.Sum256(b)) }
func cleanRuntime(text string) string {
	return runtimeFields.ReplaceAllString(runtimeWords.ReplaceAllString(text, ""), "")
}

func cleanText(text string) string {
	return signatureWord.ReplaceAllString(cleanRuntime(text), "")
}

func publicKey(k string) bool {
	return cleanText(k) == k && !privateField.MatchString(k) && !hostPath.MatchString(k)
}

// Project only after binding checks. Never scrub an encoded JSON string (an
// escaped quote or a path inside a key would corrupt its structure).
func cleanValue(v any) any {
	switch x := v.(type) {
	case string:
		x = privateValue.ReplaceAllString(x, "…")
		return cleanText(hostPath.ReplaceAllString(x, "${1}…"))
	case []any:
		for i, e := range x {
			x[i] = cleanValue(e)
		}
	case map[string]any:
		for k, e := range x {
			if !publicKey(k) {
				delete(x, k)
				continue
			}
			x[k] = cleanValue(e)
		}
	}
	return v
}

func projection(value any) any {
	b, err := json.Marshal(value)
	if err != nil {
		return nil
	}
	dec := json.NewDecoder(bytes.NewReader(b))
	dec.UseNumber()
	var v any
	if dec.Decode(&v) != nil {
		return nil
	}
	return cleanValue(v)
}

type Scanner struct {
	root   *os.Root
	policy string
	now    func() time.Time
}

func NewScanner(dir, policy string) (*Scanner, error) {
	abs, err := filepath.Abs(dir)
	if err != nil || dir == "" {
		return nil, errArtifact
	}
	real, err := filepath.EvalSymlinks(abs)
	if err != nil || real != abs {
		return nil, errArtifact
	}
	before, err := os.Lstat(abs)
	if err != nil || !before.IsDir() {
		return nil, errArtifact
	}
	root, err := os.OpenRoot(abs)
	if err != nil {
		return nil, err
	}
	if err := sameDirectory(root, before); err != nil {
		return nil, err
	}
	return &Scanner{root, policy, time.Now}, nil
}

func (s *Scanner) Close() error { return s.root.Close() }

func sameDirectory(root *os.Root, before os.FileInfo) error {
	after, err := root.Stat(".")
	if err != nil || !os.SameFile(before, after) {
		root.Close()
		return errRotation
	}
	return nil
}

func openChild(root *os.Root, name string) (*os.Root, error) {
	before, err := root.Lstat(name)
	if err != nil {
		return nil, err
	}
	if !before.IsDir() {
		return nil, errArtifact
	}
	child, err := root.OpenRoot(name)
	if err != nil {
		return nil, err
	}
	if err := sameDirectory(child, before); err != nil {
		return nil, err
	}
	return child, nil
}

func validRunID(id string) bool { return runIDPattern.MatchString(id) && cleanText(id) == id }

func (s *Scanner) open(id string) (*os.Root, error) {
	if !validRunID(id) {
		return nil, ErrInvalidRecord
	}
	return openChild(s.root, id)
}

func (s *Scanner) IDs() ([]string, error) {
	entries, err := fs.ReadDir(s.root.FS(), ".")
	if err != nil {
		return nil, err
	}
	ids := []string{}
	for _, e := range entries {
		if e.IsDir() && validRunID(e.Name()) {
			ids = append(ids, e.Name())
		}
	}
	return ids, nil
}

// Pin each component separately: even an alias resolving *inside* the run
// must not let one stage borrow a different stage's files.
func parentRoot(root *os.Root, name string) (*os.Root, error) {
	if !fs.ValidPath(name) || strings.ContainsAny(name, "\\\x00") {
		return nil, errArtifact
	}
	parent := root
	for _, part := range strings.Split(filepath.Dir(name), "/") {
		if part == "." {
			continue
		}
		child, err := openChild(parent, part)
		if parent != root {
			parent.Close()
		}
		if err != nil {
			return nil, err
		}
		parent = child
	}
	return parent, nil
}

func singleLink(st os.FileInfo) bool {
	sys, ok := st.Sys().(*syscall.Stat_t)
	return st.Mode().IsRegular() && ok && sys != nil && sys.Nlink == 1
}

func checkOpened(f *os.File, before os.FileInfo, maxBytes int64) error {
	after, err := f.Stat()
	if err != nil {
		return err
	}
	if sys, ok := after.Sys().(*syscall.Stat_t); ok && sys.Nlink == 0 {
		return errRotation
	}
	if !singleLink(after) || after.Size() > maxBytes {
		return errArtifact
	}
	if !os.SameFile(before, after) {
		return errRotation
	}
	return nil
}

func readOnce(root *os.Root, name string, maxBytes int64) ([]byte, error) {
	parent, err := parentRoot(root, name)
	if err != nil {
		return nil, err
	}
	if parent != root {
		defer parent.Close()
	}
	base := filepath.Base(name)
	before, err := parent.Lstat(base)
	if err != nil {
		return nil, err
	}
	if !singleLink(before) {
		return nil, errArtifact
	}
	f, err := parent.OpenFile(base, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	if err := checkOpened(f, before, maxBytes); err != nil {
		return nil, err
	}
	b, err := io.ReadAll(io.LimitReader(f, maxBytes+1))
	if err != nil || int64(len(b)) > maxBytes {
		return nil, errArtifact
	}
	return b, nil
}

func readArtifact(root *os.Root, name string, maxBytes int64) ([]byte, error) {
	for range 3 {
		data, err := readOnce(root, name, maxBytes)
		if !errors.Is(err, errRotation) {
			return data, err
		}
	}
	return nil, errRotation
}

// RefereeStatus is distinct from artifact completeness and human verdicts.
type RefereeStatus struct {
	FormalistVerdict string `json:"formalist_verdict,omitempty"`
	RefereeVerdict   string `json:"referee_verdict,omitempty"`
	Approved         bool   `json:"approved"`
}

type RunSummary struct {
	ID                 string         `json:"id"`
	Title              string         `json:"title"`
	Track              string         `json:"track"`
	Stages             [7]string      `json:"stages"`
	RefereeStatus      *RefereeStatus `json:"referee_status,omitempty"`
	IntegrityOK        bool           `json:"integrity_ok"`
	Issues             []string       `json:"integrity_issues"`
	HistoricalComplete bool           `json:"historical_complete"`
	Eligible           bool           `json:"eligible_for_new_compute"`
	WavesUsed          int            `json:"waves_used"`
	GuardWaves         int            `json:"guard_waves_completed"`
	WavesDisplay       int            `json:"waves_display"`
	WallMinutes        int            `json:"wall_minutes"`
	SorryCount         int            `json:"sorry_count"`
	BudgetCap          Budget         `json:"budget_cap"`
	EffectiveBudget    Budget         `json:"effective_budget"`
	ParentRunID        string         `json:"parent_run_id,omitempty"`
	Running            bool           `json:"running"`
}

// These read-only views are not proof receipts. Never embed producer records:
// they also carry candidate points, signatures, tab IDs and leaf bindings.
type FalsifyWarningProjection struct {
	WarningID           string  `json:"warning_id"`
	BranchID            string  `json:"branch_id"`
	NodeID              string  `json:"node_id"`
	NodeRevision        int     `json:"node_revision"`
	LeanStatementSHA256 string  `json:"lean_statement_sha256"`
	DefectClass         string  `json:"defect_class"`
	NormalizedMargin    float64 `json:"normalized_margin"`
	Detail              string  `json:"detail"`
	MappedDecl          string  `json:"mapped_decl"`
}

type CriticReviewProjection struct {
	WaveEpoch    int    `json:"wave_epoch"`
	BranchID     string `json:"branch_id"`
	Revision     int    `json:"revision"`
	Verdict      string `json:"verdict"`
	CriticFamily string `json:"critic_family"`
	FindingCount int    `json:"finding_count"`
	Summary      string `json:"summary"`
}

type OpenProverModelProjection struct {
	ModelID          string  `json:"model_id"`
	ModelRevisionSHA string  `json:"model_revision_sha"`
	GPU              string  `json:"gpu"`
	EffectiveDtype   string  `json:"effective_dtype"`
	Calls            int     `json:"calls"`
	VerifiedLeaves   int     `json:"verified_leaves"`
	CumulativeCU     float64 `json:"cumulative_cu"`
}

type OpenProverSummary struct {
	Models              []OpenProverModelProjection `json:"models"`
	TotalColabCU        float64                     `json:"total_colab_cu"`
	ColabCalls          int                         `json:"colab_calls"`
	ColabVerifiedLeaves int                         `json:"colab_verified_leaves"`
}

type proofProjection struct {
	FalsifyWarnings            []FalsifyWarningProjection `json:"falsify_warnings,omitempty"`
	CriticReviews              []CriticReviewProjection   `json:"critic_reviews,omitempty"`
	OpenProverSummary          *OpenProverSummary         `json:"open_prover_summary,omitempty"`
	OptionalProjectionWarnings []string                   `json:"optional_projection_warnings,omitempty"`
}

// A snapshot owns the bytes it hashed. Serving a document never reopens a
// pathname after verification. Only the explicitly projected DTOs go on wire.
type snapshot struct {
	RunSummary
	proofProjection
	Files        map[string]string `json:"files"`
	Fingerprints map[int]string    `json:"fingerprints"`
	Claims       []PaperClaim      `json:"claims"`
	Problem      any               `json:"problem"`
	Novelty      any               `json:"novelty"`
	Score        any               `json:"score"`
	Falsify      any               `json:"falsify"`
	Meta         any               `json:"meta"`
	Guard        any               `json:"guard"`
	Audit        any               `json:"audit"`
	Build        any               `json:"build"`
	Tables       any               `json:"tables"`
	Formalist    any               `json:"formalist"`
	Referee      any               `json:"referee"`
	lean         LeanIndex
	problem      admission.Problem
	bundle       novelty.ClearanceBundle
	meta         pipeline.RunMeta
	guard        pipeline.GuardState
	receipt      verifier.Receipt
	score        admission.Scorecard
	falsify      admission.Receipt
	bad          map[string]bool
	raw          map[string][]byte
	size         int64
}

func newSnapshot(id string) *snapshot {
	r := &snapshot{RunSummary: RunSummary{ID: id, Issues: []string{}}, Files: map[string]string{}, Fingerprints: map[int]string{}, bad: map[string]bool{}, raw: map[string][]byte{}}
	r.lean = LeanIndex{Sources: map[string]string{}, FileDigests: map[string]string{}, Nodes: []LeanNode{}, Claims: []PaperClaim{}}
	for i := range r.Stages {
		r.Stages[i] = "missing"
	}
	return r
}

func (r *snapshot) invalid(stage int, name string) {
	r.Stages[stage-1] = "invalid"
	if !r.bad[name] {
		r.Issues = append(r.Issues, cleanText(name))
	}
	r.bad[name] = true
}

func (r *snapshot) set(stage int, status string) {
	if r.Stages[stage-1] != "invalid" {
		r.Stages[stage-1] = status
	}
}

func artifactLimit(name string) int64 {
	if name == pdfFile || name == explorerFile || name == draftHTMLFile {
		return 128 << 20
	}
	return 32 << 20
}

func (r *snapshot) capture(root *os.Root, stage int, name string) {
	b, err := readArtifact(root, name, min(artifactLimit(name), maxRunBytes-r.size))
	if errors.Is(err, fs.ErrNotExist) {
		return
	}
	if err != nil || cleanText(name) != name {
		r.invalid(stage, name)
		return
	}
	r.raw[name], r.Files[name] = b, sha(b)
	r.size += int64(len(b))
	r.set(stage, "partial")
}

func (r *snapshot) inventory(root *os.Root) {
	for i, files := range stageFiles {
		for _, name := range files {
			r.capture(root, i+1, name)
		}
	}
	r.captureSolutions(root)
	if r.Stages[3] == "missing" && proofFilesPresent(root) {
		r.set(4, "partial")
	}
}

func proofFilesPresent(root *os.Root) bool {
	proof, err := openChild(root, "04_proof")
	if err != nil {
		return false
	}
	defer proof.Close()
	found := false
	_ = fs.WalkDir(proof.FS(), ".", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		// Optional observations alone are not proof progress.
		switch path {
		case criticDir, warningLog, proofGraph, provenanceFile:
			if d.IsDir() {
				return fs.SkipDir
			}
			return nil
		}
		if d.Type().IsRegular() {
			found = true
			return fs.SkipAll
		}
		return nil
	})
	return found
}

func (r *snapshot) captureSolutions(root *os.Root) {
	parent, err := parentRoot(root, solutionDir+"/file")
	if errors.Is(err, fs.ErrNotExist) {
		return
	}
	if err != nil {
		r.invalid(4, solutionDir)
		return
	}
	defer parent.Close()
	err = fs.WalkDir(parent.FS(), ".", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.Type()&os.ModeSymlink != 0 {
			return errArtifact
		}
		if !d.IsDir() && strings.HasSuffix(path, ".lean") {
			r.capture(root, 4, solutionDir+"/"+path)
		}
		return nil
	})
	if err != nil {
		r.invalid(4, solutionDir)
	}
}

func (r *snapshot) decode(stage int, name string, out any) bool {
	b, ok := r.raw[name]
	if !ok {
		return false
	}
	if !jsontext.Value(b).IsValid() || !bytes.HasPrefix(bytes.TrimSpace(b), []byte("{")) || json.Unmarshal(b, out) != nil {
		r.invalid(stage, name)
		return false
	}
	return true
}

func (r *snapshot) bound(stage int, name, expected string) bool {
	actual, ok := r.Files[name]
	if !ok {
		return false
	}
	if actual != expected {
		r.invalid(stage, name)
		return false
	}
	return true
}

func (r *snapshot) intake() {
	if !r.decode(1, admission.ProblemPath, &r.problem) {
		return
	}
	p := r.problem
	if p.RunID != r.ID || !shaPattern.MatchString(p.ChallengeSHA256) {
		r.invalid(1, admission.ProblemPath)
		return
	}
	if r.bound(1, admission.ChallengePath, p.ChallengeSHA256) {
		r.set(1, "complete")
	}
	r.BudgetCap = Budget{p.BudgetCap.MaxWaves, p.BudgetCap.MaxWallMinutes}
	r.EffectiveBudget = r.BudgetCap
}

func (r *snapshot) matchesChallenge(hash string) bool {
	return hash != "" && hash == r.problem.ChallengeSHA256 && hash == r.Files[admission.ChallengePath]
}

func (r *snapshot) noveltyStage() {
	if !r.decode(2, admission.ClearancePath, &r.bundle) {
		return
	}
	if !r.matchesChallenge(r.bundle.Manifest.ChallengeSHA256) {
		r.invalid(2, admission.ClearancePath)
		return
	}
	if r.bundle.Vote.Verdict == "NO_PRIOR_ART_FOUND" {
		r.set(2, "complete")
	}
}

func (r *snapshot) falsification() {
	r.decode(3, admission.ScorecardPath, &r.score)
	if r.score.RunID != "" && r.score.RunID != r.ID {
		r.invalid(3, admission.ScorecardPath)
	}
	if !r.decode(3, admission.ReceiptPath, &r.falsify) {
		return
	}
	f := r.falsify
	if !r.matchesChallenge(f.ChallengeSHA256) || f.RunID != "" && f.RunID != r.ID {
		r.invalid(3, admission.ReceiptPath)
	}
	if r.bound(3, admission.ScriptPath, f.ScriptSHA256) && f.Survived && strings.HasPrefix(r.score.Verdict, "ADMIT") {
		r.set(3, "complete")
	}
}

func (r *snapshot) proof() {
	r.decode(4, metaFile, &r.meta)
	r.decode(4, guardFile, &r.guard)
	r.WallMinutes, r.WavesUsed, r.GuardWaves = r.meta.WallMinutes, r.meta.WavesUsed, r.guard.WavesCompleted
	r.WavesDisplay = max(r.WavesUsed, r.GuardWaves)
	if r.meta.Status == "proved" {
		r.WavesDisplay = max(1, r.WavesDisplay)
	}
	switch {
	case r.meta.Status == "proved" && r.lean.has(r.problem.TargetDecl):
		r.set(4, "complete")
	case r.Files[barrierFile] != "", r.meta.Status == "barrier_documented", r.meta.Status == "budget_exhausted", r.meta.Status == "exhausted":
		r.set(4, "barrier")
	}
}

func (r *snapshot) solutionBindings() bool {
	seen := map[string]bool{}
	for _, file := range r.receipt.SolutionFiles {
		name := "04_proof/" + file.Path
		if seen[name] || !strings.HasPrefix(name, solutionDir+"/") || !r.bound(5, name, file.SHA256) {
			r.invalid(5, auditFile)
		}
		seen[name] = true
	}
	for name := range r.Files {
		if strings.HasPrefix(name, solutionDir+"/") && !seen[name] {
			r.invalid(5, auditFile)
		}
	}
	return len(seen) > 0 && r.Stages[4] != "invalid"
}

func (r *snapshot) verify() {
	// A missing or null count is not evidence of zero sorry declarations.
	var evidence struct {
		verifier.Receipt
		Count *int `json:"sorry_count"`
	}
	if !r.decode(5, auditFile, &evidence) {
		return
	}
	v := evidence.Receipt
	if evidence.Count != nil {
		v.SorryCount = *evidence.Count
	}
	r.receipt, r.SorryCount = v, v.SorryCount
	if v.Status != "verified" {
		return
	}
	challenge := r.bound(5, admission.ChallengePath, v.ChallengeSHA256)
	solutions := r.solutionBindings()
	if challenge && solutions && v.ComparatorPass && v.LeancheckerPass && evidence.Count != nil && v.SorryCount == 0 {
		r.set(5, "complete")
	}
}

func (r *snapshot) index() {
	for path, b := range r.raw {
		var file string
		switch {
		case path == admission.ChallengePath:
			file = "Challenge.lean"
		case strings.HasPrefix(path, solutionDir+"/"):
			file = strings.TrimPrefix(path, "04_proof/")
		default:
			continue
		}
		r.lean.Sources[file] = string(b)
		r.lean.FileDigests[file] = r.Files[path]
	}
	// In-progress edits can leave imports or comments temporarily unfinished.
	// Keep source visible, but never present an invented dependency graph.
	if nodes, err := indexLean(r.lean.Sources); err == nil {
		r.lean.Nodes = nodes
	}
}

func (r *snapshot) buildBindings() bool {
	raw, ok := r.raw[buildFile]
	if !ok {
		return false
	}
	var legacy pipeline.BuildMeta
	if novelty.Decode(raw, &legacy) == nil && legacy.SchemaVersion == "ar.paper_build.v1" {
		return r.bindPaperFiles(legacy.PaperPDFSHA256, legacy.PaperTeXSHA256, explorerFile, legacy.ExplorerHTMLSHA256)
	}
	var build paper.BuildMetaV2
	if novelty.Decode(raw, &build) != nil || build.SchemaVersion != paper.BuildMetaV2Schema {
		r.invalid(6, buildFile)
		return false
	}
	// V2 seals the draft at Stage 6. Stage 7 can replace index.html independently.
	return r.bindPaperFiles(build.PaperPDFSHA256, build.PaperTeXSHA256, draftHTMLFile, build.ExplorerDraftSHA256)
}

func (r *snapshot) bindPaperFiles(pdfHash, texHash, htmlFile, htmlHash string) bool {
	pdf := r.bound(6, pdfFile, pdfHash)
	tex := r.bound(6, texFile, texHash)
	html := false
	if htmlHash == "" {
		r.invalid(6, buildFile)
	} else {
		html = r.bound(6, htmlFile, htmlHash)
	}
	if pdf && !bytes.HasPrefix(r.raw[pdfFile], []byte("%PDF-")) {
		r.invalid(6, pdfFile)
		return false
	}
	return pdf && tex && html
}

func (r *snapshot) paper() {
	built := r.buildBindings()
	var claims pipeline.ClaimMap
	var metrics map[string]any
	tables := r.decode(6, tablesFile, &metrics)
	if !r.decode(6, claimsFile, &claims) {
		return
	}
	for _, c := range claims.Claims {
		if c.AuditReceiptSHA256 != r.Files[auditFile] {
			r.invalid(6, claimsFile)
			return
		}
	}
	if !built || len(claims.Claims) == 0 || r.Files[auditFile] == "" || r.leanConflict() {
		return
	}
	if err := r.lean.matchClaims(claims.Claims, string(r.raw[texFile]), r.Files[auditFile]); err != nil {
		r.invalid(6, claimsFile)
		return
	}
	if tables {
		r.set(6, "complete")
	}
}

func (r *snapshot) review(receipt, report string) (string, bool) {
	var review pipeline.Review
	if !r.decode(7, receipt, &review) {
		return "", false
	}
	verdict := review.Verdict
	// Run lists bypass projection. Never turn a redacted string into an approval.
	if cleanText(verdict) != verdict {
		verdict = ""
	}
	if !r.bound(7, report, review.ReportSHA256) {
		return verdict, false
	}
	actual := pipeline.Bindings{PaperTeXSHA256: r.Files[texFile], PaperPDFSHA256: r.Files[pdfFile], ClaimMapSHA256: r.Files[claimsFile], AuditReceiptSHA256: r.Files[auditFile]}
	if review.Bindings != actual || actual.PaperTeXSHA256 == "" || actual.PaperPDFSHA256 == "" || actual.ClaimMapSHA256 == "" || actual.AuditReceiptSHA256 == "" {
		r.invalid(7, receipt)
		return verdict, false
	}
	return verdict, true
}

func (r *snapshot) fingerprint(stage int, paths ...string) {
	parts := []string{fmt.Sprintf("s%d", stage)}
	for _, name := range paths {
		if r.Files[name] == "" {
			return
		}
		parts = append(parts, r.Files[name])
	}
	r.Fingerprints[stage] = sha([]byte(strings.Join(parts, ":")))
}

// Mirror pipeline.singleVerdict on the bound, unredacted bytes. Count even
// empty or unknown verdict lines before interpreting the decision.
var verdictLine = regexp.MustCompile(`(?im)^[ \t]*(?:(?:final|editorial)[ \t]+)?verdict[ \t]*:(.*)$`)

func singleVerdict(report []byte, want string) bool {
	matches := verdictLine.FindAllSubmatch(report, 2)
	if len(matches) != 1 {
		return false
	}
	value := strings.TrimSpace(string(matches[0][1]))
	value = strings.TrimSpace(strings.TrimSuffix(value, "."))
	return value == want || value == "**"+want+"**"
}

func (r *snapshot) reviewsApproved(formal, referee string) bool {
	return r.Stages[6] == "complete" && formal == "APPROVE" &&
		(referee == "READY_FOR_ARXIV" || referee == "APPROVED_FOR_ARCHIVE") &&
		singleVerdict(r.raw[formalReport], formal) && singleVerdict(r.raw[refereeReport], referee)
}

func (r *snapshot) reviews() {
	formal, formalBound := r.review(formalFile, formalReport)
	referee, refereeBound := r.review(refereeFile, refereeReport)
	// A complete set of reports is reviewable even when it requests changes.
	if formalBound && refereeBound && len(bytes.TrimSpace(r.raw[defenseFile])) >= 200 {
		r.set(7, "complete")
	}
	if r.Stages[6] != "missing" {
		r.RefereeStatus = &RefereeStatus{
			FormalistVerdict: formal, RefereeVerdict: referee,
			Approved: r.reviewsApproved(formal, referee),
		}
	}
	r.fingerprint(6, pdfFile, texFile, claimsFile)
	r.fingerprint(7, formalReport, refereeReport, defenseFile, pdfFile, texFile, claimsFile, auditFile)
}

func (r *snapshot) freshForLaunch() bool {
	for _, name := range []string{waveFile, metaFile, auditFile, guardFile} {
		if r.Files[name] != "" || r.bad[name] {
			return false
		}
	}
	return true
}

// No policy means no trust anchor. The actual verifier checks signatures,
// sweep (not vote) time, chronology and the policy's <=24h TTL cap.
func (s *Scanner) eligible(r *snapshot) bool {
	if !r.IntegrityOK || !r.freshForLaunch() || r.Stages[2] != "complete" || s.policy == "" {
		return false
	}
	policy, err := novelty.LoadPolicy(s.policy)
	if err != nil {
		return false
	}
	manifest, err := r.problem.ToCandidateManifest()
	var signed novelty.ClearanceBundle
	if err != nil || novelty.Decode(r.raw[admission.ClearancePath], &signed) != nil || !reflect.DeepEqual(signed.Manifest, manifest) {
		return false
	}
	return novelty.VerifyClearance(signed, policy, r.problem.ProverFamily, s.now()) == nil
}

func (r *snapshot) metadata(name string) any {
	if r.bad[name] {
		return nil
	}
	var v map[string]any
	dec := json.NewDecoder(bytes.NewReader(r.raw[name]))
	dec.UseNumber()
	if dec.Decode(&v) != nil {
		return nil
	}
	return cleanValue(v)
}

func (r *snapshot) project() {
	r.Title, r.Track = cleanText(r.problem.Title), cleanText(r.problem.Track)
	r.Problem, r.Score, r.Falsify = r.metadata(admission.ProblemPath), r.metadata(admission.ScorecardPath), r.metadata(admission.ReceiptPath)
	if r.Files[admission.ClearancePath] != "" {
		r.Novelty = projection(map[string]any{"verdict": r.bundle.Vote.Verdict, "checked_at": r.bundle.Sweep.CheckedAt, "ttl_hours": r.bundle.Sweep.TTLHours, "search": r.bundle.Sweep.Layer1Verdict, "comparison": r.bundle.Sweep.Layer2State})
	}
	r.Meta, r.Guard, r.Audit = r.metadata(metaFile), r.metadata(guardFile), r.metadata(auditFile)
	r.Build, r.Tables = r.metadata(buildFile), r.metadata(tablesFile)
	r.Formalist, r.Referee = r.metadata(formalFile), r.metadata(refereeFile)
	r.Claims = r.lean.Claims
}

// Optional inputs never reach raw, Files, the stage machine or verdict
// fingerprints. Charge even malformed data against a single per-scan budget.
type projectionBudget int64

func (b *projectionBudget) read(root *os.Root, name string) ([]byte, error) {
	raw, err := readArtifact(root, name, int64(*b))
	*b -= projectionBudget(len(raw))
	return raw, err
}

func (p *proofProjection) warn(message string) {
	// Only static labels, never errors, directory entries or producer text.
	if !slices.Contains(p.OptionalProjectionWarnings, message) {
		p.OptionalProjectionWarnings = append(p.OptionalProjectionWarnings, message)
	}
}

func (p *proofProjection) unavailable(label string, err error, expected bool) {
	if err != nil && (expected || !errors.Is(err, fs.ErrNotExist)) {
		p.warn(label + " unavailable or over the projection budget.")
	}
}

func (p *proofProjection) capture(root *os.Root, id string) {
	stage, err := openChild(root, "04_proof")
	if errors.Is(err, fs.ErrNotExist) {
		return
	}
	if err != nil {
		p.warn("Proof projections unavailable.")
		return
	}
	defer stage.Close()
	budget := projectionBudget(maxProjectionBytes)
	prov, provErr := budget.read(stage, provenanceFile)
	graph, graphErr := budget.read(stage, proofGraph)
	log, logErr := budget.read(stage, warningLog)
	var v2, expectReviews bool
	if provErr == nil {
		v2, expectReviews = p.provenance(prov, id)
	}
	var nodes map[string]*proof.ProofNode
	if graphErr == nil {
		nodes = p.graphNodes(graph)
	}
	if logErr == nil {
		p.warnings(log, nodes)
	}
	reviewsErr := p.reviews(stage, id, &budget)
	// Older runs may have a graph and v1 provenance but no advisory logs.
	// The producer creates the review directory lazily, not on every run.
	current := v2 || logErr == nil || reviewsErr == nil
	p.unavailable("Proof provenance", provErr, current)
	p.unavailable("Proof graph", graphErr, current)
	p.unavailable("Falsifier log", logErr, current)
	p.unavailable("Critic reviews", reviewsErr, expectReviews)
}

func (p *proofProjection) graphNodes(raw []byte) map[string]*proof.ProofNode {
	var graph proof.ProofGraph
	if jsonv2.Unmarshal(raw, &graph) != nil || graph.Nodes == nil || graph.SchemaVersion != proof.ProofGraphSchema {
		p.warn("Malformed proof graph.")
		return nil
	}
	latest := make(map[string]*proof.ProofNode, len(graph.Nodes))
	for i := range graph.Nodes {
		n := &graph.Nodes[i]
		if n.ID == "" || n.NodeRevision < 1 {
			p.warn("Malformed proof graph node.")
			continue
		}
		old := latest[n.ID]
		switch {
		case old == nil || n.NodeRevision > old.NodeRevision:
			latest[n.ID] = n
		case n.NodeRevision == old.NodeRevision:
			p.warn("Ambiguous proof graph revision.")
			latest[n.ID] = &proof.ProofNode{NodeRevision: n.NodeRevision}
		}
	}
	return latest
}

func publicIdentifier(s string) bool {
	return publicID.MatchString(s) && publicKey(s)
}

func publicWarningNode(w proof.FalsifyWarning) bool {
	if publicIdentifier(w.NodeID) {
		return true
	}
	// helperGate uses <branch>:Solution/<module>.lean#<decl>. Bind the
	// prefix to the branch already checked by FalsifyWarning.Validate.
	rest, ok := strings.CutPrefix(w.NodeID, w.BranchID+":Solution/")
	if !ok || len(w.NodeID) > 256 || !publicKey(w.NodeID) || hostPath.MatchString(rest) {
		return false
	}
	module, decl, ok := strings.Cut(rest, ".lean#")
	return ok && fs.ValidPath(module) && helperPath.MatchString(module) && helperDecl.MatchString(decl)
}

func mappedDeclaration(w proof.FalsifyWarning, n *proof.ProofNode) string {
	if n == nil || n.NodeRevision != w.NodeRevision || n.Status == "superseded" ||
		n.BranchID != "" && n.BranchID != w.BranchID || n.LeanStatementSHA256 != "" && n.LeanStatementSHA256 != w.LeanStatementSHA256 {
		return ""
	}
	decl := cmp.Or(n.LeanDeclID, n.Name)
	if !publicIdentifier(decl) {
		return ""
	}
	return decl
}

func (p *proofProjection) warnings(raw []byte, nodes map[string]*proof.ProofNode) {
	for line := range bytes.Lines(raw) {
		if len(p.FalsifyWarnings) == maxWarnings {
			p.warn("Only the first 500 falsifier warnings are shown.")
			break
		}
		var w proof.FalsifyWarning
		if jsonv2.Unmarshal(line, &w) != nil || w.Validate() != nil || !publicWarningNode(w) {
			p.warn("Malformed falsifier warning.")
			continue
		}
		// The producer emits two fixed explanations. Never relay arbitrary
		// diagnostics (which can include paths, coordinates or secrets).
		detail := ""
		switch w.Detail {
		case "hypotheses unsatisfiable", "numerical evidence only; not a kernel refutation":
			detail = w.Detail
		}
		p.FalsifyWarnings = append(p.FalsifyWarnings, FalsifyWarningProjection{
			WarningID: w.WarningID, BranchID: w.BranchID, NodeID: w.NodeID, NodeRevision: w.NodeRevision,
			LeanStatementSHA256: w.LeanStatementSHA256, DefectClass: w.DefectClass, NormalizedMargin: w.NormalizedMargin,
			Detail: detail, MappedDecl: mappedDeclaration(w, nodes[w.NodeID]),
		})
	}
}

func reviewFiles(dir *os.Root) ([]string, error) {
	f, err := dir.Open(".")
	if err != nil {
		return nil, err
	}
	defer f.Close()
	// Bound directory metadata too, including empty and non-JSON files.
	const maxEntries = 4096
	names, err := f.Readdirnames(maxEntries + 1)
	if err != nil && !errors.Is(err, io.EOF) || len(names) > maxEntries {
		return nil, errArtifact
	}
	names = slices.DeleteFunc(names, func(name string) bool { return !strings.HasSuffix(name, ".json") })
	if len(names) == 0 {
		return nil, fs.ErrNotExist
	}
	slices.Sort(names)
	return names, nil
}

func (p *proofProjection) reviews(stage *os.Root, id string, budget *projectionBudget) error {
	dir, err := openChild(stage, criticDir)
	if err != nil {
		return err
	}
	defer dir.Close()
	names, err := reviewFiles(dir)
	if err != nil {
		return err
	}
	for _, name := range names {
		raw, err := budget.read(dir, name)
		if err != nil {
			p.warn("Critic review unavailable or over the projection budget.")
			continue
		}
		var review proof.CriticReviewRecord
		if jsonv2.Unmarshal(raw, &review) != nil || review.RunID != id || review.Validate() != nil {
			p.warn("Malformed critic review.")
			continue
		}
		p.CriticReviews = append(p.CriticReviews, projectReview(review))
	}
	slices.SortStableFunc(p.CriticReviews, func(a, b CriticReviewProjection) int {
		return cmp.Or(cmp.Compare(a.WaveEpoch, b.WaveEpoch), cmp.Compare(a.BranchID, b.BranchID), cmp.Compare(a.Revision, b.Revision))
	})
	return nil
}

func projectReview(r proof.CriticReviewRecord) CriticReviewProjection {
	// Only the producer-validated categories, never free-form finding text.
	categories := []string{}
	for _, f := range r.Findings {
		if !slices.Contains(categories, f.Category) {
			categories = append(categories, f.Category)
		}
	}
	summary := strings.ReplaceAll(strings.Join(categories, ", "), "_", " ")
	if summary == "" {
		summary = "No findings reported"
	}
	return CriticReviewProjection{WaveEpoch: r.WaveEpoch, BranchID: r.BranchID, Revision: r.Revision,
		Verdict: r.Verdict, CriticFamily: r.CriticFamily, FindingCount: len(r.Findings), Summary: summary}
}

func (p *proofProjection) provenance(raw []byte, id string) (v2, expectReviews bool) {
	var envelope proof.ProofEnvelope
	if jsonv2.Unmarshal(raw, &envelope) != nil || envelope.Provenance.RunID != id {
		p.warn("Malformed proof provenance.")
		return false, false
	}
	prov := envelope.Provenance
	switch prov.SchemaVersion {
	case proof.ProofProvenanceSchemaV1:
		return false, false
	case proof.ProofProvenanceSchema:
		if len(prov.OpenProverModels) != 0 {
			p.OpenProverSummary = summarizeModels(prov.OpenProverModels)
			if p.OpenProverSummary == nil {
				p.warn("Malformed open-prover attribution.")
			}
		}
		return true, prov.CriticReviewsSHA256 != ""
	default:
		p.warn("Unknown proof provenance version.")
		return false, false
	}
}

func summarizeModels(models []proof.OpenProverAttribution) *OpenProverSummary {
	var totalMilli int64
	s := &OpenProverSummary{}
	for _, m := range models {
		// Validate pins the public model/GPU tuple and bounds leaves by calls.
		if m.Validate() != nil || m.Calls > math.MaxInt-s.ColabCalls || m.CumulativeCUMilli > math.MaxInt64-totalMilli {
			return nil
		}
		totalMilli += m.CumulativeCUMilli
		s.ColabCalls += m.Calls
		s.ColabVerifiedLeaves += m.VerifiedLeaves
		s.Models = append(s.Models, OpenProverModelProjection{
			ModelID: m.ModelID, ModelRevisionSHA: m.ModelRevisionSHA, GPU: m.GPU, EffectiveDtype: m.EffectiveDtype,
			Calls: m.Calls, VerifiedLeaves: m.VerifiedLeaves, CumulativeCU: float64(m.CumulativeCUMilli) / 1000,
		})
	}
	s.TotalColabCU = float64(totalMilli) / 1000
	return s
}

func (s *Scanner) Scan(id string) (*snapshot, error) {
	root, err := s.open(id)
	if err != nil {
		return nil, err
	}
	defer root.Close()
	r := scanEvidence(root, id)
	r.Eligible = s.eligible(r)
	r.project()
	r.proofProjection.capture(root, id)
	return r, nil
}

func scanEvidence(root *os.Root, id string) *snapshot {
	r := newSnapshot(id)
	r.inventory(root)
	r.intake()
	r.noveltyStage()
	r.falsification()
	r.verify()
	r.index()
	r.proof()
	r.paper()
	r.reviews()
	r.IntegrityOK = len(r.Issues) == 0
	r.HistoricalComplete = r.IntegrityOK && r.Stages[4] == "complete"
	return r
}

func (r *snapshot) leanConflict() bool {
	if r.bad[admission.ChallengePath] || r.bad[admission.ProblemPath] || r.bad[auditFile] {
		return true
	}
	if r.Files[admission.ChallengePath] != "" && r.Stages[0] != "complete" {
		return true
	}
	return r.Stages[3] == "invalid" || r.Stages[4] == "invalid"
}

var documentPaths = map[string]string{
	"Challenge.lean": admission.ChallengePath, "BARRIER_REPORT.md": barrierFile, "paper.tex": texFile, "paper.pdf": pdfFile,
	"FORMALIST_AUDIT.md": formalReport, "REFEREE_AUDIT.md": refereeReport, "DEFENSE_RU.md": defenseFile,
}

func (r *snapshot) docConflict(path string) bool {
	if r.bad[path] {
		return true
	}
	switch path {
	case pdfFile, texFile:
		return r.Files[buildFile] == "" || r.bad[buildFile]
	case formalReport:
		return r.Files[formalFile] == "" || r.bad[formalFile]
	case refereeReport:
		return r.Files[refereeFile] == "" || r.bad[refereeFile]
	case defenseFile, barrierFile:
		return false
	default:
		return r.leanConflict()
	}
}

func documentPath(name string) string {
	if fs.ValidPath(name) && strings.HasPrefix(name, "Solution/") && strings.HasSuffix(name, ".lean") {
		return "04_proof/" + name
	}
	return documentPaths[name]
}

// Both Lean endpoints serve the same source. Keep the legacy runtime scrub
// for in-progress edits, but never treat Lean identifiers as metadata fields.
func (r *snapshot) leanSource(source string) string {
	if r.Stages[4] == "complete" {
		return source
	}
	return cleanRuntime(source)
}

func (r *snapshot) document(name string) ([]byte, string, error) {
	path := documentPath(name)
	if path == "" {
		return nil, "", fs.ErrNotExist
	}
	b, ok := r.raw[path]
	if !ok && !r.bad[path] {
		return nil, "", fs.ErrNotExist
	}
	if r.docConflict(path) {
		return nil, "", errConflict
	}
	if strings.HasSuffix(path, ".lean") {
		b = []byte(r.leanSource(string(b)))
	} else if path != pdfFile {
		b = []byte(cleanText(string(b)))
	}
	return b, r.Files[path], nil
}

type WorkEvent struct {
	Kind        string `json:"kind"`
	Stage       int    `json:"stage,omitempty"`
	Summary     string `json:"summary"`
	Detail      string `json:"detail,omitempty"`
	Timestamp   string `json:"ts_utc,omitempty"`
	HintID      string `json:"hint_id,omitempty"`
	Wave        int    `json:"wave,omitempty"`
	Declaration string `json:"declaration,omitempty"`
}

func (r *snapshot) declaration(id string) string {
	for _, n := range r.lean.Nodes {
		if n.ID != id {
			continue
		}
		lines := strings.Split(r.lean.Sources[n.File], "\n")
		return fmt.Sprintf("%s:%d–%d\n%s", n.File, n.Start, n.End, strings.Join(lines[n.Start-1:n.End], "\n"))
	}
	return id
}

func (r *snapshot) milestones() []WorkEvent {
	names := []string{"Problem", "Prior art", "Falsification", "Proof", "Verification", "Paper", "Peer review"}
	events := []WorkEvent{}
	for i, state := range r.Stages {
		if state == "missing" {
			continue
		}
		events = append(events, WorkEvent{Kind: "milestone", Stage: i + 1, Summary: names[i] + ": " + state})
	}
	if r.Stages[0] == "complete" {
		events = append(events, WorkEvent{Kind: "problem", Stage: 1, Summary: r.Title, Detail: r.problem.Statement})
	}
	if r.Stages[1] == "complete" {
		events = append(events, WorkEvent{Kind: "progress", Stage: 2, Summary: "The prior-art review found no matching result.", Timestamp: r.bundle.Vote.CheckedAt})
	}
	if r.Stages[2] == "complete" {
		events = append(events, WorkEvent{Kind: "progress", Stage: 3, Summary: fmt.Sprintf("Survived %d test points; admission score %d/40.", r.falsify.CheckedPoints, r.score.Sum), Timestamp: r.falsify.ExecutedAt})
	}
	if !r.leanConflict() {
		events = append(events, r.proofProgress()...)
	}
	slices.SortStableFunc(events, func(a, b WorkEvent) int { return a.Stage - b.Stage })
	return events
}

func (r *snapshot) declarationEvents() []WorkEvent {
	lines := map[string][]string{}
	events := []WorkEvent{}
	for _, n := range r.lean.Nodes {
		if n.File == "Challenge.lean" {
			continue
		}
		if lines[n.File] == nil {
			lines[n.File] = strings.Split(r.lean.Sources[n.File], "\n")
		}
		decl := strings.Join(lines[n.File][n.Start-1:n.End], "\n")
		statement, _, _ := strings.Cut(decl, ":=")
		summary := fmt.Sprintf("%s %s · %d explicit dependencies", n.Kind, n.Name, len(n.Deps))
		detail := strings.TrimSpace(statement)
		if len(n.Deps) > 0 {
			detail += "\nUses: " + strings.Join(n.Deps, ", ")
		}
		events = append(events, WorkEvent{Kind: "progress", Stage: 4, Summary: summary, Detail: detail, Declaration: n.ID})
	}
	return events
}

func (r *snapshot) proofProgress() []WorkEvent {
	events := []WorkEvent{}
	for _, warning := range r.FalsifyWarnings {
		detail := fmt.Sprintf("%s · %s r%d", warning.BranchID, warning.NodeID, warning.NodeRevision)
		if warning.Detail != "" {
			detail += " · " + warning.Detail
		}
		events = append(events, WorkEvent{Kind: "soft_warning", Stage: 4, Declaration: warning.MappedDecl, Detail: detail,
			Summary: fmt.Sprintf("SOFT_WARNING · %s · normalized margin %g", warning.DefectClass, warning.NormalizedMargin)})
	}
	for _, review := range r.CriticReviews {
		events = append(events, WorkEvent{Kind: "critic_review", Stage: 4, Wave: review.WaveEpoch,
			Summary: fmt.Sprintf("Pre-Lean Critic · %s r%d · %s", review.BranchID, review.Revision, review.Verdict),
			Detail:  fmt.Sprintf("%s · findings: %d · %s", review.CriticFamily, review.FindingCount, review.Summary)})
	}
	if r.Stages[3] != "missing" {
		detail := r.declaration(r.problem.ChallengeDecl) + "\n→\n" + r.declaration(r.problem.TargetDecl)
		events = append(events, WorkEvent{Kind: "comparison", Stage: 4, Summary: "Challenge vs Solution", Detail: detail, Wave: r.WavesDisplay})
		events = append(events, r.declarationEvents()...)
		if r.Stages[3] == "barrier" {
			events = append(events, WorkEvent{Kind: "barrier", Stage: 4, Summary: "The target remains unproved.", Detail: string(r.raw[barrierFile]), Wave: r.WavesDisplay})
		}
	}
	if r.Stages[4] == "complete" {
		events = append(events, WorkEvent{Kind: "receipt", Stage: 5, Summary: "Comparator and Lean checker passed; 0 sorry.", Detail: r.Files[auditFile], Timestamp: r.receipt.TimestampUTC})
	}
	for _, claim := range r.Claims {
		events = append(events, WorkEvent{Kind: "claim", Stage: 6, Summary: claim.Title, Detail: claim.TeXLabel + " → " + claim.LeanDecl})
	}
	return events
}

// Deliberately not the audit feed. Share only scientific run actions, with no
// account, launch arguments, terminal coordinates or private admin activity.
func (db *DB) worklog(ctx context.Context, r *snapshot, hints []pipeline.HintEvent) ([]WorkEvent, error) {
	events := r.milestones()
	for _, h := range hints {
		events = append(events, WorkEvent{Kind: "hint", Stage: 4, Summary: "Hint " + h.Status, HintID: h.HintID, Timestamp: h.Timestamp, Detail: h.Body, Wave: h.Wave})
	}
	rows, err := db.sql.QueryContext(ctx, `SELECT event,created_at FROM audit_log WHERE run_id=? AND event IN ('stage_started','stage_stopped','stage_restarted','child_run_scaffolded','budget_updated') ORDER BY id`, r.ID)
	actions, err := collect(rows, err, func(row *sql.Rows, e *WorkEvent) error {
		var at int64
		var name string
		if err := row.Scan(&name, &at); err != nil {
			return err
		}
		e.Kind, e.Summary, e.Timestamp = "owner_action", strings.ReplaceAll(name, "_", " "), time.Unix(at, 0).UTC().Format(time.RFC3339)
		return nil
	})
	return append(events, actions...), err
}
