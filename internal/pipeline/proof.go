package pipeline

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/explorer"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
)

const (
	proofDir       = "04_proof"
	solutionDir    = proofDir + "/Solution"
	guardPath      = proofDir + "/guard_state.json"
	wavePath       = proofDir + "/wave_state.json"
	metaPath       = proofDir + "/run_meta.json"
	provenancePath = proofDir + "/proof_provenance.json"
	legacyPath     = proofDir + "/legacy_run_attestation.json"
	tracePath      = proofDir + "/citations_trace.json"
	barrierPath    = proofDir + "/BARRIER_REPORT.md"
	verifyDir      = "05_verify"
	auditPath      = verifyDir + "/audit-receipt.json"

	proved    = "proved"
	barrier   = "barrier_documented"
	exhausted = "budget_exhausted"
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
	case "": // Original controller and historical runs have no v4 fields.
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
		// T06 retires the unsigned pre-v4 controller. Do not allow this
		// compatibility path to discard an identifiable v4 generation.
		if r.meta.Stage4Mode != "" || present(r.root, proofDir+"/run_ledger.jsonl") || present(r.root, tracePath) {
			return errors.New("missing proof provenance")
		}
		if r.archival && present(r.root, legacyPath) {
			source, err := authenticateSource(r.root, r.policy, r.problem.ChallengeSHA256, "")
			if err != nil || source.runID != r.problem.RunID || source.prover != r.meta.ProverFamily {
				return errors.New("invalid historical proof attestation")
			}
			r.meta.ContributingFamilies = source.families
		}
		return nil
	}
	if err != nil {
		return err
	}
	p, err := proof.VerifyProvenance(r.root.Name(), r.policy)
	if err != nil {
		return fmt.Errorf("proof provenance: %w", err)
	}
	// VerifyProvenance validated the complete metadata projection. Pin
	// these exact reads too, including mode-dependent budget checks above.
	if !p.Authoritative || p.RunID != r.problem.RunID || p.ChallengeSHA256 != r.problem.ChallengeSHA256 ||
		p.RunMetaSHA256 != metaHash || p.GuardStateSHA256 != guardHash {
		return errors.New("unauthorized or mismatched proof provenance")
	}
	r.bindingsV2.CitationsTraceSHA256 = p.CitationsTraceSHA256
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
	case r.meta.Status == barrier && r.problem.Mode == admission.Moonshot:
		_, err := document(r.root, barrierPath, maxDocument)
		return err
	case r.meta.Status == exhausted && r.problem.Mode == admission.Standard:
		return nil
	}
	return errors.New("invalid proof status for mode")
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
