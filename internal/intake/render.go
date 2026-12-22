package intake

import (
	"context"
	"crypto/rand"
	"encoding/hex"
	"encoding/json/jsontext"
	jsonv2 "encoding/json/v2"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"syscall"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/intake/evidence"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/v6/tracks"
	"autoresearcher/internal/v6/verifier"
)

const (
	intakeDirName       = "01_intake"
	extractsRelPath     = "01_intake/source_extracts.md"
	dossierRelPath      = "01_intake/intake_dossier.json"
	problemDraftRel     = "01_intake/problem.draft.json"
	challengeDraftRel   = "01_intake/Challenge.draft.lean"
	problemStarterRel   = "01_intake/problem.json"
	challengeStarterRel = "01_intake/Challenge.lean"
)

var postIntakeStages = []string{
	"02_novelty",
	"03_falsify",
	"04_proof",
	"05_verify",
	"06_paper",
	"07_referee",
}

var (
	// Mirrors the exact trigger regexes in internal/paper/bibverify.go:445-448.
	extractTriggerSHARe   = regexp.MustCompile(`(?i)\b(source_pdf_sha256|sha-?256)(\s*[:=]?\s*)([a-f0-9]{64})\b`)
	extractTriggerPagesRe = regexp.MustCompile(`(?i)\b(verified_pages|physical\s+(?:pp?\.|pages?))(\s*[:=]?\s*)(\[[^\]\n]*\]|[0-9]+(?:\s*[-–—]\s*[0-9]+)?(?:\s*,\s*[0-9]+(?:\s*[-–—]\s*[0-9]+)?)*)`)
	extractCanonicalKeyRe = regexp.MustCompile(`(?i)\bcanonical_id\b`)
)

// NeutralizeExcerptTriggers prevents untrusted PDF text or titles from forging
// or poisoning paper.ParseSourceExtracts metadata blocks while keeping citations
// (like arXiv IDs and DOIs) human-readable.
func NeutralizeExcerptTriggers(text string) string {
	// ParseSourceExtracts strips backticks and "**" before matching regexes,
	// so normalize them first to prevent split-token reassembly.
	s := strings.ReplaceAll(text, "`", "'")
	for strings.Contains(s, "**") {
		s = strings.ReplaceAll(s, "**", "* *")
	}
	s = extractTriggerSHARe.ReplaceAllString(s, "${1} (excerpt) ${3}")
	s = extractTriggerPagesRe.ReplaceAllString(s, "${1} (excerpt) ${3}")
	s = extractCanonicalKeyRe.ReplaceAllString(s, "canonical_id_quoted")
	return s
}

func safeMarkdownLine(s string) string {
	s = cleanSingleLine(s)
	s = NeutralizeExcerptTriggers(s)
	if s == "" {
		return "Untitled Source"
	}
	return s
}

func formatPageIntList(pages []int) string {
	parts := make([]string, len(pages))
	for i, p := range pages {
		parts[i] = strconv.Itoa(p)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

// RenderSourceExtracts renders 01_intake/source_extracts.md and executes the
// mandatory fail-closed paper.ParseSourceExtracts self-check before returning.
func RenderSourceExtracts(dossier Dossier) ([]byte, error) {
	var b strings.Builder
	b.WriteString("# Stage 0 Research Intake — Source Extracts\n\n")
	b.WriteString("Topic: ")
	b.WriteString(safeMarkdownLine(dossier.Topic))
	b.WriteString("\nGenerated UTC: ")
	b.WriteString(dossier.GeneratedUTC)
	b.WriteString("\n\n## Sources\n")

	publicCount := 0
	for _, src := range dossier.IngestedSources {
		b.WriteString("\n### ")
		b.WriteString(safeMarkdownLine(src.Title))
		if src.Year > 0 {
			fmt.Fprintf(&b, " (%d)", src.Year)
		}
		b.WriteString("\n\n")

		if src.HasPublicCanonicalID {
			publicCount++
			b.WriteString("canonical_id: ")
			b.WriteString(src.SourceID)
			b.WriteByte('\n')
		} else {
			// Private local or non-canonical sources MUST NOT emit canonical_id:
			// so paper.ParseSourceExtracts cleanly ignores them without mutation.
			b.WriteString("local_source_id: ")
			b.WriteString(src.SourceID)
			b.WriteByte('\n')
		}
		b.WriteString("source_pdf_sha256: ")
		b.WriteString(src.SourcePDFSHA256)
		b.WriteByte('\n')
		b.WriteString("verified_pages: ")
		b.WriteString(formatPageIntList(src.VerifiedPages))
		b.WriteString("\n\n")

		b.WriteString("#### Key Statements\n\n")
		if len(src.KeyStatements) == 0 {
			b.WriteString("- (none detected on selected physical pages)\n")
		} else {
			for _, ks := range src.KeyStatements {
				fmt.Fprintf(&b, "- [p. %d] %s: %s\n", ks.PhysicalPage, safeMarkdownLine(ks.Kind), safeMarkdownLine(ks.Heading))
			}
		}
		b.WriteString("\n#### Physical-Page Excerpts\n")
		for _, ex := range src.excerpts {
			neutralized := NeutralizeExcerptTriggers(ex.Text)
			lines := strings.Split(neutralized, "\n")
			b.WriteByte('\n')
			for i, line := range lines {
				if i == 0 {
					fmt.Fprintf(&b, "> [p. %d] %s\n", ex.PhysicalPage, line)
				} else if strings.TrimSpace(line) == "" {
					b.WriteString(">\n")
				} else {
					fmt.Fprintf(&b, "> %s\n", line)
				}
			}
		}
	}

	rendered := []byte(b.String())

	// Mandatory fail-closed self-check against the live paper.ParseSourceExtracts parser.
	bindings, err := paper.ParseSourceExtracts(rendered)
	if err != nil {
		return nil, fmt.Errorf("source_extracts.md self-check failed: %w", err)
	}
	if len(bindings) != publicCount {
		return nil, fmt.Errorf("source_extracts.md self-check binding count mismatch: got %d, want %d", len(bindings), publicCount)
	}
	for _, src := range dossier.IngestedSources {
		if !src.HasPublicCanonicalID {
			if _, exists := bindings[src.SourceID]; exists {
				return nil, fmt.Errorf("source_extracts.md self-check unexpectedly bound non-public source %q", src.SourceID)
			}
			continue
		}
		binding, ok := bindings[src.SourceID]
		if !ok {
			return nil, fmt.Errorf("source_extracts.md self-check missing binding for %q", src.SourceID)
		}
		if binding.CanonicalID != src.SourceID || binding.SourcePDFSHA256 != src.SourcePDFSHA256 || !slices.Equal(binding.VerifiedPages, src.VerifiedPages) {
			return nil, fmt.Errorf("source_extracts.md self-check mismatch for %q", src.SourceID)
		}
	}
	return rendered, nil
}

func safeLeanCommentLine(s string) string {
	s = cleanSingleLine(s)
	s = strings.ReplaceAll(s, "/-", "/ -")
	s = strings.ReplaceAll(s, "-/", "- /")
	return s
}

// RenderChallengeDraft renders a clean Lean 4 skeleton that passes
// verifier.ScanStaticForbidden with sorry == 0 and 0 forbidden axioms.
func RenderChallengeDraft(dossier Dossier) ([]byte, error) {
	var b strings.Builder
	b.WriteString("/-\n")
	b.WriteString("Stage 0 Research Intake — Challenge Draft\n")
	b.WriteString("Topic: ")
	b.WriteString(safeLeanCommentLine(dossier.Topic))
	b.WriteString("\nSources: see 01_intake/source_extracts.md (")
	b.WriteString(strconv.Itoa(len(dossier.IngestedSources)))
	b.WriteString(" verified PDF source(s))\n")
	shown := 0
	for _, src := range dossier.IngestedSources {
		for _, ks := range src.KeyStatements {
			if shown >= 8 {
				break
			}
			fmt.Fprintf(&b, "  - [%s p. %d] %s\n", safeLeanCommentLine(src.SourceID), ks.PhysicalPage, safeLeanCommentLine(ks.Heading))
			shown++
		}
		if shown >= 8 {
			break
		}
	}
	b.WriteString("-/\n\n")
	b.WriteString("namespace Challenge\n\n")
	b.WriteString("/-- Replace with the formalized mathematical conjecture before Stage 2 novelty clearance. -/\n")
	b.WriteString("def TODO_target : Prop := True\n\n")
	b.WriteString("end Challenge\n")

	rendered := []byte(b.String())
	sorryCount, forbidden := verifier.ScanStaticForbidden(string(rendered))
	if sorryCount != 0 || len(forbidden) != 0 {
		return nil, fmt.Errorf("Challenge.draft.lean static check failed: sorry=%d forbidden=%v", sorryCount, forbidden)
	}
	return rendered, nil
}

// RenderProblemDraft marshals a real 26-field closed-schema admission.Problem
// (ar.run.problem.v1) and verifies it round-trips cleanly through novelty.Decode.
func RenderProblemDraft(dossier Dossier, challengeDraft []byte) ([]byte, error) {
	parentDOIs := []string{}
	seenDOI := map[string]bool{}
	for _, src := range dossier.IngestedSources {
		if src.HasPublicCanonicalID && strings.HasPrefix(src.SourceID, "doi:") {
			bare := strings.TrimPrefix(src.SourceID, "doi:")
			if bare != "" && !seenDOI[bare] {
				seenDOI[bare] = true
				parentDOIs = append(parentDOIs, bare)
			}
		}
	}

	searchTerms := make([]string, 0, len(dossier.Queries))
	for _, q := range dossier.Queries {
		if t := strings.TrimSpace(q); t != "" {
			searchTerms = append(searchTerms, t)
		}
	}
	if len(searchTerms) == 0 {
		searchTerms = []string{"TODO_public_search_term"}
	}

	topicLine := cleanSingleLine(dossier.Topic)
	if topicLine == "" {
		topicLine = "TODO_topic"
	}

	problem := admission.Problem{
		SchemaVersion:       admission.ProblemSchema,
		RunID:               "TODO_run_id",
		Title:               topicLine,
		Statement:           "TODO_statement: " + topicLine,
		Mode:                admission.Standard,
		DomainProfile:       "general-math",
		Track:               "track2",
		ProblemID:           "TODO_problem_id",
		ExecutionKind:       novelty.Lean,
		ProverFamily:        "openai",
		ProverModel:         "gpt-6.3-astra",
		ReviewerFamily:      "google",
		RefereeFamily:       "anthropic",
		TargetDecl:          "Challenge.TODO_target",
		ChallengeDecl:       "Challenge.TODO_target",
		ChallengeFile:       admission.ChallengePath,
		ChallengeSHA256:     sha256Hex(challengeDraft),
		CanonicalParams:     map[string]any{"challenge_decl": "Challenge.TODO_target"},
		ParentDOIs:          parentDOIs,
		PublicSearchTerms:   searchTerms,
		ExplicitGitHubRepos: []string{},
		PublicBenchmark:     false,
		Comparators:         []admission.Comparator{},
		TargetVenue:         "TODO_target_venue",
		BudgetCap: admission.BudgetCap{
			MaxWallMinutes:               240,
			MaxWaves:                     8,
			StallWaves:                   2,
			RequireBarrierArtifactOnStop: false,
		},
		StructuredCriteria: admission.StructuredCriteria{
			ScientificImpact: admission.Criterion{
				Score:       7,
				Rationale:   "TODO_scientific_impact_rationale",
				EvidenceRef: admission.ExtractsPath,
			},
			MathlibReadiness: admission.Criterion{
				Score:       7,
				Rationale:   "TODO_mathlib_readiness_rationale",
				EvidenceRef: admission.ExtractsPath,
			},
			PublicationFit: admission.Criterion{
				Score:       7,
				Rationale:   "TODO_publication_fit_rationale",
				EvidenceRef: admission.ExtractsPath,
			},
			ScoopSafety: admission.Criterion{
				Score:       8,
				Rationale:   "TODO_scoop_safety_rationale",
				EvidenceRef: admission.ExtractsPath,
				RiskLevel:   "low",
			},
		},
	}

	encoded, err := jsonv2.Marshal(problem, jsontext.WithIndent("  "))
	if err != nil {
		return nil, fmt.Errorf("marshal problem.draft.json: %w", err)
	}
	encoded = append(encoded, '\n')

	// Mandatory fail-closed closed-schema self-check via novelty.Decode.
	var decoded admission.Problem
	if err := novelty.Decode(encoded, &decoded); err != nil {
		return nil, fmt.Errorf("problem.draft.json self-check failed: %w", err)
	}
	return encoded, nil
}

// RenderDossierJSON marshals Dossier deterministically as indented JSON.
func RenderDossierJSON(dossier Dossier) ([]byte, error) {
	if dossier.Queries == nil {
		dossier.Queries = []string{}
	}
	if dossier.RegistriesQueried == nil {
		dossier.RegistriesQueried = []string{}
	}
	if dossier.RegistryErrors == nil {
		dossier.RegistryErrors = []RegistryError{}
	}
	if dossier.FetchErrors == nil {
		dossier.FetchErrors = []FetchError{}
	}
	if dossier.DNDHits == nil {
		dossier.DNDHits = []tracks.DNDMatch{}
	}
	if dossier.Candidates == nil {
		dossier.Candidates = []Candidate{}
	}
	if dossier.IngestedSources == nil {
		dossier.IngestedSources = []IngestedSource{}
	}
	for i := range dossier.IngestedSources {
		if dossier.IngestedSources[i].VerifiedPages == nil {
			dossier.IngestedSources[i].VerifiedPages = []int{}
		}
		if dossier.IngestedSources[i].KeyStatements == nil {
			dossier.IngestedSources[i].KeyStatements = []KeyStatement{}
		}
	}
	raw, err := jsonv2.Marshal(dossier, jsontext.WithIndent("  "))
	if err != nil {
		return nil, fmt.Errorf("marshal intake_dossier.json: %w", err)
	}
	return append(raw, '\n'), nil
}

// openAndVerifyRunRoot prepares --run-dir with strict symlink rejection,
// os.Root confinement, and immutability enforcement.
func openAndVerifyRunRoot(runDir string, writeStarter bool) (*os.Root, string, error) {
	abs, err := filepath.Abs(runDir)
	if err != nil || abs == "/" {
		return nil, "", inputErrorf("invalid --run-dir")
	}
	st, err := os.Lstat(abs)
	if err != nil {
		if !errors.Is(err, fs.ErrNotExist) {
			return nil, "", fmt.Errorf("stat --run-dir: %w", err)
		}
		// Safely create missing leaf directory only when parent exists without symlinks.
		parent := filepath.Dir(abs)
		pst, perr := os.Lstat(parent)
		if perr != nil || !pst.IsDir() || pst.Mode()&os.ModeSymlink != 0 {
			return nil, "", inputErrorf("--run-dir parent directory missing or unsafe")
		}
		realParent, rerr := filepath.EvalSymlinks(parent)
		if rerr != nil || realParent != parent {
			return nil, "", inputErrorf("--run-dir parent contains symlinks")
		}
		parentRoot, oerr := os.OpenRoot(parent)
		if oerr != nil {
			return nil, "", fmt.Errorf("open --run-dir parent: %w", oerr)
		}
		mkErr := parentRoot.Mkdir(filepath.Base(abs), 0700)
		parentRoot.Close()
		if mkErr != nil && !errors.Is(mkErr, fs.ErrExist) {
			return nil, "", fmt.Errorf("create --run-dir: %w", mkErr)
		}
		st, err = os.Lstat(abs)
		if err != nil {
			return nil, "", fmt.Errorf("stat created --run-dir: %w", err)
		}
	}
	if st.Mode()&os.ModeSymlink != 0 || !st.IsDir() {
		return nil, "", inputErrorf("--run-dir must be a real directory (not a symlink or file)")
	}
	real, err := filepath.EvalSymlinks(abs)
	if err != nil || real != abs {
		return nil, "", inputErrorf("--run-dir path contains symlinks")
	}
	root, err := os.OpenRoot(abs)
	if err != nil {
		return nil, "", fmt.Errorf("open run root: %w", err)
	}
	if err := checkRunDirImmutable(root, writeStarter); err != nil {
		root.Close()
		return nil, "", err
	}
	return root, abs, nil
}

func checkRunDirImmutable(root *os.Root, writeStarter bool) error {
	for _, stage := range postIntakeStages {
		_, err := root.Lstat(stage)
		if err == nil {
			return fmt.Errorf("%w: post-intake directory %s already exists", ErrImmutableRunDir, stage)
		}
		if !errors.Is(err, fs.ErrNotExist) {
			return inputErrorf("cannot inspect %s", stage)
		}
	}

	st, err := root.Lstat(intakeDirName)
	if err != nil {
		if errors.Is(err, fs.ErrNotExist) {
			return nil
		}
		return inputErrorf("cannot inspect %s", intakeDirName)
	}
	if st.Mode()&os.ModeSymlink != 0 || !st.IsDir() {
		return inputErrorf("%s must be a real directory (symlink rejected)", intakeDirName)
	}

	if _, err := root.Lstat(evidence.Path); !errors.Is(err, fs.ErrNotExist) {
		return ErrImmutableRunDir
	}
	if _, err := root.Lstat(problemStarterRel); err == nil {
		return fmt.Errorf("%w: %s already exists", ErrImmutableRunDir, problemStarterRel)
	} else if !errors.Is(err, fs.ErrNotExist) {
		return inputErrorf("cannot inspect %s", problemStarterRel)
	}

	if writeStarter {
		if _, err := root.Lstat(challengeStarterRel); err == nil {
			return fmt.Errorf("%w: %s already exists", ErrImmutableRunDir, challengeStarterRel)
		} else if !errors.Is(err, fs.ErrNotExist) {
			return inputErrorf("cannot inspect %s", challengeStarterRel)
		}
	}

	// Ensure no existing Stage 0 output file is a symlink or hard-linked file.
	for _, rel := range []string{extractsRelPath, dossierRelPath, problemDraftRel, challengeDraftRel} {
		fst, ferr := root.Lstat(rel)
		if errors.Is(ferr, fs.ErrNotExist) {
			continue
		}
		if ferr != nil {
			return inputErrorf("cannot inspect %s", rel)
		}
		if fst.Mode()&os.ModeSymlink != 0 || !fst.Mode().IsRegular() {
			return inputErrorf("%s is a symlink or non-regular file", rel)
		}
		if sysStat, ok := fst.Sys().(*syscall.Stat_t); !ok || sysStat.Nlink != 1 {
			return inputErrorf("%s has Nlink != 1", rel)
		}
	}
	return nil
}

func ensureIntakeDir(root *os.Root) error {
	if err := root.Mkdir(intakeDirName, 0700); err != nil && !errors.Is(err, fs.ErrExist) {
		return fmt.Errorf("create %s: %w", intakeDirName, err)
	}
	st, err := root.Lstat(intakeDirName)
	if err != nil || st.Mode()&os.ModeSymlink != 0 || !st.IsDir() {
		return inputErrorf("%s is not a real directory", intakeDirName)
	}
	return nil
}

func randomHex16() string {
	var buf [16]byte
	_, _ = rand.Read(buf[:])
	return hex.EncodeToString(buf[:])
}

func atomicWriteInRoot(root *os.Root, rel string, data []byte) error {
	if st, err := root.Lstat(rel); err == nil {
		if st.Mode()&os.ModeSymlink != 0 || !st.Mode().IsRegular() {
			return inputErrorf("%s is a symlink or non-regular file", rel)
		}
		if sysStat, ok := st.Sys().(*syscall.Stat_t); !ok || sysStat.Nlink != 1 {
			return inputErrorf("%s has Nlink != 1", rel)
		}
	} else if !errors.Is(err, fs.ErrNotExist) {
		return fmt.Errorf("stat %s: %w", rel, err)
	}

	tmp := rel + "." + randomHex16() + ".tmp"
	f, err := root.OpenFile(tmp, os.O_WRONLY|os.O_CREATE|os.O_EXCL|syscall.O_NOFOLLOW, 0600)
	if err != nil {
		return fmt.Errorf("create temp file for %s: %w", rel, err)
	}
	if _, err := f.Write(data); err != nil {
		f.Close()
		_ = root.Remove(tmp)
		return fmt.Errorf("write temp file for %s: %w", rel, err)
	}
	if err := f.Sync(); err != nil {
		f.Close()
		_ = root.Remove(tmp)
		return fmt.Errorf("sync temp file for %s: %w", rel, err)
	}
	if err := f.Close(); err != nil {
		_ = root.Remove(tmp)
		return fmt.Errorf("close temp file for %s: %w", rel, err)
	}
	if err := root.Rename(tmp, rel); err != nil {
		_ = root.Remove(tmp)
		return fmt.Errorf("rename temp file to %s: %w", rel, err)
	}
	return nil
}

func writeExclusiveInRoot(root *os.Root, rel string, data []byte) error {
	f, err := root.OpenFile(rel, os.O_WRONLY|os.O_CREATE|os.O_EXCL|syscall.O_NOFOLLOW, 0600)
	if err != nil {
		if errors.Is(err, fs.ErrExist) {
			return fmt.Errorf("%w: %s already exists", ErrImmutableRunDir, rel)
		}
		return fmt.Errorf("create %s: %w", rel, err)
	}
	if _, err := f.Write(data); err != nil {
		f.Close()
		_ = root.Remove(rel)
		return fmt.Errorf("write %s: %w", rel, err)
	}
	if err := f.Sync(); err != nil {
		f.Close()
		_ = root.Remove(rel)
		return fmt.Errorf("sync %s: %w", rel, err)
	}
	if err := f.Close(); err != nil {
		_ = root.Remove(rel)
		return fmt.Errorf("close %s: %w", rel, err)
	}
	return nil
}

func lockRunDir(root *os.Root) (func(), error) {
	dir, err := root.OpenFile(".", os.O_RDONLY|syscall.O_DIRECTORY|syscall.O_NOFOLLOW, 0)
	if err != nil {
		return nil, fmt.Errorf("open run-dir for lock: %w", err)
	}
	for {
		err = syscall.Flock(int(dir.Fd()), syscall.LOCK_EX)
		if !errors.Is(err, syscall.EINTR) {
			break
		}
	}
	if err != nil {
		dir.Close()
		return nil, fmt.Errorf("lock run-dir: %w", err)
	}
	return func() {
		_ = syscall.Flock(int(dir.Fd()), syscall.LOCK_UN)
		_ = dir.Close()
	}, nil
}

func removeRegularInRoot(root *os.Root, rel string) error {
	st, err := root.Lstat(rel)
	if errors.Is(err, fs.ErrNotExist) {
		return nil
	}
	if err != nil {
		return fmt.Errorf("stat %s: %w", rel, err)
	}
	if st.Mode()&os.ModeSymlink != 0 || !st.Mode().IsRegular() {
		return inputErrorf("%s is a symlink or non-regular file", rel)
	}
	if sysStat, ok := st.Sys().(*syscall.Stat_t); !ok || sysStat.Nlink != 1 {
		return inputErrorf("%s has Nlink != 1", rel)
	}
	if err := root.Remove(rel); err != nil && !errors.Is(err, fs.ErrNotExist) {
		return fmt.Errorf("remove stale %s: %w", rel, err)
	}
	return nil
}

func publishFailureDossier(root *os.Root, writeStarter bool, creds novelty.RegistryCredentials, dossier Dossier) error {
	dossierBytes, err := RenderDossierJSON(dossier)
	if err != nil {
		return err
	}
	if creds.ContainsSecret(string(dossierBytes)) {
		return fmt.Errorf("refusing to write %s: credential material detected", dossierRelPath)
	}

	unlock, err := lockRunDir(root)
	if err != nil {
		return err
	}
	defer unlock()

	if err := checkRunDirImmutable(root, writeStarter); err != nil {
		return err
	}
	if err := ensureIntakeDir(root); err != nil {
		return err
	}
	for _, stale := range []string{extractsRelPath, problemDraftRel, challengeDraftRel} {
		if err := removeRegularInRoot(root, stale); err != nil {
			return err
		}
	}
	return atomicWriteInRoot(root, dossierRelPath, dossierBytes)
}

func publishSuccessArtifacts(root *os.Root, writeStarter bool, extractsBytes, dossierBytes, problemDraftBytes, challengeDraftBytes []byte) (bool, error) {
	unlock, err := lockRunDir(root)
	if err != nil {
		return false, err
	}
	defer unlock()

	// Recheck immutability under the run-dir lock before committing any artifacts.
	if err := checkRunDirImmutable(root, writeStarter); err != nil {
		return false, err
	}
	if err := ensureIntakeDir(root); err != nil {
		return false, err
	}
	if err := atomicWriteInRoot(root, extractsRelPath, extractsBytes); err != nil {
		return false, err
	}
	if err := atomicWriteInRoot(root, dossierRelPath, dossierBytes); err != nil {
		return false, err
	}
	if err := atomicWriteInRoot(root, problemDraftRel, problemDraftBytes); err != nil {
		return false, err
	}
	if err := atomicWriteInRoot(root, challengeDraftRel, challengeDraftBytes); err != nil {
		return false, err
	}
	if writeStarter {
		if err := writeExclusiveInRoot(root, problemStarterRel, problemDraftBytes); err != nil {
			return false, err
		}
		if err := writeExclusiveInRoot(root, challengeStarterRel, challengeDraftBytes); err != nil {
			_ = root.Remove(problemStarterRel)
			return false, err
		}
		return true, nil
	}
	return false, nil
}

func ingestLocalPDFs(
	ctx context.Context,
	opts Options,
	extractor PDFExtractor,
	scrubber *localPathScrubber,
	rankTokens []string,
) (sources []IngestedSource, fetchErrs []FetchError, localCanonSet, localSHASet, ingestedCanons map[string]bool, err error) {
	sources = make([]IngestedSource, 0, len(opts.LocalPDFs))
	fetchErrs = []FetchError{}
	localCanonSet = make(map[string]bool, len(opts.LocalPDFs))
	localSHASet = make(map[string]bool, len(opts.LocalPDFs))
	ingestedCanons = make(map[string]bool, opts.MaxPDFs)

	// Process local PDFs sequentially so raw PDF byte slices (up to 64 MiB each)
	// are extracted and released one file at a time rather than retained together.
	for i, path := range opts.LocalPDFs {
		raw, shaHex, rerr := ReadLocalPDF(path, i+1)
		if rerr != nil {
			return nil, nil, nil, nil, nil, rerr
		}
		if localSHASet[shaHex] {
			return nil, nil, nil, nil, nil, inputErrorf("duplicate local PDF content (matching SHA-256) at --local-pdf #%d", i+1)
		}
		localSHASet[shaHex] = true

		var canonicalID string
		var hasPublicCanonicalID bool
		if len(opts.LocalIDs) > 0 {
			canon, verr := ValidateLocalID(opts.LocalIDs[i])
			if verr != nil {
				return nil, nil, nil, nil, nil, verr
			}
			canonicalID = canon
			hasPublicCanonicalID = true
			localCanonSet[canon] = true
		} else {
			canonicalID = "local:" + shaHex[:12]
		}

		totalPages, pages, eerr := extractor.ExtractPages(ctx, raw, MaxScanPages)
		raw = nil // Release raw PDF bytes immediately after extraction.
		if eerr != nil {
			return nil, nil, nil, nil, nil, fmt.Errorf("extract local PDF (%s): %w", canonicalID, eerr)
		}
		pages = scrubPagesLocalPaths(pages, scrubber)
		verifiedPages, excerpts, statements, charCount := SelectAndExtractPages(pages, rankTokens, opts.MaxPagesPerPDF)
		if len(verifiedPages) == 0 {
			fetchErrs = append(fetchErrs, FetchError{
				SourceID: canonicalID,
				Error:    "no extractable text layer",
			})
			continue
		}

		sources = append(sources, IngestedSource{
			SourceID:             canonicalID,
			HasPublicCanonicalID: hasPublicCanonicalID,
			Title:                fmt.Sprintf("Local PDF Source (%s)", canonicalID),
			SourceKind:           SourceKindLocalPDF,
			SourcePDFSHA256:      shaHex,
			TotalPhysicalPages:   totalPages,
			ScanTruncated:        totalPages > MaxScanPages,
			VerifiedPages:        verifiedPages,
			KeyStatements:        statements,
			ExcerptCharCount:     charCount,
			excerpts:             excerpts,
		})
		if hasPublicCanonicalID {
			ingestedCanons[canonicalID] = true
		}
	}
	return sources, fetchErrs, localCanonSet, localSHASet, ingestedCanons, nil
}

func ingestRemoteCandidates(
	ctx context.Context,
	opts Options,
	creds novelty.RegistryCredentials,
	extractor PDFExtractor,
	scrubber *localPathScrubber,
	rankTokens []string,
	localCanonSet, ingestedSHAs, ingestedCanons map[string]bool,
	dossier *Dossier,
) {
	for _, cand := range dossier.Candidates {
		if len(dossier.IngestedSources) >= opts.MaxPDFs {
			break
		}
		if cand.HasPublicCanonicalID && (localCanonSet[cand.SourceID] || ingestedCanons[cand.SourceID]) {
			continue
		}
		if cand.PDFURL == "" {
			continue
		}
		pdfBytes, shaHex, err := DownloadRemotePDF(ctx, opts.Transport, cand.PDFURL, creds)
		if err != nil {
			dossier.FetchErrors = append(dossier.FetchErrors, FetchError{
				SourceID: scrubSecret(creds, cand.SourceID),
				URL:      scrubSecret(creds, cand.PDFURL),
				Error:    scrubSecret(creds, err.Error()),
			})
			continue
		}
		if ingestedSHAs[shaHex] {
			continue
		}
		totalPages, pages, err := extractor.ExtractPages(ctx, pdfBytes, MaxScanPages)
		pdfBytes = nil
		if err != nil {
			dossier.FetchErrors = append(dossier.FetchErrors, FetchError{
				SourceID: scrubSecret(creds, cand.SourceID),
				URL:      scrubSecret(creds, cand.PDFURL),
				Error:    scrubSecret(creds, fmt.Sprintf("pdf extraction failed: %v", err)),
			})
			continue
		}
		pages = scrubPagesLocalPaths(pages, scrubber)
		verifiedPages, excerpts, statements, charCount := SelectAndExtractPages(pages, rankTokens, opts.MaxPagesPerPDF)
		if len(verifiedPages) == 0 {
			dossier.FetchErrors = append(dossier.FetchErrors, FetchError{
				SourceID: scrubSecret(creds, cand.SourceID),
				URL:      scrubSecret(creds, cand.PDFURL),
				Error:    "no extractable text layer",
			})
			continue
		}

		sourceID := cand.SourceID
		hasPub := cand.HasPublicCanonicalID
		if !hasPub {
			lowerID := strings.ToLower(sourceID)
			if sourceID == "" || strings.Contains(lowerID, "doi") || strings.Contains(lowerID, "arxiv") || strings.Contains(lowerID, "mathnet") || strings.Contains(lowerID, "math-net") || strings.Contains(lowerID, "canonical_id") {
				sourceID = "ref:" + shaHex[:12]
			}
		}
		title := cand.Title
		if title == "" {
			title = fmt.Sprintf("Remote PDF Source (%s)", sourceID)
		}

		dossier.IngestedSources = append(dossier.IngestedSources, IngestedSource{
			SourceID:             sourceID,
			HasPublicCanonicalID: hasPub,
			Title:                title,
			Year:                 cand.Year,
			SourceKind:           SourceKindRemoteOA,
			SourcePDFSHA256:      shaHex,
			TotalPhysicalPages:   totalPages,
			ScanTruncated:        totalPages > MaxScanPages,
			VerifiedPages:        verifiedPages,
			KeyStatements:        statements,
			ExcerptCharCount:     charCount,
			excerpts:             excerpts,
		})
		ingestedSHAs[shaHex] = true
		if hasPub {
			ingestedCanons[sourceID] = true
		}
	}
}

// Run executes the complete Stage 0 research intake pipeline.
func Run(ctx context.Context, opts Options) (Result, error) {
	if err := opts.Validate(); err != nil {
		return Result{}, err
	}

	var creds novelty.RegistryCredentials
	if opts.CredentialsEnv != "" {
		loaded, err := novelty.LoadRegistryCredentials(opts.CredentialsEnv)
		if err != nil {
			return Result{}, inputErrorf("invalid --credentials-env: %v", err)
		}
		creds = loaded
	}
	if creds.ContainsSecret(opts.Topic) {
		return Result{}, inputErrorf("--topic contains credential material")
	}
	for i, q := range opts.Queries {
		if creds.ContainsSecret(q) {
			return Result{}, inputErrorf("--query #%d contains credential material", i+1)
		}
	}
	for i, id := range opts.LocalIDs {
		if creds.ContainsSecret(id) {
			return Result{}, inputErrorf("--local-id #%d contains credential material", i+1)
		}
	}

	root, absRunDir, err := openAndVerifyRunRoot(opts.RunDir, opts.WriteStarter)
	if err != nil {
		return Result{}, err
	}
	defer root.Close()

	nowFn := opts.Now
	if nowFn == nil {
		nowFn = time.Now
	}
	generatedUTC := nowFn().UTC().Format(time.RFC3339)

	trimmedQueries := make([]string, 0, len(opts.Queries))
	for _, q := range opts.Queries {
		trimmedQueries = append(trimmedQueries, strings.TrimSpace(q))
	}

	dossier := Dossier{
		SchemaVersion:      DossierSchemaVersion,
		GeneratedUTC:       generatedUTC,
		Topic:              strings.TrimSpace(opts.Topic),
		Queries:            trimmedQueries,
		RegistriesQueried:  []string{},
		RegistryErrors:     []RegistryError{},
		FetchErrors:        []FetchError{},
		DNDHits:            []tracks.DNDMatch{},
		Candidates:         []Candidate{},
		IngestedSources:    []IngestedSource{},
		PrivateSourcesUsed: opts.Private,
	}

	// Step 1: DND pre-screen BEFORE any remote calls or extracts/draft writes.
	dndHits, err := CheckDND(opts.RepoRoot, dossier.Topic, dossier.Queries)
	if err != nil {
		return Result{}, err
	}
	if len(dndHits) > 0 {
		dossier.DNDHits = dndHits
		if err := publishFailureDossier(root, opts.WriteStarter, creds, dossier); err != nil {
			return Result{}, err
		}
		return Result{
			Dossier:     dossier,
			RunDir:      absRunDir,
			DossierPath: filepath.Join(absRunDir, dossierRelPath),
		}, fmt.Errorf("%w (%d match(es))", ErrDNDBlocked, len(dndHits))
	}

	extractor := opts.Extractor
	if extractor == nil {
		extractor = &PopplerExtractor{}
	}
	scrubber := newLocalPathScrubber(opts.LocalPDFs)

	// Local page ranking uses --query tokens; when absent (e.g. offline local-only
	// without --query), falls back to local --topic tokens strictly on-host.
	rankTokens := QueryTokens(trimmedQueries)
	if len(rankTokens) == 0 {
		rankTokens = QueryTokens([]string{dossier.Topic})
	}

	// Step 2: Validate and extract --local-pdf inputs sequentially (exit 2 on any
	// local file violation before any remote calls; raw bytes released per PDF).
	localSources, localFetchErrs, localCanonSet, ingestedSHAs, ingestedCanons, err := ingestLocalPDFs(
		ctx, opts, extractor, scrubber, rankTokens,
	)
	if err != nil {
		return Result{}, err
	}
	dossier.IngestedSources = append(dossier.IngestedSources, localSources...)
	dossier.FetchErrors = append(dossier.FetchErrors, localFetchErrs...)

	// Step 3: Bounded 1-page public registry discovery (ONLY explicit --query strings!).
	if !opts.OfflineLocalOnly && len(trimmedQueries) > 0 {
		queried, candidates, regErrors := DiscoverCandidates(ctx, trimmedQueries, opts.Transport, creds)
		dossier.RegistriesQueried = queried
		dossier.Candidates = candidates
		dossier.RegistryErrors = regErrors
	}

	// Enrich local PDFs overriding remote candidates with safe public titles/years
	// without ever exposing host paths.
	if len(dossier.Candidates) > 0 && len(dossier.IngestedSources) > 0 {
		candByCanon := make(map[string]Candidate, len(dossier.Candidates))
		for _, c := range dossier.Candidates {
			if c.HasPublicCanonicalID && c.SourceID != "" {
				if _, ok := candByCanon[c.SourceID]; !ok {
					candByCanon[c.SourceID] = c
				}
			}
		}
		for i := range dossier.IngestedSources {
			src := &dossier.IngestedSources[i]
			if src.SourceKind == SourceKindLocalPDF && src.HasPublicCanonicalID {
				if cand, ok := candByCanon[src.SourceID]; ok {
					if cand.Title != "" {
						src.Title = cand.Title
					}
					src.Year = cand.Year
				}
			}
		}
	}

	// Step 4: Fetch and extract remote OA PDFs up to --max-pdfs (per-PDF failures non-fatal).
	if !opts.OfflineLocalOnly {
		ingestRemoteCandidates(
			ctx, opts, creds, extractor, scrubber, rankTokens,
			localCanonSet, ingestedSHAs, ingestedCanons, &dossier,
		)
	}

	// Step 5: Zero-source failure policy (write dossier with errors, remove stale
	// extracts/drafts under run lock, NO empty source_extracts.md, exit 1).
	if len(dossier.IngestedSources) == 0 {
		if err := publishFailureDossier(root, opts.WriteStarter, creds, dossier); err != nil {
			return Result{}, err
		}
		return Result{
			Dossier:     dossier,
			RunDir:      absRunDir,
			DossierPath: filepath.Join(absRunDir, dossierRelPath),
		}, ErrNoSources
	}

	// Step 6: Render & self-check all 01_intake/ artifacts BEFORE writing any file.
	extractsBytes, err := RenderSourceExtracts(dossier)
	if err != nil {
		return Result{}, err
	}
	dossier.SourceExtractsSHA256 = sha256Hex(extractsBytes)

	challengeDraftBytes, err := RenderChallengeDraft(dossier)
	if err != nil {
		return Result{}, err
	}
	problemDraftBytes, err := RenderProblemDraft(dossier, challengeDraftBytes)
	if err != nil {
		return Result{}, err
	}
	dossierBytes, err := RenderDossierJSON(dossier)
	if err != nil {
		return Result{}, err
	}

	// Final secret-leak assertion across all serialized artifacts before disk write.
	for name, payload := range map[string][]byte{
		extractsRelPath:   extractsBytes,
		dossierRelPath:    dossierBytes,
		problemDraftRel:   problemDraftBytes,
		challengeDraftRel: challengeDraftBytes,
	} {
		if creds.ContainsSecret(string(payload)) {
			return Result{}, fmt.Errorf("refusing to write %s: credential material detected", name)
		}
	}

	// Step 7: Serialized atomic publication inside os.Root with rechecked immutability.
	starterWritten, err := publishSuccessArtifacts(
		root, opts.WriteStarter,
		extractsBytes, dossierBytes, problemDraftBytes, challengeDraftBytes,
	)
	if err != nil {
		return Result{}, err
	}

	return Result{
		Dossier:            dossier,
		RunDir:             absRunDir,
		ExtractsPath:       filepath.Join(absRunDir, extractsRelPath),
		DossierPath:        filepath.Join(absRunDir, dossierRelPath),
		ProblemDraftPath:   filepath.Join(absRunDir, problemDraftRel),
		ChallengeDraftPath: filepath.Join(absRunDir, challengeDraftRel),
		StarterWritten:     starterWritten,
	}, nil
}
