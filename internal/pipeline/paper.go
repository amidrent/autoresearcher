package pipeline

import (
	"bytes"
	"crypto/ed25519"
	"encoding/base64"
	"encoding/json/jsontext"
	json "encoding/json/v2"
	"errors"
	"fmt"
	"io/fs"
	"net/url"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"slices"
	"strings"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/tablecheck"
)

const (
	texPath    = "06_paper/paper.tex"
	pdfPath    = "06_paper/paper.pdf"
	htmlPath   = "06_paper/explorer/index.html"
	claimsPath = "06_paper/claim_map.json"
	buildPath  = "06_paper/build_meta.json"
)

type ClaimMap struct {
	SchemaVersion string  `json:"schema_version"`
	Claims        []Claim `json:"claims"`
}

type Claim struct {
	PaperClaimID       string `json:"paper_claim_id"`
	TeXLabel           string `json:"tex_label"`
	LeanDecl           string `json:"lean_decl"`
	AuditReceiptSHA256 string `json:"audit_receipt_sha256"`
}

type BuildMeta struct {
	SchemaVersion      string       `json:"schema_version"`
	PaperTeXSHA256     string       `json:"paper_tex_sha256"`
	PaperPDFSHA256     string       `json:"paper_pdf_sha256"`
	ExplorerHTMLSHA256 string       `json:"explorer_html_sha256"`
	TableChecks        []TableCheck `json:"table_checks"`
}

type TableCheck struct {
	Producer    string `json:"producer"`
	MetricsPath string `json:"metrics_path"`
	Label       string `json:"label"`
}

func (r *run) paper() error {
	r.sealed = nil
	raw, err := document(r.root, buildPath, maxDocument)
	if err != nil {
		return err
	}
	var legacy BuildMeta
	if novelty.Decode(raw, &legacy) == nil && legacy.SchemaVersion == "ar.paper_build.v1" {
		if !r.archival {
			return errors.New("live paper requires ar.paper_build.v2; v1 is archival only")
		}
		if r.bindingsV2.CitationsTraceSHA256 != "" {
			return errors.New("legacy paper cannot authenticate a winning citation trace")
		}
		return r.archivedPaper(legacy)
	}
	if err := r.inventoryProof(); err != nil {
		return err
	}
	build, err := r.loadSealed("06_paper/", raw)
	if err != nil {
		return err
	}
	if build.receipt.C0Status == "WAIVABLE_FATAL" {
		// No PC decision (not even a signed one) is authority at Stage 6.
		// Reconstruct the only legal C0 pause from the sealed attempt.
		if err := build.snapshotInventory(r.root); err != nil {
			return err
		}
		d := paper.PCDecision{SchemaVersion: paper.PCDecisionSchema, RunID: r.problem.RunID,
			Round: build.receipt.Round, Outcome: "FATAL_REJECT", RejectedAtContour: 0, Waivable: true,
			ExecutedContours: []int{0}, UnexecutedContours: []int{1, 2, 3}, BuildMetaSHA256: build.receipt.BuildMetaSHA256}
		if _, err := r.checkWaiver(build, d, paper.OverrideEvidence{}, build.receipt.C0AttemptSHA256, paper.AdvanceToPC); err != nil {
			return err
		}
	}
	r.sealed, r.bindingsV2 = build, build.bindings
	return nil
}

func (r *run) archivedPaper(build BuildMeta) error {
	tex, err := document(r.root, texPath, maxSource)
	if err != nil {
		return err
	}
	index, err := indexTeX(string(tex))
	if err != nil {
		return err
	}
	if err := r.claims(index.labels); err != nil {
		return err
	}
	if err := r.publication(build, tex); err != nil {
		return err
	}
	return r.tables(build.TableChecks, index.tables, tex)
}

func (r *run) publication(b BuildMeta, tex []byte) error {
	pdf, err := document(r.root, pdfPath, 128<<20)
	if err != nil || len(pdf) <= 1024 || !bytes.HasPrefix(pdf, []byte("%PDF-")) || !bytes.HasSuffix(bytes.TrimSpace(pdf), []byte("%%EOF")) {
		return errors.New("invalid paper PDF")
	}
	html, err := document(r.root, htmlPath, 128<<20)
	if err != nil || !bytes.Contains(html, []byte(r.problem.ChallengeSHA256)) {
		return errors.New("missing challenge in explorer")
	}
	if digest(tex) != b.PaperTeXSHA256 || digest(pdf) != b.PaperPDFSHA256 || digest(html) != b.ExplorerHTMLSHA256 {
		return errors.New("paper build hash mismatch")
	}
	r.bindings.PaperTeXSHA256, r.bindings.PaperPDFSHA256 = b.PaperTeXSHA256, b.PaperPDFSHA256
	return nil
}

func (r *run) claims(labels map[string]bool) error {
	data, err := document(r.root, claimsPath, maxDocument)
	var m ClaimMap
	if err != nil || novelty.Decode(data, &m) != nil || m.SchemaVersion != "ar.claim_map.v1" {
		return errors.New("invalid paper claim map")
	}
	if err := r.checkClaims(m.Claims, labels); err != nil {
		return err
	}
	r.bindings.ClaimMapSHA256 = digest(data)
	return nil
}

func (r *run) checkClaims(claims []Claim, labels map[string]bool) error {
	seen, target := map[string]bool{}, false
	for _, c := range claims {
		id := strings.TrimSpace(c.PaperClaimID)
		if id == "" || seen[id] || strings.HasPrefix(c.TeXLabel, "tab:") || !labels[c.TeXLabel] || !r.decls[c.LeanDecl] || c.AuditReceiptSHA256 != r.bindings.AuditReceiptSHA256 {
			return errors.New("unbound or duplicate paper claim")
		}
		seen[id] = true
		target = target || c.LeanDecl == r.problem.TargetDecl
	}
	if !target {
		return errors.New("claim map does not cover target")
	}
	return nil
}

// Match the bounded table-check grammar. Escaped backslashes are consumed in
// pairs, so neither \\label nor text after an unescaped percent creates a label.
var (
	texCommand = regexp.MustCompile(`\\(?:\\|(?:begin|end)\s*\{\s*(?:table|tabular[xy]?|longtable|sidewaystable|wraptable|supertabular|tblr|threeparttable)\*?\s*\}|label\b(?:\{([^{}]*)\})?)`)
	tableLabel = regexp.MustCompile(`^tab:[A-Za-z0-9][A-Za-z0-9_:.-]*$`)
)

// TeX ends a comment at CR, LF or CRLF. Normalize the replay copy only:
// tablecheck needs intact metric comments and signatures bind the raw source.
func texLines(tex string) string {
	return strings.ReplaceAll(strings.ReplaceAll(tex, "\r\n", "\n"), "\r", "\n")
}

func uncomment(tex string) string {
	lines := strings.Split(texLines(tex), "\n")
	for i, line := range lines {
		escaped := false
		for j, c := range line {
			if c == '%' && !escaped {
				lines[i] = line[:j]
				break
			}
			escaped = c == '\\' && !escaped
		}
	}
	return strings.Join(lines, "\n")
}

type texIndex struct {
	labels, tables map[string]bool
}

type census struct {
	texIndex
	inside bool
	label  string
}

func (idx *census) addLabel(name string) error {
	if strings.TrimSpace(name) == "" || idx.labels[name] || idx.inside && idx.label != "" {
		return errors.New("invalid or ambiguous paper label or table")
	}
	idx.labels[name], idx.label = true, name
	return nil
}

// Only the exact environments understood by tablecheck.Run can be checked.
// The shared screen has already excluded bare commands and external inputs.
func (idx *census) consume(cmd, label string) error {
	switch cmd {
	case `\\`:
		return nil
	case `\begin{table}`:
		if idx.inside {
			return errors.New("nested paper table")
		}
		idx.inside, idx.label = true, ""
	case `\end{table}`:
		if !idx.inside || !tableLabel.MatchString(idx.label) {
			return errors.New("each table requires one tab: label")
		}
		idx.inside, idx.tables[idx.label] = false, true
	case `\begin{tabular}`, `\end{tabular}`:
		if !idx.inside {
			return errors.New("tabular outside a checked table")
		}
	default:
		if !strings.HasPrefix(cmd, `\label{`) {
			return errors.New("unsupported paper table or external inclusion")
		}
		return idx.addLabel(label)
	}
	return nil
}

func indexTeX(tex string) (texIndex, error) {
	tex = uncomment(tex)
	if _, err := screenTeX(tex); err != nil {
		return texIndex{}, err
	}
	idx := census{texIndex: texIndex{map[string]bool{}, map[string]bool{}}}
	for _, token := range texCommand.FindAllStringSubmatch(tex, -1) {
		if err := idx.consume(token[0], token[1]); err != nil {
			return texIndex{}, err
		}
	}
	if idx.inside {
		return texIndex{}, errors.New("unterminated paper table")
	}
	return idx.texIndex, nil
}

func (r *run) tables(checks []TableCheck, tables map[string]bool, tex []byte) error {
	if len(checks) != len(tables) {
		return errors.New("incomplete table checks")
	}
	return scratch(func(dir string) error {
		path := filepath.Join(dir, "paper.tex")
		if err := os.WriteFile(path, []byte(texLines(string(tex))), 0600); err != nil {
			return err
		}
		for _, c := range checks {
			if !tables[c.Label] || strings.TrimSpace(c.Producer) == "" {
				return errors.New("unknown or duplicate table check")
			}
			delete(tables, c.Label)
			metrics, err := r.copyMetrics(c.MetricsPath, dir)
			if err != nil {
				return err
			}
			if err := tablecheck.Run(path, c.Producer, metrics, c.Label); err != nil {
				return fmt.Errorf("table check failed for %s", c.Label)
			}
		}
		return nil
	})
}

func (r *run) copyMetrics(name, dir string) (string, error) {
	if name == "" { // Registered producers can recompute without a metrics file.
		return "", nil
	}
	stage, _, _ := strings.Cut(name, "/")
	switch stage {
	case "01_intake", "02_novelty", "03_falsify", proofDir, verifyDir, "06_paper":
	default:
		return "", errors.New("metrics must come from stages 1..6")
	}
	b, err := document(r.root, name, maxDocument)
	if err != nil {
		return "", err
	}
	path := filepath.Join(dir, "metrics.json")
	return path, os.WriteFile(path, b, 0600)
}

// A sealedPaper is an immutable view of one round. Historical snapshots use
// the same mechanical checks as the current build; no fallbacks to live files.
type sealedPaper struct {
	meta          paper.BuildMetaV2
	receipt       paper.Contour0Receipt
	attempt       paper.Contour0AttemptReceipt
	bindings      paper.ReviewBindingsV2
	mode          paper.ModeDecision
	lint          paper.PDFVisualLint
	bib           paper.BibVerification
	tex, extracts []byte
	refs, trace   []byte
	files         map[string]string // snapshot-relative paths, exact content digests
	claimDecls    map[string]string // TeX label -> resolved declaration
}

func roundDir(n int) string { return fmt.Sprintf("07_referee/rounds/r%d/", n) }

func (s *sealedPaper) reviewBindings(audit, challenge, receiptHash string) paper.ReviewBindingsV2 {
	m, c := s.meta, s.receipt
	return paper.ReviewBindingsV2{
		RunID: c.RunID, Round: c.Round, VenueProfile: m.VenueProfile, AuditReceiptSHA256: audit, ChallengeSHA256: challenge,
		PaperTeXSHA256: m.PaperTeXSHA256, ReferencesBibSHA256: m.ReferencesBibSHA256, PaperPDFSHA256: m.PaperPDFSHA256,
		ClaimMapSHA256: m.ClaimMapSHA256, TableMetricsSHA256: m.TableMetricsSHA256, DefenseRUSHA256: m.DefenseRUSHA256,
		SourceExtractsSHA256: m.SourceExtractsSHA256, ProofProfileSHA256: m.ProofProfileSHA256, ModeDecisionSHA256: m.ModeDecisionSHA256,
		BibVerificationSHA256: m.BibVerificationSHA256, PDFVisualLintSHA256: m.PDFVisualLintSHA256, ExplorerDraftSHA256: m.ExplorerDraftSHA256,
		BuildMetaSHA256: c.BuildMetaSHA256, Contour0ReceiptSHA256: receiptHash,
	}
}

func (r *run) loadSealed(prefix string, meta []byte) (*sealedPaper, error) {
	s := &sealedPaper{files: map[string]string{}}
	if novelty.Decode(meta, &s.meta) != nil || s.meta.SchemaVersion != paper.BuildMetaV2Schema {
		return nil, errors.New("invalid ar.paper_build.v2")
	}
	env, hash, err := readJSON[paper.Contour0Envelope](r.root, prefix+"contour0_receipt.json")
	if err != nil {
		return nil, err
	}
	c := env.Receipt
	if c.SchemaVersion != paper.Contour0ReceiptSchema || !novelty.VerifyV3(r.evidencePolicy(), novelty.V3Contour0Receipt, c, env.Signature) {
		return nil, errors.New("invalid contour0_receipt Ed25519 signature")
	}
	if c.RunID != r.problem.RunID || c.Round < 1 || c.Round > 3 || c.BuildMetaSHA256 != digest(meta) ||
		(c.C0Status != "PASS" && c.C0Status != "WAIVABLE_FATAL") {
		return nil, errors.New("invalid contour0_receipt build, round or status")
	}
	if !c.SecretRedactionChecked {
		return nil, errors.New("C0_SECRET_LEAK: missing secret_redaction_checked")
	}
	s.receipt = c
	s.bindings = s.reviewBindings(r.bindings.AuditReceiptSHA256, r.problem.ChallengeSHA256, hash)
	s.bindings.CitationsTraceSHA256 = r.bindingsV2.CitationsTraceSHA256
	if pin := s.bindings.CitationsTraceSHA256; pin != "" {
		s.trace, err = document(r.root, tracePath, maxDocument)
		if err != nil || digest(s.trace) != pin {
			return nil, errors.New("stale citations_trace_sha256 binding")
		}
	}
	s.files["build_meta.json"], s.files["contour0_receipt.json"] = c.BuildMetaSHA256, hash
	if err := r.checkBuildFiles(s, prefix); err != nil {
		return nil, err
	}
	if err := r.checkAttempts(s); err != nil {
		return nil, err
	}
	if prefix != "06_paper/" {
		if prefix != roundDir(c.Round)+"snapshot/" {
			return nil, errors.New("cross-round snapshot")
		}
		if err := s.snapshotInventory(r.root); err != nil {
			return nil, err
		}
	}
	return s, nil
}

func (s *sealedPaper) snapshotInventory(root *os.Root) error {
	prefix := roundDir(s.receipt.Round) + "snapshot/"
	// Permit only the sealed, complete inventory. Even an unreferenced alias
	// or extra reviewed source would make reconstruction ambiguous.
	if err := checkDir(root, strings.TrimSuffix(prefix, "/")); err != nil {
		return err
	}
	count := 0
	err := fs.WalkDir(root.FS(), strings.TrimSuffix(prefix, "/"), func(name string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			return nil
		}
		want, ok := s.files[strings.TrimPrefix(name, prefix)]
		if !ok || !d.Type().IsRegular() {
			return fmt.Errorf("unexpected snapshot artifact %s", name)
		}
		b, err := document(root, name, 128<<20)
		if err != nil || digest(b) != want {
			return fmt.Errorf("snapshot digest mismatch: %s", name)
		}
		count++
		return nil
	})
	if err != nil {
		return err
	}
	if count != len(s.files) {
		return errors.New("incomplete historical snapshot")
	}
	return nil
}

func (s *sealedPaper) pinned(root *os.Root, prefix, name, hash string, limit int64) ([]byte, error) {
	if _, exists := s.files[name]; exists {
		return nil, fmt.Errorf("duplicate build artifact: %s", name)
	}
	path := prefix + name
	if prefix == "06_paper/" {
		switch name {
		case "DEFENSE_RU.md":
			path = defensePath
		case "source_extracts.md":
			path = admission.ExtractsPath
		}
	}
	raw, err := document(root, path, limit)
	if err != nil {
		return nil, err
	}
	if digest(raw) != hash {
		return nil, fmt.Errorf("frozen digest mismatch: %s", path)
	}
	s.files[name] = hash
	return raw, nil
}

func (r *run) checkBuildFiles(s *sealedPaper, prefix string) error {
	m := s.meta
	var err error
	if s.tex, err = s.pinned(r.root, prefix, "paper.tex", m.PaperTeXSHA256, maxSource); err != nil {
		return err
	}
	index, err := indexTeX(string(s.tex))
	if err != nil {
		return err
	}
	if s.extracts, err = s.pinned(r.root, prefix, "source_extracts.md", m.SourceExtractsSHA256, maxSource); err != nil {
		return err
	}
	doc, err := s.pinned(r.root, prefix, "DEFENSE_RU.md", m.DefenseRUSHA256, maxDocument)
	if err != nil {
		return err
	}
	if err := paper.ValidateDefenseRU(doc, r.problem.TargetDecl, r.bindings.AuditReceiptSHA256); err != nil {
		return fmt.Errorf("C0_DEFENSE_INVALID: %w", err)
	}
	claims, err := s.pinned(r.root, prefix, "claim_map.json", m.ClaimMapSHA256, maxDocument)
	if err != nil {
		return err
	}
	var cm ClaimMap
	if novelty.Decode(claims, &cm) != nil || cm.SchemaVersion != "ar.claim_map.v1" {
		return errors.New("invalid paper claim map")
	}
	if err := r.checkClaims(cm.Claims, index.labels); err != nil {
		return err
	}
	s.claimDecls = make(map[string]string, len(cm.Claims))
	for _, claim := range cm.Claims {
		if _, exists := s.claimDecls[claim.TeXLabel]; exists {
			return errors.New("duplicate paper claim label")
		}
		s.claimDecls[claim.TeXLabel] = r.spans[claim.LeanDecl].Name
	}
	if err := r.checkRouting(s, prefix); err != nil {
		return err
	}
	if err := s.checkBibliography(r.root, prefix); err != nil {
		return err
	}
	if err := s.checkVisual(r.root, prefix); err != nil {
		return err
	}
	if err := r.checkOracles(s, prefix, index.tables); err != nil {
		return err
	}
	draft, err := s.pinned(r.root, prefix, "explorer/draft.html", m.ExplorerDraftSHA256, 128<<20)
	if err != nil {
		return err
	}
	return checkExplorer(draft, s.bindings, "")
}

func (r *run) checkRouting(s *sealedPaper, prefix string) error {
	profile, err := s.pinned(r.root, prefix, "proof_profile.json", s.meta.ProofProfileSHA256, maxSource)
	if err != nil {
		return err
	}
	var got paper.ProofProfile
	if novelty.Decode(profile, &got) != nil || !reflect.DeepEqual(got, r.profile) {
		return errors.New("proof_profile.json differs from verified Lean inventory")
	}
	raw, err := s.pinned(r.root, prefix, "mode_decision.json", s.meta.ModeDecisionSHA256, maxDocument)
	if err != nil {
		return err
	}
	var env paper.ModeDecisionEnvelope
	policy := r.evidencePolicy()
	if novelty.Decode(raw, &env) != nil || !novelty.VerifyV3(policy, novelty.V3ModeDecision, env.Decision, env.Signature) {
		return errors.New("invalid mode_decision Ed25519 signature")
	}
	d := env.Decision
	if err := paper.ValidateModeDecision(d); err != nil {
		return err
	}
	if slices.Contains(r.contributingFamilies(), d.Family) || policy.ModelToFamily(d.Model) != d.Family {
		return errors.New("router family independence violation")
	}
	if d.VenueProfile != s.meta.VenueProfile || d.ProofProfileSHA256 != s.meta.ProofProfileSHA256 || d.DowngradeCount >= s.receipt.Round {
		return errors.New("mode_decision binding mismatch")
	}
	for _, part := range [][]string{d.ProofAllocation.MainText, d.ProofAllocation.Appendix, d.ProofAllocation.Blueprint} {
		for _, decl := range part {
			if !r.decls[decl] {
				return errors.New("unknown mode proof allocation")
			}
		}
	}
	s.mode = d
	return nil
}

// Read the actual embedded explorer document, not a hash mentioned in some
// unrelated HTML comment, title, sample source, or UI script.
func checkExplorer(raw []byte, b paper.ReviewBindingsV2, statementHash string) error {
	marker := []byte("<script>const data = ")
	_, rest, ok := bytes.Cut(raw, marker)
	if !ok || bytes.Contains(rest, marker) {
		return errors.New("missing explorer data")
	}
	dec := jsontext.NewDecoder(bytes.NewReader(rest))
	data, err := dec.ReadValue()
	type proof struct{ ChallengeSHA, ReceiptSHA string }
	var doc struct {
		Status    string         `json:"audit_status"`
		Challenge jsontext.Value `json:"challenge_sha256"`
		Receipt   jsontext.Value `json:"audit_receipt_sha256"`
		Statement *string        `json:"statement_audit_sha256"`
		Proofs    []proof        `json:"Proofs"`
	}
	want := "pending_pc"
	if statementHash != "" {
		want = "audited"
	}
	mismatch := errors.New("explorer audit_status, proof or statement_audit_sha256 mismatch")
	if err != nil || json.Unmarshal(data, &doc) != nil || doc.Status != want || doc.Statement == nil || *doc.Statement != statementHash {
		return mismatch
	}
	// The original explorer stores both hashes on its first proof. Never
	// override a present (even empty or null) top-level binding with a fallback.
	var got proof
	if doc.Challenge == nil && doc.Receipt == nil {
		if len(doc.Proofs) == 0 {
			return mismatch
		}
		got = doc.Proofs[0]
	} else if json.Unmarshal(doc.Challenge, &got.ChallengeSHA) != nil || json.Unmarshal(doc.Receipt, &got.ReceiptSHA) != nil {
		return mismatch
	}
	if got.ChallengeSHA != b.ChallengeSHA256 || got.ReceiptSHA != b.AuditReceiptSHA256 {
		return mismatch
	}
	return nil
}

var (
	shaPattern    = regexp.MustCompile(`^[0-9a-f]{64}$`)
	secretPattern = regexp.MustCompile(`(?i)(?:\b(?:api[_.-]?key|(?:openalex|semantic_scholar|crossref|arxiv|alphaxiv)[_.-]?(?:api[_.-]?)?(?:key|token)|access[_.-]?token|refresh[_.-]?token|client[_.-]?secret|authorization|password|token)\b["'\s]*[:=]["'\s]*[^\s"'&,}]+|\bbearer\s+[a-z0-9._~+/-]+|\b(?:sk-[a-z0-9_-]{12,}|gh[pousr]_[a-z0-9]{16,}|AIza[\w-]{30,})|-----BEGIN [^\n]*PRIVATE KEY-----)`)
	encodedSecret = regexp.MustCompile(`[A-Za-z0-9+/_-]{16,}={0,2}`)
	percentRun    = regexp.MustCompile(`(?:%[a-fA-F0-9]{2})+`)
	bibKey        = regexp.MustCompile(`(?i)@([a-z]+)\s*[{(]\s*([^\s,{}()]+)\s*,`)
)

func leaksSecret(data []byte) bool {
	text := string(data)
	for range 3 {
		if secretPattern.MatchString(text) {
			return true
		}
		for _, token := range encodedSecret.FindAllString(text, -1) {
			for _, encoding := range []*base64.Encoding{base64.RawStdEncoding, base64.RawURLEncoding} {
				if raw, err := encoding.DecodeString(strings.TrimRight(token, "=")); err == nil && secretPattern.Match(raw) {
					return true
				}
			}
		}
		if !strings.Contains(text, "%") {
			break
		}
		// A literal '%' elsewhere in an abstract must not defeat redaction.
		decoded := percentRun.ReplaceAllStringFunc(text, func(s string) string {
			plain, _ := url.PathUnescape(s) // only syntactically valid runs match
			return plain
		})
		if decoded == text {
			break
		}
		text = decoded
	}
	return false
}

func (s *sealedPaper) checkBibliography(root *os.Root, prefix string) error {
	m := s.meta
	refs, err := s.pinned(root, prefix, "references.bib", m.ReferencesBibSHA256, maxSource)
	if err != nil {
		return err
	}
	raw, err := s.pinned(root, prefix, "bib_verification.json", m.BibVerificationSHA256, maxSource)
	if err != nil {
		return err
	}
	b := &s.bib
	if novelty.Decode(raw, b) != nil || b.SchemaVersion != paper.BibVerificationSchema ||
		b.PaperTeXSHA256 != m.PaperTeXSHA256 || b.ReferencesBibSHA256 != m.ReferencesBibSHA256 ||
		b.SourceExtractsSHA256 != m.SourceExtractsSHA256 {
		return errors.New("invalid bib_verification.json binding")
	}
	clean, err := novelty.Canonical(b)
	if err != nil || leaksSecret(clean) {
		return errors.New("C0_SECRET_LEAK: bib_verification.json")
	}
	if len(b.Findings) != 0 {
		return fmt.Errorf("%s: bibliography failure", b.Findings[0].Code)
	}
	seen := map[string]bool{}
	for _, match := range bibKey.FindAllStringSubmatch(uncomment(string(refs)), -1) {
		kind, key := strings.ToLower(match[1]), match[2]
		if kind == "comment" || kind == "string" || kind == "preamble" {
			continue
		}
		e, ok := b.Entries[key]
		if !ok || !e.Verified {
			return errors.New("C0_BIB_PHANTOM: unverified bibliography record")
		}
		if seen[key] || e.BibKey != key || strings.TrimSpace(e.CanonicalID) == "" || strings.TrimSpace(e.Title) == "" {
			return errors.New("C0_BIB_INVALID: repeated or unbound entry")
		}
		seen[key] = true
	}
	if len(seen) != len(b.Entries) || len(seen) == 0 {
		return errors.New("C0_BIB_INVALID: incomplete bibliography inventory")
	}
	s.refs = refs
	_, err = paper.CheckWinningCitations(s.trace, refs, s.tex, *b)
	return err
}

var (
	graphics   = regexp.MustCompile(`\\(?:\\|includegraphics\b)`)
	rasterExt  = regexp.MustCompile(`(?i)\.(?:png|jpe?g|gif|tiff?|webp|bmp|jp2|p[bgp]m|pnm)$`)
	vectorPath = regexp.MustCompile(`^figure_inputs/(?:[A-Za-z0-9_-]+/)*[A-Za-z0-9_-][A-Za-z0-9_.-]*\.(?:pdf|eps|svg)$`)
)

func (s *sealedPaper) checkFigures(root *os.Root, prefix string) error {
	figures := map[string]bool{}
	for _, f := range s.meta.FigureInputs {
		name := strings.TrimPrefix(f.Path, "06_paper/")
		if rasterExt.MatchString(name) {
			return errors.New("C0_RASTER_TEX: raster figure input")
		}
		if !vectorPath.MatchString(name) || !fs.ValidPath(name) {
			return errors.New("invalid figure_inputs path")
		}
		if _, err := s.pinned(root, prefix, name, f.SHA256, maxSource); err != nil {
			return err
		}
		figures[name] = true
	}
	tex := uncomment(string(s.tex))
	for _, loc := range graphics.FindAllStringIndex(tex, -1) {
		if tex[loc[0]:loc[1]] == `\\` {
			continue
		}
		rest := strings.TrimPrefix(spaceTrim(tex[loc[1]:]), "*")
		for {
			_, tail, ok := texArg(rest, '[')
			if !ok {
				break
			}
			rest = tail
		}
		name, _, ok := texArg(rest, '{')
		name = strings.Trim(name, " \"{}")
		if !ok || rasterExt.MatchString(name) {
			return errors.New("C0_RASTER_TEX: raster includegraphics")
		}
		if !figures[name] && !figures[name+".pdf"] {
			return errors.New("unsealed figure input")
		}
	}
	return nil
}

func (s *sealedPaper) checkVisual(root *os.Root, prefix string) error {
	if err := s.checkFigures(root, prefix); err != nil {
		return err
	}
	m := s.meta
	pdf, err := s.pinned(root, prefix, "paper.pdf", m.PaperPDFSHA256, 128<<20)
	if err != nil {
		return err
	}
	if len(pdf) <= 1024 || !bytes.HasPrefix(pdf, []byte("%PDF-")) || !bytes.HasSuffix(bytes.TrimSpace(pdf), []byte("%%EOF")) {
		return errors.New("invalid paper PDF")
	}
	raw, err := s.pinned(root, prefix, "pdf_visual_lint.json", m.PDFVisualLintSHA256, maxDocument)
	if err != nil {
		return err
	}
	l := &s.lint
	if novelty.Decode(raw, l) != nil || l.SchemaVersion != paper.PDFVisualLintSchema || l.PaperTeXSHA256 != m.PaperTeXSHA256 || l.PaperPDFSHA256 != m.PaperPDFSHA256 {
		return errors.New("invalid pdf_visual_lint.json binding")
	}
	if err := s.lintFindings(); err != nil {
		return err
	}
	if l.PageCount < 1 || l.PageCount != len(l.Pages) || !slices.Equal(l.Pages, s.receipt.Pages) {
		return errors.New("incomplete authenticated page inventory")
	}
	for i, p := range l.Pages {
		name := fmt.Sprintf("pages/page-%02d.png", i+1)
		if p.Page != i+1 || strings.TrimPrefix(p.Path, "06_paper/") != name {
			return errors.New("invalid rendered page path or sequence")
		}
		if _, err := s.pinned(root, prefix, name, p.SHA256, 128<<20); err != nil {
			return err
		}
	}
	return nil
}

func (s *sealedPaper) lintFindings() error {
	l := &s.lint
	switch {
	case l.RasterImageCount != 0:
		return errors.New("C0_RASTER_PDF: embedded image")
	case l.TextOverlapCount != 0:
		return errors.New("C0_TEXT_OVERLAP: text boxes overlap")
	case l.MarginViolations != 0:
		return errors.New("C0_MARGIN_OUT_OF_BOUNDS")
	case l.ChkTeXErrorCount != 0:
		return errors.New("C0_CHKTEX_ERROR")
	}
	warnings := 0
	for _, f := range l.Findings {
		if s.receipt.C0Status != "WAIVABLE_FATAL" || (f.Code != paper.C0ChkTeXWarn && f.Code != paper.C0LaTeXOverfullMicro) {
			return fmt.Errorf("%s: unwaived PDF lint finding", f.Code)
		}
		if f.Code == paper.C0ChkTeXWarn {
			warnings++
		}
	}
	if warnings != l.ChkTeXWarningCount {
		return errors.New("C0_CHKTEX_WARN: missing or inconsistent warnings")
	}
	return nil
}

func (r *run) stage3Oracle(hash string) bool {
	var rec admission.Receipt
	if decode(r.root, admission.ReceiptPath, &rec) != nil || rec.SchemaVersion != admission.ReceiptSchema ||
		rec.RunID != r.problem.RunID || rec.ProblemID != r.problem.ProblemID || rec.ChallengeSHA256 != r.problem.ChallengeSHA256 ||
		!rec.Survived || !rec.SelfTestRefuted || !rec.ExactArithmetic || rec.CheckedPoints < 10 || rec.CounterexamplesFound != 0 ||
		rec.PythonBSHA256 != rec.PythonBOSHA256 || rec.ScriptSHA256 != hash {
		return false
	}
	script, err := document(r.root, admission.ScriptPath, maxDocument)
	if err != nil || digest(script) != hash {
		return false
	}
	sig := rec.Signature
	rec.Signature = nil
	b, err := novelty.Canonical(rec)
	return err == nil && ed25519.Verify(r.evidencePolicy().SweepPub, append([]byte("autoresearcher/v6/falsify/v1\x00"), b...), sig)
}

var aroProblemToken = regexp.MustCompile(`(?i)(?:^|[^a-z])aro(?:[0-9]+)?(?:$|[^a-z])`)

func isAroBenchProblem(p admission.Problem) bool {
	return p.DomainProfile == "optimization" &&
		(aroProblemToken.MatchString(p.RunID) || aroProblemToken.MatchString(p.ProblemID))
}

func (r *run) checkOracles(s *sealedPaper, prefix string, tables map[string]bool) error {
	m := s.meta
	raw, err := s.pinned(r.root, prefix, "table_metrics.json", m.TableMetricsSHA256, maxSource)
	if err != nil {
		return err
	}
	if len(m.TableChecks) != len(tables) || len(s.receipt.TableReplays) != len(tables) {
		return errors.New("C0_TABLE_CHECK_FAIL: incomplete replay inventory")
	}
	metrics, err := tablecheck.Decode(raw)
	if err != nil || metrics.Version != "ar.metrics.v1" || len(metrics.Tables) != len(tables) {
		return errors.New("C0_TABLE_CHECK_FAIL: invalid table metrics inventory")
	}
	if len(tables) == 0 {
		if metrics.Producer != "" || metrics.Digest != "" || len(metrics.Scalars) != 0 {
			return errors.New("C0_TABLE_CHECK_FAIL: unaudited metrics")
		}
		return nil
	}
	first := m.TableChecks[0]
	if err := r.authorizeOracle(first, metrics); err != nil {
		return err
	}
	for i, c := range m.TableChecks {
		if !tables[c.Label] || strings.TrimSpace(c.Producer) == "" || strings.TrimPrefix(c.MetricsPath, "06_paper/") != "table_metrics.json" || c.MetricsSHA256 != m.TableMetricsSHA256 {
			return errors.New("C0_TABLE_CHECK_FAIL: invalid metrics, label or producer")
		}
		delete(tables, c.Label)
		a := s.receipt.TableReplays[i]
		if c.Authority != first.Authority || c.Producer != first.Producer || c.ProducerScript != first.ProducerScript || c.ScriptSHA256 != first.ScriptSHA256 {
			return errors.New("C0_TABLE_UNAUTHORIZED_PRODUCER: mixed metrics authorities")
		}
		if (c.Authority == paper.Stage3FalsifyOracle || c.Authority == paper.AroBenchOracle) && a.OptimizedMetricsSHA256 != m.TableMetricsSHA256 {
			return errors.New("C0_TABLE_CHECK_FAIL: optimized oracle replay mismatch")
		}
		if a.Authority != c.Authority || a.Producer != c.Producer || a.Label != c.Label ||
			a.ScriptSHA256 != c.ScriptSHA256 || a.MetricsSHA256 != c.MetricsSHA256 ||
			(a.OptimizedMetricsSHA256 != "" && a.OptimizedMetricsSHA256 != c.MetricsSHA256) {
			return errors.New("C0_TABLE_CHECK_FAIL: unauthenticated replay")
		}
	}
	return replayTables(first, s.tex, raw)
}

func (r *run) authorizeOracle(c paper.TableCheckV2, metrics tablecheck.Metrics) error {
	builtin := c.Producer == "star-convex" || c.Producer == "bsu-t1-noisy-adr"
	switch c.Authority {
	case paper.BuiltinGo:
		if builtin && c.ProducerScript == "" && c.ScriptSHA256 == "" {
			return nil
		}
	case paper.AroBenchOracle:
		// Archive replay needs only the admitted identity, signed evidence and
		// release pin, never a checkout, virtual environment or Python process.
		if isAroBenchProblem(r.problem) && c.Label == tablecheck.AroBenchLabel &&
			c.Producer == tablecheck.AroBenchProducer && c.ProducerScript == paper.AroBenchScript &&
			shaPattern.MatchString(c.ScriptSHA256) && paper.IsAuthorizedAroBenchSHA256(c.ScriptSHA256) &&
			metrics.Producer == tablecheck.AroBenchProducer && metrics.Digest == c.ScriptSHA256 {
			return nil
		}
	case paper.Stage3FalsifyOracle:
		if !builtin && c.Producer != tablecheck.AroBenchProducer && c.Label != tablecheck.AroBenchLabel &&
			c.ProducerScript == admission.ScriptPath && r.stage3Oracle(c.ScriptSHA256) {
			if metrics.Digest != c.ScriptSHA256 {
				return errors.New("C0_TABLE_CHECK_FAIL: Stage 3 metrics identity mismatch")
			}
			return nil
		}
	}
	return errors.New("C0_TABLE_UNAUTHORIZED_PRODUCER")
}

func replayTables(c paper.TableCheckV2, source, raw []byte) error {
	// Never run Python or a drafter producer during offline verification. The
	// C0 authority pins both isolated Python replays. A builtin must ALSO
	// succeed without the metrics file, so an arbitrary name cannot register it.
	return scratch(func(dir string) error {
		tex, metrics := filepath.Join(dir, "paper.tex"), filepath.Join(dir, "table_metrics.json")
		if err := os.WriteFile(tex, []byte(texLines(string(source))), 0600); err != nil {
			return err
		}
		if err := os.WriteFile(metrics, raw, 0600); err != nil {
			return err
		}
		// Run checks the complete table/scalar inventory, not just c.Label.
		if c.Authority == paper.BuiltinGo {
			if err := tablecheck.Run(tex, c.Producer, "", c.Label); err != nil {
				return fmt.Errorf("C0_TABLE_CHECK_FAIL: builtin %s: %w", c.Label, err)
			}
		}
		if err := tablecheck.Run(tex, c.Producer, metrics, c.Label); err != nil {
			return fmt.Errorf("C0_TABLE_CHECK_FAIL: %s: %w", c.Label, err)
		}
		return nil
	})
}
