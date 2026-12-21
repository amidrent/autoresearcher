package paper

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/sha256"
	json "encoding/json/v2"
	"errors"
	"fmt"
	"io/fs"
	"net/url"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strings"
	"syscall"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/tablecheck"
	"autoresearcher/internal/v6/tracks"
)

const (
	citationTraceFile  = "04_proof/citations_trace.json"
	texFile            = "06_paper/paper.tex"
	bibFile            = "06_paper/references.bib"
	pdfFile            = "06_paper/paper.pdf"
	bibReportFile      = "06_paper/bib_verification.json"
	metricsFile        = "06_paper/table_metrics.json"
	lintFile           = "06_paper/pdf_visual_lint.json"
	extractsFile       = admission.ExtractsPath
	claimFile          = "06_paper/claim_map.json"
	profileFile        = "06_paper/proof_profile.json"
	modeFile           = "06_paper/mode_decision.json"
	defenseFile        = "07_referee/DEFENSE_RU.md"
	draftFile          = "06_paper/explorer/draft.html"
	buildFile          = "06_paper/build_meta.json"
	maxPaperSource     = 16 << 20
	maxPDFSize         = 128 << 20
	C0Pass             = "PASS"
	C0WaivableFatal    = "WAIVABLE_FATAL"
	C0NonwaivableFatal = "NONWAIVABLE_FATAL"
)

func sumBytes(b []byte) string { return fmt.Sprintf("%x", sha256.Sum256(b)) }

func addFinding(list *[]Contour0Finding, code Contour0Code, location, detail string, pt float64) {
	id := fmt.Sprintf("%s-%d", strings.ReplaceAll(string(code), "_", "-"), len(*list)+1)
	*list = append(*list, Contour0Finding{id, code, "FATAL", pt, location, detail})
}

// Publish by same-directory rename. Never truncate an existing artifact or
// follow an alias, including aliases to earlier stages inside the run root.
func publishPaper(root *os.Root, name string, data []byte) error {
	unsafe := errors.New("unsafe Stage 6 publication path")
	if !fs.ValidPath(name) || !strings.HasPrefix(name, "06_paper/") || len(data) == 0 {
		return unsafe
	}
	for d := path.Dir(name); d != "."; d = path.Dir(d) {
		if st, err := root.Lstat(d); err != nil || !st.IsDir() {
			return unsafe
		}
	}
	if st, err := root.Lstat(name); err == nil {
		if !st.Mode().IsRegular() || st.Sys().(*syscall.Stat_t).Nlink != 1 {
			return unsafe
		}
	} else if !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	tmp := name + "." + rand.Text()
	f, err := root.OpenFile(tmp, os.O_WRONLY|os.O_CREATE|os.O_EXCL|syscall.O_NOFOLLOW, 0600)
	if err != nil {
		return err
	}
	defer root.Remove(tmp)
	_, err = f.Write(data)
	if err == nil {
		err = f.Sync()
	}
	if err = errors.Join(err, f.Close()); err != nil {
		return err
	}
	return root.Rename(tmp, name)
}

// MechanicalOptions contains only caller-selected authority and inventory.
// A Stage 3 oracle requires the externally trusted sweep public key. No signing
// key ever crosses this API. Stage 5 must already have passed independently.
type MechanicalOptions struct {
	RunID                string
	Round, Attempt       int
	VenueProfile         string
	FigureInputs         []FigureInput
	TableChecks          []TableCheckV2
	SweepPub             ed25519.PublicKey
	CitationsTraceSHA256 string
	Bib                  BibOptions
	Tools                ToolOptions
}

// MechanicalResult is the handoff between checking and sealing. The caller
// signs and durably writes Attempt before retrying or generating draft.html.
// The private snapshot prevents a changed file from being blessed at seal.
type MechanicalResult struct {
	Attempt       Contour0AttemptReceipt
	attemptDigest string
	traceHash     string
	build         BuildMetaV2
	pages         []PageRender
	replays       []TableReplayRecord
}

// Mid-proof identifiers are data, never request targets. Preserve case in a
// URL's path, query and fragment (in particular for repository file names).
func externalCitationID(raw string) string {
	raw = strings.TrimSpace(raw)
	if strings.HasPrefix(strings.ToLower(raw), "url:") {
		raw = strings.TrimSpace(raw[4:])
	}
	id := canonicalID(raw, "")
	if strings.HasPrefix(id, "doi:") || strings.HasPrefix(id, "arxiv:") {
		return id
	}
	u, err := url.Parse(strings.ReplaceAll(raw, `\_`, "_"))
	if err != nil || u.User != nil || (u.Scheme != "https" && u.Scheme != "http") || u.Hostname() == "" {
		return ""
	}
	u.Host = strings.ToLower(u.Host)
	return u.String()
}

// recordIDs deliberately drops non-registry URLs. For those, read the actual
// url field with the same bounded BibTeX grammar, not a substring search over
// titles, comments, unused macros or an unrelated entry. parseBib ran first.
func bibURLs(raw []byte) (map[string]string, error) {
	p := bibParser{s: string(raw), macros: map[string]string{}}
	for _, m := range strings.Fields("jan feb mar apr may jun jul aug sep oct nov dec") {
		p.macros[m] = m
	}
	urls := map[string]string{}
	for p.take('@') {
		kind := strings.ToLower(p.name())
		p.skip()
		if p.pos >= len(p.s) {
			return nil, errBibSyntax
		}
		if kind == "comment" {
			_, next, ok := balanced(p.s, p.pos)
			if !ok {
				return nil, errBibSyntax
			}
			p.pos = next
			continue
		}
		end := map[byte]byte{'{': '}', '(': ')'}[p.s[p.pos]]
		p.pos++
		var key string
		if kind != "string" {
			key = p.name()
			if !p.take(',') {
				return nil, errBibSyntax
			}
		}
		fields, err := p.fields(end)
		if err != nil {
			return nil, err
		}
		if kind == "string" {
			for k, v := range fields {
				p.macros[k] = v
			}
		} else if id := externalCitationID(fields["url"]); id != "" {
			urls[key] = id
		}
	}
	return urls, nil
}

// The controller verifies the closed proof DTO and its signature. Paper
// (below proof in the dependency graph) reads only this projection.
func winningIDs(trace []byte) (map[string]bool, error) {
	if trace == nil {
		return nil, nil
	}
	var projection struct {
		Schema  string `json:"schema_version"`
		Entries []struct {
			CanonicalID string `json:"canonical_id"`
			Used        bool   `json:"used_in_winning_proof"`
			Disposition string `json:"disposition"`
		} `json:"entries"`
	}
	if json.Unmarshal(trace, &projection) != nil || projection.Schema != "ar.citations_trace.v1" || projection.Entries == nil || len(projection.Entries) > 12 {
		return nil, errors.New("invalid citation trace")
	}
	ids := map[string]bool{}
	for _, item := range projection.Entries {
		if item.Used != (item.Disposition == "used_in_winning_proof") {
			return nil, errors.New("invalid winning disposition")
		}
		if !item.Used {
			continue
		}
		if id := externalCitationID(item.CanonicalID); id != "" {
			ids[id] = false
		} else {
			scheme, _, _ := strings.Cut(strings.ToLower(strings.TrimSpace(item.CanonicalID)), ":")
			switch scheme {
			case "doi", "arxiv", "url", "http", "https":
				return nil, errors.New("malformed external winning identifier")
			}
		}
	}
	return ids, nil
}

// CheckWinningCitations checks manuscript completeness and returns the keys
// restricted to bibliographic mentions. An unrelated frozen DOI in the same
// BibTeX record cannot lend its extract to an unfrozen URL or arXiv version.
func CheckWinningCitations(trace, refs, tex []byte, bib BibVerification) (map[string]bool, error) {
	ids, err := winningIDs(trace)
	if err != nil || len(ids) == 0 {
		return nil, err
	}
	records, err := parseBib(refs)
	if err != nil {
		return nil, err
	}
	urls, err := bibURLs(refs)
	if err != nil {
		return nil, err
	}
	occurrences, code := ExtractCitations(string(tex))
	if code != "" || len(occurrences) != len(bib.Occurrences) {
		return nil, errors.New("invalid manuscript citations")
	}
	cited := map[string]bool{}
	for i, occ := range occurrences {
		bound := bib.Occurrences[i]
		if bound.BibKey != occ.BibKey || bound.OccurrenceID != occ.OccurrenceID || bound.TeXLine != occ.TeXLine {
			return nil, errors.New("unbound manuscript citation")
		}
		cited[occ.BibKey] = true
	}
	mentionOnly := map[string]bool{}
	for _, record := range records {
		entry := bib.Entries[record.key]
		if !cited[record.key] || !entry.Verified || entry.BibKey != record.key {
			continue
		}
		if len(record.ids) != 0 && entry.CanonicalID != record.ids[0] {
			return nil, errors.New("unbound bibliography identifier")
		}
		for _, id := range append(record.ids, urls[record.key]) {
			if _, required := ids[id]; !required {
				continue
			}
			ids[id] = true
			if id != entry.CanonicalID || id != entry.ExtractSourceBinding.CanonicalID {
				mentionOnly[record.key] = true
			}
		}
	}
	for _, found := range ids {
		if !found {
			return nil, errors.New("winning source missing from bibliography or uncited in manuscript")
		}
	}
	return mentionOnly, nil
}

func (r *MechanicalResult) checkTrace(root *os.Root, pin string, bib BibVerification) error {
	if _, err := root.Lstat(citationTraceFile); errors.Is(err, fs.ErrNotExist) && pin == "" {
		return nil
	}
	trace, err := readProofFile(root, citationTraceFile, maxPaperSource)
	if err != nil || pin != "" && sumBytes(trace) != pin {
		return errors.New("missing or stale proof citation trace")
	}
	r.traceHash = sumBytes(trace)
	refs, err := readProofFile(root, bibFile, maxPaperSource)
	if err != nil || sumBytes(refs) != bib.ReferencesBibSHA256 {
		return errors.New("changed bibliography")
	}
	tex, err := readProofFile(root, texFile, maxPaperSource)
	if err != nil || sumBytes(tex) != bib.PaperTeXSHA256 {
		return errors.New("changed manuscript")
	}
	if _, err := CheckWinningCitations(trace, refs, tex, bib); err != nil {
		addFinding(&r.Attempt.Findings, C0BibInvalid, citationTraceFile, err.Error(), 0)
	}
	return nil
}

func (r MechanicalResult) CanSeal() bool {
	return r.Attempt.Status == C0Pass || r.Attempt.Status == C0WaivableFatal && r.Attempt.Attempt == 3
}

func attemptFile(round, attempt int) string {
	return fmt.Sprintf("07_referee/rounds/r%d/c0_attempt_%d.json", round, attempt)
}

func readAttempt(root *os.Root, run string, round, attempt int) (Contour0AttemptReceipt, string, error) {
	var a Contour0AttemptReceipt
	raw, err := readProofFile(root, attemptFile(round, attempt), maxPaperSource)
	if err != nil || novelty.Decode(raw, &a) != nil || a.SchemaVersion != Contour0AttemptSchema || a.RunID != run || a.Round != round || a.Attempt != attempt || len(a.Signature) != ed25519.SignatureSize {
		return a, "", errors.New("missing or mismatched signed Contour 0 attempt")
	}
	return a, sumBytes(raw), nil
}

func attemptDigest(a Contour0AttemptReceipt) (string, error) {
	a.Signature = nil
	b, err := novelty.Canonical(a)
	return sumBytes(b), err
}

func (r *MechanicalResult) finish() (MechanicalResult, error) {
	a := &r.Attempt
	a.Status = C0Pass
	for _, f := range a.Findings {
		if f.Code == C0ChkTeXWarn || (f.Code == C0LaTeXOverfullMicro && f.OverfullPt > 0 && f.OverfullPt <= 3) {
			a.Status = C0WaivableFatal
		} else {
			a.Status = C0NonwaivableFatal
			break
		}
	}
	var err error
	r.attemptDigest, err = attemptDigest(*a)
	return *r, err
}

func (r *MechanicalResult) readInput(root *os.Root, name string, limit int64) ([]byte, error) {
	b, err := readProofFile(root, name, limit)
	if err == nil {
		r.Attempt.InputSHA256[name] = sumBytes(b)
	}
	return b, err
}

func (r *MechanicalResult) initialize(root *os.Root, o MechanicalOptions) (ProofProfile, error) {
	var profile ProofProfile
	if root == nil || !validLabel(o.RunID) || o.Attempt < 1 || o.Attempt > 3 || o.Round < 1 || o.Round > 3 {
		return profile, errors.New("invalid Contour 0 attempt identity")
	}
	if _, err := LookupVenueProfile(o.VenueProfile); err != nil {
		return profile, err
	}
	r.Attempt = Contour0AttemptReceipt{SchemaVersion: Contour0AttemptSchema, RunID: o.RunID, Round: o.Round, Attempt: o.Attempt, InputSHA256: map[string]string{}, Findings: []Contour0Finding{}}
	if o.Attempt > 1 {
		prev, digest, err := readAttempt(root, o.RunID, o.Round, o.Attempt-1)
		if err != nil || (prev.Status != C0NonwaivableFatal && prev.Status != C0WaivableFatal) {
			return profile, errors.New("invalid mechanical retry predecessor")
		}
		r.Attempt.PrevAttemptSHA256 = digest
	}
	for _, name := range []string{auditFile, texFile, extractsFile, claimFile, modeFile, profileFile} {
		b, err := r.readInput(root, name, maxPaperSource)
		if err != nil {
			return profile, err
		}
		if name == profileFile && (novelty.Decode(b, &profile) != nil || profile.SchemaVersion != ProofProfileSchema || profile.AuditReceiptSHA256 != r.Attempt.InputSHA256[auditFile]) {
			return profile, errors.New("unbound proof profile")
		}
	}
	// Missing bibliography and defense are repairable draft defects, not
	// infrastructure errors. Their absence must not bypass the attempt log.
	_, _ = r.readInput(root, bibFile, maxPaperSource)
	_, _ = r.readInput(root, defenseFile, maxPaperSource)
	in := r.Attempt.InputSHA256
	for _, f := range o.FigureInputs {
		if !figurePath.MatchString(f.Path) || !sha256Pattern.MatchString(f.SHA256) || in[f.Path] != "" {
			return profile, errors.New("invalid vector inventory")
		}
		if _, err := r.readInput(root, f.Path, maxPDFSize); err != nil || in[f.Path] != f.SHA256 {
			return profile, errors.New("changed vector input")
		}
	}
	r.build = BuildMetaV2{
		SchemaVersion: BuildMetaV2Schema, VenueProfile: o.VenueProfile,
		PaperTeXSHA256: in[texFile], ReferencesBibSHA256: in[bibFile], ClaimMapSHA256: in[claimFile],
		DefenseRUSHA256: in[defenseFile], SourceExtractsSHA256: in[extractsFile],
		ProofProfileSHA256: in[profileFile], ModeDecisionSHA256: in[modeFile],
		FigureInputs: slices.Clone(o.FigureInputs), TableChecks: slices.Clone(o.TableChecks),
	}
	r.replays = []TableReplayRecord{}
	return profile, nil
}

var (
	errUnauthorized  = errors.New("C0_TABLE_UNAUTHORIZED_PRODUCER")
	errTableMismatch = errors.New("C0_TABLE_CHECK_FAIL")
)

// Replay admission.Receipt's existing Stage 3 domain, with the signature
// omitted from the canonical message. Never accept an unkeyed script hash.
func (r *MechanicalResult) authorizedScript(root *os.Root, pub ed25519.PublicKey) ([]byte, error) {
	if len(pub) != ed25519.PublicKeySize {
		return nil, errUnauthorized
	}
	raw, err := r.readInput(root, admission.ReceiptPath, 4<<20)
	var a admission.Receipt
	if err != nil || novelty.Decode(raw, &a) != nil || a.SchemaVersion != admission.ReceiptSchema || a.RunID != r.Attempt.RunID {
		return nil, errUnauthorized
	}
	sig := a.Signature
	a.Signature = nil
	msg, err := novelty.Canonical(a)
	if err != nil || !ed25519.Verify(pub, append([]byte("autoresearcher/v6/falsify/v1\x00"), msg...), sig) {
		return nil, errUnauthorized
	}
	if _, err := time.Parse(time.RFC3339, a.ExecutedAt); err != nil || !strings.HasSuffix(a.ExecutedAt, "Z") ||
		!a.Survived || !a.ExactArithmetic || !a.SelfTestRefuted || a.CounterexamplesFound != 0 || a.CheckedPoints < 10 ||
		!sha256Pattern.MatchString(a.SamplePointsSHA256) || !sha256Pattern.MatchString(a.PythonBSHA256) || a.PythonBSHA256 != a.PythonBOSHA256 {
		return nil, errUnauthorized
	}
	problem, err := r.readInput(root, admission.ProblemPath, 4<<20)
	var p admission.Problem
	if err != nil || json.Unmarshal(problem, &p) != nil || p.RunID != a.RunID || p.ProblemID == "" || p.ProblemID != a.ProblemID || p.ChallengeSHA256 != a.ChallengeSHA256 {
		return nil, errUnauthorized
	}
	challenge, err := r.readInput(root, challengeFile, maxModuleBytes)
	if err != nil || sumBytes(challenge) != a.ChallengeSHA256 {
		return nil, errUnauthorized
	}
	script, err := r.readInput(root, admission.ScriptPath, 4<<20)
	if err != nil || sumBytes(script) != a.ScriptSHA256 {
		return nil, errUnauthorized
	}
	return script, nil
}

func readAroScript(repo string) ([]byte, error) {
	dir, err := pinToolDir(filepath.Join(repo, filepath.Dir(AroBenchScript)))
	if err != nil {
		return nil, errUnauthorized
	}
	defer dir.Close()
	root, err := os.OpenRoot(fmt.Sprintf("/proc/self/fd/%d", dir.Fd()))
	if err != nil {
		return nil, errUnauthorized
	}
	defer root.Close()
	// readProofFile checks O_NOFOLLOW, regular-file identity and bounded size.
	script, err := readProofFile(root, filepath.Base(AroBenchScript), 4<<20)
	if err != nil || !IsAuthorizedAroBenchSHA256(sumBytes(script)) {
		return nil, errUnauthorized
	}
	return script, nil
}

// RunAroBench is shared by drafting and Contour 0. Only the former caches its
// result; sealing always requires a fresh pair of byte-identical executions.
func RunAroBench(ctx context.Context, o ToolOptions) (*tablecheck.Metrics, error) {
	repo := o.RepoRoot
	if repo == "" {
		var err error
		repo, err = tracks.FindRepoRoot("")
		if err != nil {
			return nil, errUnauthorized
		}
	}
	script, err := readAroScript(repo)
	if err != nil {
		return nil, err
	}
	o.aroSite, err = o.pinSitePackages(repo)
	if err != nil {
		return nil, fmt.Errorf("ARO site-packages: %w", err)
	}
	defer o.aroSite.Close()
	raw, err := o.dualReplay(ctx, script)
	if err != nil {
		return nil, err
	}
	m, err := tablecheck.Decode(raw)
	if err != nil || !IsAuthorizedAroBenchSHA256(m.Digest) || tablecheck.ValidateAroBenchMetrics(m) != nil {
		return nil, errTableMismatch
	}
	canonical, err := novelty.Canonical(m)
	if err != nil || !bytes.Equal(canonical, raw) {
		return nil, errTableMismatch
	}
	return &m, nil
}

func replayPython(ctx context.Context, o ToolOptions, script []byte, optimized bool) ([]byte, error) {
	dir, err := os.MkdirTemp("", "ar-c0-oracle-")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(dir)
	name := admission.ScriptPath
	if o.aroSite != nil {
		name = AroBenchScript
	}
	if err := os.Mkdir(filepath.Join(dir, filepath.Dir(name)), 0700); err != nil {
		return nil, err
	}
	if err := os.WriteFile(filepath.Join(dir, name), script, 0600); err != nil {
		return nil, err
	}
	argv := []string{"python3", "-B"}
	if optimized {
		argv = append(argv, "-O")
	}
	argv = append(argv, name, "--emit-table-metrics", "table_metrics.json")
	out, err := o.isolated(ctx, dir, []string{name}, argv...)
	if err != nil {
		return nil, err
	}
	if out.ExitCode != 0 {
		return nil, errTableMismatch
	}
	b, err := scratchRead(dir, "table_metrics.json", maxPaperSource)
	if err != nil {
		return nil, errTableMismatch
	}
	return b, nil
}

func validateAuthority(c TableCheckV2) bool {
	switch c.Authority {
	case BuiltinGo:
		return tablecheck.IsBuiltinProducer(c.Producer) && c.ProducerScript == "" && c.ScriptSHA256 == ""
	case Stage3FalsifyOracle:
		return validLabel(c.Producer) && !tablecheck.IsBuiltinProducer(c.Producer) && c.ProducerScript == admission.ScriptPath &&
			c.Producer != tablecheck.AroBenchProducer && c.Label != tablecheck.AroBenchLabel
	case AroBenchOracle:
		return c.Label == tablecheck.AroBenchLabel && c.Producer == tablecheck.AroBenchProducer && c.ProducerScript == AroBenchScript &&
			(c.ScriptSHA256 == "" || IsAuthorizedAroBenchSHA256(c.ScriptSHA256))
	}
	return false
}

// A build contains a single inventoried metrics document. All labels must
// refer to the same independently authorized computation of that document.
func (r *MechanicalResult) computeMetrics(ctx context.Context, root *os.Root, o MechanicalOptions) ([]byte, error) {
	checks := r.build.TableChecks
	if len(checks) == 0 {
		return novelty.Canonical(tablecheck.Metrics{Version: "ar.metrics.v1", Tables: []tablecheck.Table{}, Scalars: []tablecheck.Scalar{}})
	}
	first := checks[0]
	for _, c := range checks {
		if !validateAuthority(c) || c.Authority != first.Authority || c.Producer != first.Producer || c.MetricsPath != "" && c.MetricsPath != metricsFile {
			return nil, errUnauthorized
		}
	}
	if first.Authority == BuiltinGo {
		m, ok := tablecheck.BuiltinMetrics(first.Producer)
		if !ok {
			return nil, errUnauthorized
		}
		return novelty.Canonical(m)
	}
	if first.Authority == AroBenchOracle {
		if len(checks) != 1 {
			return nil, errUnauthorized
		}
		m, err := RunAroBench(ctx, o.Tools)
		if err != nil {
			return nil, err
		}
		checks[0].ScriptSHA256 = AroBenchScriptSHA256
		return novelty.Canonical(m)
	}
	script, err := r.authorizedScript(root, o.SweepPub)
	if err != nil {
		return nil, err
	}
	sha := sumBytes(script)
	for i, c := range checks {
		if c.ScriptSHA256 != "" && c.ScriptSHA256 != sha {
			return nil, errUnauthorized
		}
		checks[i].ScriptSHA256 = sha
	}
	return o.Tools.dualReplay(ctx, script)
}

func (o ToolOptions) dualReplay(ctx context.Context, script []byte) ([]byte, error) {
	if err := o.preflight("bwrap", "python3"); err != nil {
		return nil, err
	}
	normal, err := replayPython(ctx, o, script, false)
	if err != nil {
		return nil, err
	}
	optimized, err := replayPython(ctx, o, script, true)
	if err != nil {
		return nil, err
	}
	if !bytes.Equal(normal, optimized) {
		return nil, errTableMismatch
	}
	return normal, nil
}

func (r *MechanicalResult) tables(ctx context.Context, root *os.Root, o MechanicalOptions) error {
	raw, err := r.computeMetrics(ctx, root, o)
	if err != nil {
		return err
	}
	tex, err := readProofFile(root, texFile, maxPaperSource)
	if err != nil || sumBytes(tex) != r.build.PaperTeXSHA256 {
		return errors.New("paper changed during table verification")
	}
	labels, err := tablecheck.TableLabels(string(tex))
	if errors.Is(err, tablecheck.ErrUnsupportedTeX) {
		return err
	}
	checks := r.build.TableChecks
	if err != nil || len(labels) != len(checks) {
		return errTableMismatch
	}
	sha := sumBytes(raw)
	if len(checks) > 0 {
		m, err := tablecheck.Decode(raw)
		python := checks[0].Authority == Stage3FalsifyOracle || checks[0].Authority == AroBenchOracle
		if err != nil || m.Producer != checks[0].Producer || len(m.Tables) != len(labels) || python && m.Digest != checks[0].ScriptSHA256 {
			return errTableMismatch
		}
		byLabel := map[string]bool{}
		for _, table := range m.Tables {
			byLabel[table.Label] = true
		}
		for _, label := range labels {
			if !byLabel[label] {
				return errTableMismatch
			}
		}
		for i, c := range checks {
			if !byLabel[c.Label] || c.MetricsSHA256 != "" && c.MetricsSHA256 != sha {
				return errTableMismatch
			}
			delete(byLabel, c.Label)
			checks[i].MetricsSHA256, checks[i].MetricsPath = sha, metricsFile
			replay := TableReplayRecord{Authority: c.Authority, Producer: c.Producer, Label: c.Label, ScriptSHA256: c.ScriptSHA256, MetricsSHA256: sha}
			if python {
				replay.OptimizedMetricsSHA256 = sha
			}
			r.replays = append(r.replays, replay)
		}
		// Run checks every table and every scalar, not just the selected label.
		dir, err := os.MkdirTemp("", "ar-c0-check-")
		if err != nil {
			return err
		}
		defer os.RemoveAll(dir)
		paper, metrics := filepath.Join(dir, "paper.tex"), filepath.Join(dir, "table_metrics.json")
		if err := os.WriteFile(paper, tex, 0600); err != nil {
			return err
		}
		if err := os.WriteFile(metrics, raw, 0600); err != nil {
			return err
		}
		if err := tablecheck.Run(paper, checks[0].Producer, metrics, checks[0].Label); err != nil {
			return errTableMismatch
		}
	}
	r.build.TableMetricsSHA256 = sha
	return publishPaper(root, metricsFile, raw)
}

// RunMechanicalChecks performs one bounded attempt in Stage 6 order. Findings
// are returned in the receipt; an error instead means no attempt may be signed.
func RunMechanicalChecks(ctx context.Context, root *os.Root, o MechanicalOptions) (MechanicalResult, error) {
	var r MechanicalResult
	if err := o.Tools.preflight(pdfTools...); err != nil {
		return r, err
	}
	profile, err := r.initialize(root, o)
	if err != nil {
		return r, err
	}
	bib, err := VerifyBib(ctx, root, o.Bib)
	if err != nil {
		return r, err
	}
	if len(bib.Findings) > 0 {
		r.Attempt.Findings = append(r.Attempt.Findings, bib.Findings...)
		return r.finish()
	}
	if bib.PaperTeXSHA256 != r.build.PaperTeXSHA256 || bib.ReferencesBibSHA256 != r.build.ReferencesBibSHA256 || bib.SourceExtractsSHA256 != r.build.SourceExtractsSHA256 {
		return r, errors.New("bibliographic inputs changed")
	}
	if err := r.checkTrace(root, o.CitationsTraceSHA256, bib); err != nil {
		return r, err
	}
	if len(r.Attempt.Findings) != 0 {
		return r.finish()
	}
	bibRaw, err := novelty.Canonical(bib)
	if err != nil {
		return r, err
	}
	r.build.BibVerificationSHA256 = sumBytes(bibRaw)
	defense, err := readProofFile(root, defenseFile, maxPaperSource)
	if err != nil || sumBytes(defense) != r.build.DefenseRUSHA256 || ValidateDefenseRU(defense, profile.TargetDecl, profile.AuditReceiptSHA256) != nil {
		addFinding(&r.Attempt.Findings, C0DefenseInvalid, defenseFile, "invalid defense or proof binding", 0)
		return r.finish()
	}
	if err := r.tables(ctx, root, o); err != nil {
		switch {
		case errors.Is(err, tablecheck.ErrUnsupportedTeX):
			addFinding(&r.Attempt.Findings, C0LaTeXUnsupportedEnv, texFile, "unsupported environment or theorem wrapper", 0)
		case errors.Is(err, errUnauthorized):
			addFinding(&r.Attempt.Findings, C0TableUnauthorizedProducer, metricsFile, "unauthorized table oracle", 0)
		case errors.Is(err, errTableMismatch):
			addFinding(&r.Attempt.Findings, C0TableCheckFail, metricsFile, "table inventory, replay or value mismatch", 0)
		default:
			return r, err
		}
		return r.finish()
	}
	lint, err := LintPDF(ctx, root, r.build.FigureInputs, o.Tools)
	if err != nil {
		return r, err
	}
	if lint.PaperTeXSHA256 != r.build.PaperTeXSHA256 {
		return r, errors.New("manuscript changed before compile")
	}
	lintRaw, err := novelty.Canonical(lint)
	if err != nil {
		return r, err
	}
	r.build.PDFVisualLintSHA256 = sumBytes(lintRaw)
	r.build.PaperPDFSHA256 = lint.PaperPDFSHA256
	r.pages = lint.Pages
	r.Attempt.Findings = append(r.Attempt.Findings, lint.Findings...)
	return r.finish()
}

func verifyArtifact(root *os.Root, name, sha string) error {
	b, err := readProofFile(root, name, maxPDFSize)
	if err != nil || sumBytes(b) != sha {
		return fmt.Errorf("stale or missing Stage 6 binding: %s", name)
	}
	return nil
}

// SealBuildMeta is phase two, after the caller has signed the attempt and
// generated the immutable draft. Signing/verification of the v3 envelopes and
// archiving the full snapshot belong to the pipeline, not this package.
func SealBuildMeta(root *os.Root, r MechanicalResult, explorerDraftSHA256 string) (BuildMetaV2, Contour0Receipt, error) {
	var zero BuildMetaV2
	var receipt Contour0Receipt
	if root == nil || !r.CanSeal() || len(r.pages) == 0 || r.build.SchemaVersion != BuildMetaV2Schema {
		return zero, receipt, errors.New("unsealable mechanical attempt")
	}
	a, attemptSHA, err := readAttempt(root, r.Attempt.RunID, r.Attempt.Round, r.Attempt.Attempt)
	if err != nil {
		return zero, receipt, err
	}
	for _, attempt := range []Contour0AttemptReceipt{a, r.Attempt} {
		if digest, err := attemptDigest(attempt); err != nil || digest != r.attemptDigest {
			return zero, receipt, errors.New("attempt changed before sealing")
		}
	}
	if r.traceHash != "" {
		if err := verifyArtifact(root, citationTraceFile, r.traceHash); err != nil {
			return zero, receipt, err
		}
	}
	for name, digest := range a.InputSHA256 {
		if err := verifyArtifact(root, name, digest); err != nil {
			return zero, receipt, err
		}
	}
	build := r.build
	build.TableChecks = slices.Clone(build.TableChecks)
	build.FigureInputs = slices.Clone(build.FigureInputs)
	build.ExplorerDraftSHA256 = explorerDraftSHA256
	for name, digest := range map[string]string{draftFile: explorerDraftSHA256, pdfFile: build.PaperPDFSHA256, bibReportFile: build.BibVerificationSHA256, lintFile: build.PDFVisualLintSHA256, metricsFile: build.TableMetricsSHA256} {
		if err := verifyArtifact(root, name, digest); err != nil {
			return zero, receipt, err
		}
	}
	if err := verifyPages(root, r.pages); err != nil {
		return zero, receipt, err
	}
	b, err := novelty.Canonical(build)
	if err != nil {
		return zero, receipt, err
	}
	if err := publishPaper(root, buildFile, b); err != nil {
		return zero, receipt, err
	}
	receipt = Contour0Receipt{
		SchemaVersion: Contour0ReceiptSchema, RunID: a.RunID, Round: a.Round,
		BuildMetaSHA256: sumBytes(b), C0AttemptSHA256: attemptSHA, C0Status: a.Status,
		TableReplays: slices.Clone(r.replays), SecretRedactionChecked: true, Pages: slices.Clone(r.pages),
	}
	return build, receipt, nil
}
