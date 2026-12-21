package pipeline

import (
	"bytes"
	"encoding/base64"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/tablecheck"
	"autoresearcher/internal/v6/verifier"
)

// Build independent, fully signed histories, not partial mocks of checker
// methods. Mutations are applied BEFORE dependent digests and signatures unless
// the invariant being tested is precisely stale evidence or a forgery.
type roundCase struct {
	revise                                          int
	veto, archive                                   bool
	mechanical                                      paper.Contour0Code
	fatal, terminal, table, defect, preamble, extra string
	extracts, bibPrefix                             string
	changeStatement                                 func(*paper.StatementAudit)
	changeAStar                                     func(*paper.AStarAudit)
	changeEditor                                    func(*paper.EditorAudit)
}

type paperFixture struct {
	*runfixture.Run
	t                                                testing.TB
	profile                                          paper.ProofProfile
	mode                                             paper.ModeDecision
	n, decisions                                     int
	previousDecision, previousReceipt, authorization string
	priorDelta                                       []paper.RebuttalDeltaEntry
	prior                                            [4][]paper.PriorFindingResolution
}

type fixtureRound struct {
	*paperFixture
	roundCase
	last                         bool
	dir                          string
	sequence                     int
	checkpoint, receipt, attempt string
	bindings, reviewed           paper.ReviewBindingsV2
	reviews                      [4]string
	checks                       []paper.PageVisualCheck
	blocking                     [4][]paper.OverriddenFinding
	promoted                     map[string]string
	explorer                     string
}

const (
	v3Mode       = "06_paper/mode_decision.json"
	v3Profile    = "06_paper/proof_profile.json"
	v3Contour    = "06_paper/contour0_receipt.json"
	v3Draft      = "06_paper/explorer/draft.html"
	v3Metrics    = "06_paper/table_metrics.json"
	v3References = "06_paper/references.bib"
	v3Figure     = "06_paper/figure_inputs/diagram.pdf"
	v3Lint       = "06_paper/pdf_visual_lint.json"
	v3Bib        = "06_paper/bib_verification.json"
	v3Helper     = "04_proof/Solution/Helper.lean"
	v3Prefix     = "07_referee/rounds/r1/"
	v3Quote      = "Reflexivity holds for every natural number."
	v3OpenAI     = "gpt-6.3-astra-persistent"
	v3Anthropic  = "claude-opus-5-5-high"
)

func v3Bytes(t testing.TB, v any) []byte {
	t.Helper()
	raw, err := novelty.Canonical(v)
	must(t, err)
	return raw
}

func v3Sign(t testing.TB, f *runfixture.Run, domain novelty.V3Domain, v any) []byte {
	t.Helper()
	sig, err := novelty.SignV3(filepath.Dir(f.K.Config.PolicyPath), f.K.P, domain, v)
	must(t, err)
	return sig
}

func (f *paperFixture) put(name string, raw []byte) string {
	f.t.Helper()
	must(f.t, os.MkdirAll(filepath.Dir(f.Path(name)), 0700))
	f.Put(f.t, name, raw)
	return digest(raw)
}
func (f *paperFixture) json(name string, v any) string { return f.put(name, v3Bytes(f.t, v)) }
func (f *paperFixture) hash(name string) string        { return digest(load(f.t, f.Path(name))) }
func (f *paperFixture) sign(domain novelty.V3Domain, v any) []byte {
	return v3Sign(f.t, f.Run, domain, v)
}

func v3Fixture(t testing.TB, cases ...roundCase) *runfixture.Run {
	t.Helper()
	return newPaperFixture(t, cases[0].extracts).publish(cases...)
}

func newPaperFixture(t testing.TB, extracts string) *paperFixture {
	t.Helper()
	return paperFixtureForRun(t, sample(t), extracts)
}

func paperFixtureForRun(t testing.TB, r *runfixture.Run, extracts string) *paperFixture {
	t.Helper()
	f := &paperFixture{Run: r, t: t}
	// A second verified module contains a private helper. Only the *target*
	// may also appear by its unqualified alias in the claim map.
	helper := []byte("namespace Solution.Helper\nprivate lemma aux : True := by trivial\nend Solution.Helper\n")
	rec := verified(f.Run)
	rec.SolutionFiles = append(rec.SolutionFiles, verifier.FileDigest{Path: "Solution/Helper.lean", SHA256: digest(helper), LOC: 3})
	sealFixture(t, f.Run, rec, map[string][]byte{"Solution/Main.lean": []byte(solution), "Solution/Helper.lean": helper}, "", true)
	root, err := openDir(f.Dir)
	must(t, err)
	f.profile, err = paper.AnalyzeProof(root, rec)
	root.Close()
	must(t, err)
	f.mode = paper.ModeDecision{SchemaVersion: paper.ModeDecisionSchema, VenueProfile: "formal-math", ProofProfileSHA256: f.json(v3Profile, f.profile),
		Family: "openai", Model: v3OpenAI, SessionID: "router", Mode: paper.FullProof, Rationale: "The proof is short and informative.", ProofAllocation: paper.ProofAllocation{MainText: []string{rec.ResolvedProofDecl}}}
	if extracts == "" {
		extracts = fmt.Sprintf("canonical_id: doi:10.1234/one\nsource_pdf_sha256: %s\nverified_pages: [3, 4]\n%s\n\n- DOI `10.1234/two`. Physical pp. 8–10, SHA-256 `%s`. Other evidence.\n", digest([]byte("one")), v3Quote, digest([]byte("two")))
	}
	f.put(admission.ExtractsPath, []byte(extracts))
	admit(t, f.Run)
	return f
}

func (f *paperFixture) publish(cases ...roundCase) *runfixture.Run {
	for i, tc := range cases {
		f.n = i + 1
		q := &fixtureRound{paperFixture: f, roundCase: tc, last: i == len(cases)-1, dir: roundDir(f.n)}
		q.build()
		q.publishRound()
	}
	return f.Run
}

func (q *fixtureRound) defense() []byte {
	var b strings.Builder
	for i := 1; i <= 6; i++ {
		fmt.Fprintf(&b, "## %d. Раздел защиты\n%s\n", i, strings.Repeat("Утверждение относится ко всем натуральным числам, включая нуль. ", 3))
		if i == 2 {
			fmt.Fprintf(&b, "Цель `%s`, проверка %s.\n", q.P.TargetDecl, q.profile.AuditReceiptSHA256[:12])
		}
	}
	b.WriteString("Вопрос 1: Как? Ответ: Рефлексивностью.\nВопрос 2: Где? Ответ: В ядре.\nВопрос 3: Для кого? Ответ: Для всех.\n")
	return []byte(b.String())
}

func (q *fixtureRound) explorerPage(statement string) []byte {
	status := "pending_pc"
	if statement != "" {
		status = "audited"
	}
	return []byte(fmt.Sprintf(`<script>const data = {"challenge_sha256":%q,"audit_receipt_sha256":%q,"audit_status":%q,"statement_audit_sha256":%q};</script>`, q.P.ChallengeSHA256, q.profile.AuditReceiptSHA256, status, statement))
}

func aroRun(t testing.TB, id string) *runfixture.Run {
	t.Helper()
	r := sample(t)
	r.P.Track, r.P.DomainProfile = "track4", "optimization"
	r.P.RunID, r.P.ProblemID = id, "btn-aro2-ellipsoidal-aarc"
	r.Rebind(t)
	return r
}

// Frozen host results let offline L1 replace only the Python process boundary.
func aroTable() (string, tablecheck.Metrics) {
	tab := tablecheck.Table{Label: "tab:aro-bench", Skip: []string{}}
	headers := []string{"Instance", "T", "Gamma", "Static RO", "ADR", "K-Adapt", "C&CG", "OU-ARO"}
	for i, name := range headers {
		tab.Headers = append(tab.Headers, tablecheck.Header{Col: i + 1, Contains: name})
	}
	var tex strings.Builder
	tex.WriteString(`\begin{table}\label{tab:aro-bench}\begin{tabular}{lrrrrrrr}
Instance & T & Gamma & Static RO & ADR & K-Adapt & C\&CG & OU-ARO \\
`)
	for i, row := range [][7]float64{
		{2, 1, 110, 92, 97, 92, 92},
		{2, 1.5, 100, 84, 91, 84, 84},
		{3, 1.5, 179.5, 128.6944, 146, 123, 125},
		{3, 2, 231, 165, 193, 161, 161},
		{4, 1.5, 246.5, 180.3871, 208.5, 179, 179},
		{4, 2, 307, 189.3929, 243, 185.1429, 185.1429},
	} {
		key := fmt.Sprintf("I%d", i+1)
		tex.WriteString(key)
		for j, cost := range row {
			value := fmt.Sprintf("%.4f", cost)
			fmt.Fprintf(&tex, " & %s", value)
			tab.Cells = append(tab.Cells, tablecheck.Cell{Row: key, Col: j + 2, Expected: value, Rule: tablecheck.Rule{Mode: "abs", Abs: "0.0005"}})
		}
		tex.WriteString(` \\` + "\n")
	}
	tex.WriteString(`\end{tabular}\end{table}`)
	return tex.String(), tablecheck.Metrics{Version: "ar.metrics.v1", Producer: "aro-bench", Digest: paper.AroBenchScriptSHA256, Tables: []tablecheck.Table{tab}, Scalars: []tablecheck.Scalar{}}
}

func (q *fixtureRound) tables() (string, []paper.TableCheckV2, []paper.TableReplayRecord) {
	if q.table == "" {
		q.json(v3Metrics, tablecheck.Metrics{Version: "ar.metrics.v1"})
		return "", nil, nil
	}
	var text string
	c := paper.TableCheckV2{MetricsPath: v3Metrics}
	if q.table == "aro" {
		var m tablecheck.Metrics
		text, m = aroTable()
		c.Authority, c.Producer, c.Label = paper.AroBenchOracle, m.Producer, m.Tables[0].Label
		if q.defect == "aro-rehash" {
			// Rehash metrics, build, receipt and all dependent PC signatures together.
			m.Digest = digest([]byte("not a released script"))
		}
		c.ProducerScript, c.ScriptSHA256 = paper.AroBenchScript, m.Digest
		c.MetricsSHA256 = q.json(v3Metrics, m)
	} else if q.table == "star" {
		text = string(load(q.t, "../tablecheck/testdata/star_convex_p3.tex"))
		c.Authority, c.Producer, c.Label = paper.BuiltinGo, "star-convex", "tab:pep"
		c.MetricsSHA256 = q.json(v3Metrics, tablecheck.StarConvex())
		if q.defect == "table-value" {
			text = strings.Replace(text, "3.74", "3.75", 1)
		}
	} else {
		_, suffix, _ := strings.Cut(paperTeX, "\n\\begin{table}")
		text = "\\begin{table}" + suffix
		c.Authority, c.Producer, c.Label = paper.Stage3FalsifyOracle, "grid", "tab:points"
		c.ProducerScript, c.ScriptSHA256 = admission.ScriptPath, q.hash(admission.ScriptPath)
		if q.defect == "drafter-script" {
			c.ProducerScript = "06_paper/build_tables.py"
			c.ScriptSHA256 = q.put(c.ProducerScript, []byte("# unauthenticated producer\n"))
		}
		if q.defect == "unregistered" {
			c.Authority = paper.BuiltinGo
			c.ScriptSHA256 = ""
			c.ProducerScript = ""
		}
		cell := tablecheck.Cell{Row: "1", Col: 2, Expected: "10", Rule: tablecheck.Rule{Mode: "exact_int"}}
		m := tablecheck.Metrics{Version: "ar.metrics.v1", Producer: "grid", Digest: c.ScriptSHA256, Tables: []tablecheck.Table{{Label: c.Label, Cells: []tablecheck.Cell{cell}}}}
		c.MetricsSHA256 = q.json(v3Metrics, m)
	}
	replay := paper.TableReplayRecord{Authority: c.Authority, Producer: c.Producer, Label: c.Label, ScriptSHA256: c.ScriptSHA256, MetricsSHA256: c.MetricsSHA256}
	if (c.Authority == paper.Stage3FalsifyOracle || c.Authority == paper.AroBenchOracle) && q.defect != "missing-optimized" {
		replay.OptimizedMetricsSHA256 = c.MetricsSHA256
	}
	if q.defect == "optimized" {
		replay.OptimizedMetricsSHA256 = digest([]byte("different"))
	}
	return text, []paper.TableCheckV2{c}, []paper.TableReplayRecord{replay}
}

func (q *fixtureRound) build() {
	t := q.t
	if q.defect == "router-prover" {
		q.mode.Family, q.mode.Model = q.P.ProverFamily, q.P.ProverModel
	}
	m := paper.ModeDecisionEnvelope{Decision: q.mode, Signature: q.sign(novelty.V3ModeDecision, q.mode)}
	if q.defect == "router-signature" {
		m.Signature[0] ^= 1
	}
	q.json(v3Mode, m)
	table, checks, replays := q.tables()
	graphic := "figure_inputs/diagram.pdf"
	if q.defect == "raster-tex" {
		graphic = "diagram.PNG"
	}
	tex := fmt.Sprintf(`\documentclass{article}
%s
\begin{document}
\begin{theorem}\label{thm:main}Every natural number equals itself.\end{theorem}
Reflexivity is universal~\cite{one,two}.
\includegraphics{%s}
%s
%s
Revision %d.
\end{document}
`, q.preamble, graphic, q.extra, table, q.n)
	q.put(texPath, []byte(tex))
	q.put(pdfPath, []byte("%PDF-1.7\n"+strings.Repeat("x", 1100)+fmt.Sprint(q.n)+"\n%%EOF\n"))
	q.put(v3Figure, []byte("%PDF-1.4\nvector\n%%EOF\n"))
	q.put(v3References, []byte(q.bibPrefix+"@article{one,title={Reflexivity},doi={10.1234/one}}\n@article{two,title={Other evidence},doi={10.1234/two}}\n"))
	claims := []Claim{{PaperClaimID: "main", TeXLabel: "thm:main", LeanDecl: q.P.TargetDecl, AuditReceiptSHA256: q.profile.AuditReceiptSHA256}}
	if q.extra != "" && strings.Contains(q.extra, `\label{aux}`) {
		name := "Solution.Helper.aux"
		if q.defect == "unqualified-helper" {
			name = "aux"
		}
		claims = append(claims, Claim{PaperClaimID: "helper", TeXLabel: "aux", LeanDecl: name, AuditReceiptSHA256: q.profile.AuditReceiptSHA256})
	}
	q.json(claimsPath, ClaimMap{SchemaVersion: "ar.claim_map.v1", Claims: claims})
	q.put(v3Draft, q.explorerPage(""))
	q.put(defensePath, q.defense())
	if q.defect == "defense" {
		q.put(defensePath, []byte("## 1. Задача\n"))
	}
	lint := paper.PDFVisualLint{SchemaVersion: paper.PDFVisualLintSchema, PaperTeXSHA256: q.hash(texPath), PaperPDFSHA256: q.hash(pdfPath), PageCount: 2}
	for i := 1; i <= 2; i++ {
		path := fmt.Sprintf("06_paper/pages/page-%02d.png", i)
		h := q.put(path, []byte(fmt.Sprintf("\x89PNG\r\n\x1a\n-page-%d-%d", q.n, i)))
		lint.Pages = append(lint.Pages, paper.PageRender{Page: i, Path: path, SHA256: h})
		q.checks = append(q.checks, paper.PageVisualCheck{Page: i, PageSHA256: h, Verdict: "PASS", Detail: "Vector labels and text are legible."})
	}
	if q.defect == "raster-pdf" {
		lint.RasterImageCount = 1
	}
	if q.defect == "overlap" {
		lint.TextOverlapCount = 1
	}
	if q.mechanical != "" {
		finding := paper.Contour0Finding{FindingID: strings.ReplaceAll(string(q.mechanical), "_", "-") + "-1", Code: q.mechanical, Severity: "FATAL", Location: "p1", Detail: "Horizontal line"}
		switch q.mechanical {
		case paper.C0ChkTeXWarn:
			lint.ChkTeXWarningCount = 1
		case paper.C0LaTeXOverfullMicro:
			finding.OverfullPt = 3.0
			switch q.defect {
			case "micro-too-wide":
				finding.OverfullPt = 3.01
			case "micro-vbox-detail":
				finding.Detail = `Overfull \vbox`
			case "micro-vbox-location":
				finding.Location = "p1 VBox"
			}
		case paper.C0LaTeXOverfullMajor:
			finding.OverfullPt = 3.5
		}
		lint.Findings = []paper.Contour0Finding{finding}
		q.blocking[0] = []paper.OverriddenFinding{{Contour: 0, FindingID: finding.FindingID, FindingCode: string(finding.Code), FindingSHA256: digest(v3Bytes(t, finding))}}
	}
	q.json(v3Lint, lint)
	if q.n > 1 {
		q.delta()
	}
	q.seal(lint, checks, replays)
	q.reviewed = q.bindings
	// Preserve the actual earlier bindings while independently re-sealing
	// the changed Stage 6 and snapshot. No stale input SHA masks a PC defect.
	if q.defect == "stale-defense" || q.defect == "stale-source" {
		path := defensePath
		if q.defect == "stale-source" {
			path = admission.ExtractsPath
		}
		q.put(path, append(load(t, q.Path(path)), []byte("\nUpdated prose.\n")...))
		q.seal(lint, checks, replays)
	}
	for _, path := range []string{texPath, pdfPath, v3References, claimsPath, v3Metrics, v3Bib, v3Lint, v3Profile, v3Mode, defensePath, admission.ExtractsPath, v3Draft, buildPath, v3Contour, v3Figure, lint.Pages[0].Path, lint.Pages[1].Path} {
		name := strings.TrimPrefix(path, "06_paper/")
		if path == defensePath || path == admission.ExtractsPath {
			name = filepath.Base(path)
		}
		q.put(q.dir+"snapshot/"+name, load(t, q.Path(path)))
	}
}

func (q *fixtureRound) bibliography() paper.BibVerification {
	b := paper.BibVerification{SchemaVersion: paper.BibVerificationSchema, PaperTeXSHA256: q.hash(texPath), ReferencesBibSHA256: q.hash(v3References), SourceExtractsSHA256: q.hash(admission.ExtractsPath), Entries: map[string]paper.BibEntryResult{}}
	for i, key := range []string{"one", "two"} {
		binding := paper.ExtractSourceBinding{CanonicalID: "doi:10.1234/" + key, SourcePDFSHA256: digest([]byte(key)), VerifiedPages: []int{3, 4}}
		if i == 1 {
			binding.VerifiedPages = []int{8, 9, 10}
		}
		e := paper.BibEntryResult{BibKey: key, CanonicalID: binding.CanonicalID, Registry: "crossref", Title: []string{"Reflexivity", "Other evidence"}[i], Authors: []string{"Smith"}, Year: 2020, Abstract: "Other evidence.", TitleJaccard: 1, Verified: true, ExtractSourceBinding: binding}
		if i == 0 {
			switch q.defect {
			case "phantom":
				e.Verified = false
			case "secret":
				e.Abstract = "https://example.org/?api_key=fixture"
			case "encoded-secret":
				e.Abstract = "api%5Fkey%3Dfixture"
			case "base64-secret":
				e.Abstract = base64.StdEncoding.EncodeToString([]byte("authorization: Bearer fixture"))
			case "false-binding":
				e.ExtractSourceBinding.VerifiedPages = []int{3, 4, 9}
			}
		}
		b.Entries[key] = e
		line := 5 + strings.Count(q.preamble, "\n")
		b.Occurrences = append(b.Occurrences, paper.CitationOccurrence{OccurrenceID: fmt.Sprintf("CITE-%s-L%d-%d", key, line, i+1), BibKey: key, TeXLine: line, ContextSnippet: `Reflexivity is universal~\cite{one,two}.`})
	}
	return b
}

func (q *fixtureRound) seal(lint paper.PDFVisualLint, checks []paper.TableCheckV2, replays []paper.TableReplayRecord) {
	meta := paper.BuildMetaV2{SchemaVersion: paper.BuildMetaV2Schema, VenueProfile: q.mode.VenueProfile, PaperTeXSHA256: q.hash(texPath), ReferencesBibSHA256: q.hash(v3References), PaperPDFSHA256: q.hash(pdfPath), ClaimMapSHA256: q.hash(claimsPath), TableMetricsSHA256: q.hash(v3Metrics), DefenseRUSHA256: q.hash(defensePath), SourceExtractsSHA256: q.hash(admission.ExtractsPath), ProofProfileSHA256: q.hash(v3Profile), ModeDecisionSHA256: q.hash(v3Mode), BibVerificationSHA256: q.json(v3Bib, q.bibliography()), PDFVisualLintSHA256: q.hash(v3Lint), ExplorerDraftSHA256: q.hash(v3Draft), FigureInputs: []paper.FigureInput{{Path: v3Figure, SHA256: q.hash(v3Figure)}}, TableChecks: checks}
	inputs := map[string]string{}
	for _, name := range []string{auditPath, texPath, admission.ExtractsPath, claimsPath, v3Mode, v3Profile, v3References, defensePath, v3Figure} {
		inputs[name] = q.hash(name)
	}
	if len(checks) > 0 && checks[0].Authority == paper.Stage3FalsifyOracle {
		for _, name := range []string{admission.ReceiptPath, admission.ProblemPath, admission.ChallengePath, admission.ScriptPath} {
			inputs[name] = q.hash(name)
		}
	}
	status, count := "PASS", 1
	if q.mechanical != "" {
		status, count = "WAIVABLE_FATAL", 3
	}
	q.attempt = ""
	for i := 1; i <= count; i++ {
		a := paper.Contour0AttemptReceipt{SchemaVersion: paper.Contour0AttemptSchema, RunID: q.P.RunID, Round: q.n, Attempt: i, PrevAttemptSHA256: q.attempt, InputSHA256: inputs, Status: status, Findings: lint.Findings}
		if q.defect == "attempt-chain" && i == 2 {
			a.PrevAttemptSHA256 = ""
		}
		a.Signature = q.sign(novelty.V3Contour0Receipt, a)
		q.attempt = q.json(fmt.Sprintf("%sc0_attempt_%d.json", q.dir, i), a)
	}
	c := paper.Contour0Receipt{SchemaVersion: paper.Contour0ReceiptSchema, RunID: q.P.RunID, Round: q.n, BuildMetaSHA256: q.json(buildPath, meta), C0AttemptSHA256: q.attempt, C0Status: status, TableReplays: replays, SecretRedactionChecked: q.defect != "no-redaction", Pages: lint.Pages}
	env := paper.Contour0Envelope{Receipt: c, Signature: q.sign(novelty.V3Contour0Receipt, c)}
	if q.defect == "bad-seal" {
		env.Signature[0] ^= 1
	}
	q.bindings = paper.ReviewBindingsV2{RunID: q.P.RunID, Round: q.n, VenueProfile: meta.VenueProfile, AuditReceiptSHA256: q.hash(auditPath), ChallengeSHA256: q.P.ChallengeSHA256, PaperTeXSHA256: q.hash(texPath), ReferencesBibSHA256: q.hash(v3References), PaperPDFSHA256: q.hash(pdfPath), ClaimMapSHA256: q.hash(claimsPath), TableMetricsSHA256: q.hash(v3Metrics), DefenseRUSHA256: q.hash(defensePath), SourceExtractsSHA256: q.hash(admission.ExtractsPath), ProofProfileSHA256: q.hash(v3Profile), ModeDecisionSHA256: q.hash(v3Mode), BibVerificationSHA256: q.hash(v3Bib), PDFVisualLintSHA256: q.hash(v3Lint), ExplorerDraftSHA256: q.hash(v3Draft), BuildMetaSHA256: q.hash(buildPath), Contour0ReceiptSHA256: q.json(v3Contour, env), PriorRoundReceiptSHA256: q.previousReceipt}
	if q.n > 1 {
		q.bindings.PriorRebuttalDeltaSHA256 = q.hash(roundDir(q.n-1) + "rebuttal_delta.json")
	}
}

func (q *fixtureRound) delta() {
	dir := roundDir(q.n - 1)
	before, after := load(q.t, q.Path(dir+"snapshot/paper.tex")), load(q.t, q.Path(texPath))
	diff, err := texDiffSHA256(q.n-1, before, after)
	must(q.t, err)
	if q.defect == "tex-diff" {
		diff = digest([]byte("unrelated"))
	}
	d := paper.RebuttalDelta{SchemaVersion: paper.RebuttalDeltaSchema, RunID: q.P.RunID, PriorRound: q.n - 1, Round: q.n, PriorRoundReceiptSHA256: q.previousReceipt, PriorPaperTeXSHA256: digest(before), PaperTeXSHA256: digest(after), TeXDiffSHA256: diff, ReportSHA256: q.put(dir+"rebuttal_delta.md", []byte("The revised statement and layout address the review.")), Entries: q.priorDelta}
	if q.defect == "omitted-delta" {
		d.Entries = d.Entries[1:]
	}
	q.json(dir+"rebuttal_delta.json", d)
	q.priorDelta = nil
}

func (q *fixtureRound) issue(c int, id, code string, value any) {
	h := digest(v3Bytes(q.t, value))
	q.blocking[c] = append(q.blocking[c], paper.OverriddenFinding{Contour: c, FindingID: id, FindingCode: code, FindingSHA256: h})
	q.prior[c] = append(q.prior[c], paper.PriorFindingResolution{PriorRound: q.n, FindingID: id, FindingSHA256: h, Status: paper.Closed, Rationale: "Rechecked the revised section."})
	q.priorDelta = append(q.priorDelta, paper.RebuttalDeltaEntry{Contour: c, FindingID: id, FindingSHA256: h, Response: "Replaced the disputed passage.", Location: "p1"})
}

func (q *fixtureRound) statements() (paper.StatementAudit, string) {
	entry := paper.StatementAuditEntry{FindingID: "C1-STMT-thm:main", TeXLabel: "thm:main", LeanDecl: q.profile.ResolvedProofDecl, LeanFile: mainPath, LeanLineStart: 3, LeanLineEnd: 3, HypothesesMatch: true, QuantifiersMatch: true, ConstantsMatch: true, VacuousnessCheck: "non_vacuous", VacuousnessWitness: fmt.Sprintf("Take n=%d.", q.n), Verdict: "PASS"}
	a := paper.StatementAudit{SchemaVersion: paper.StatementAuditSchema, Entries: []paper.StatementAuditEntry{entry}, Verdict: "APPROVE", PriorFindingResolutions: q.prior[1]}
	q.prior[1] = nil
	if strings.Contains(q.extra, `\label{aux}`) {
		aux := entry
		aux.FindingID, aux.TeXLabel, aux.LeanDecl, aux.LeanFile, aux.LeanLineStart, aux.LeanLineEnd = "C1-STMT-aux", "aux", "Solution.Helper.aux", v3Helper, 2, 2
		a.Entries = append(a.Entries, aux)
	}
	for i, o := range q.bibliography().Occurrences {
		c := paper.CitationOccurrenceAudit{FindingID: "C1-CITE-" + o.OccurrenceID, OccurrenceID: o.OccurrenceID, BibKey: o.BibKey, TeXLine: o.TeXLine, ClaimedFact: "Every natural number equals itself.", EvidenceQuote: v3Quote, CitationRole: "mathematical_claim", SourcePDFSHA256: digest([]byte("one")), PhysicalPage: 3, SemanticStatus: "verified"}
		if i == 1 {
			c.CitationRole = "bibliographic_mention"
			c.ClaimedFact = "A second reference exists."
			c.EvidenceQuote = "Other evidence"
			c.PhysicalPage = 0
			c.SourcePDFSHA256 = ""
		}
		a.CitationSemantics = append(a.CitationSemantics, c)
	}
	if q.revise == 1 {
		a.Verdict = "REVISE"
		a.Entries[0].Severity = "FATAL"
		a.Entries[0].Verdict = "FAIL"
		a.Entries[0].HypothesesMatch = false
		q.issue(1, entry.FindingID, "statement", a.Entries[0])
	}
	if q.changeStatement != nil {
		q.changeStatement(&a)
	}
	return a, a.Verdict
}

func (q *fixtureRound) star() (paper.AStarAudit, string) {
	a := paper.AStarAudit{SchemaVersion: paper.AStarAuditSchema, Verdict: paper.ReadyForArXiv, PageVisualChecks: append([]paper.PageVisualCheck{}, q.checks...), PriorFindingResolutions: q.prior[2]}
	q.prior[2] = nil
	if q.revise == 2 || q.fatal != "" {
		f := paper.AStarFinding{FindingID: "C2-1", Category: "novelty", Severity: "MAJOR", Location: "p1", Detail: "Explain the comparison."}
		a.Verdict = "REVISE"
		if q.fatal != "" {
			a.Verdict = "FATAL_REJECT"
			f.Category, f.Severity = q.fatal, "FATAL"
		}
		a.Findings = []paper.AStarFinding{f}
		q.issue(2, f.FindingID, f.Category, f)
	}
	if q.archive {
		a.Verdict = paper.ArchiveOnly
		a.SignificanceBelowVenueBar = true
	}
	if q.changeAStar != nil {
		q.changeAStar(&a)
	}
	return a, a.Verdict
}

func (q *fixtureRound) editorAudit() (paper.EditorAudit, string) {
	a := paper.EditorAudit{SchemaVersion: paper.EditorAuditSchema, Verdict: "APPROVE", PageVisualChecks: append([]paper.PageVisualCheck{}, q.checks...), PriorFindingResolutions: q.prior[3]}
	q.prior[3] = nil
	if q.revise == 3 || q.veto {
		f := paper.EditorFinding{FindingID: "C3-1", Severity: "MAJOR", Location: "p2", Detail: "Move the full proof to the appendix."}
		a.Findings = []paper.EditorFinding{f}
		a.Verdict = "REVISE"
		q.issue(3, f.FindingID, "editorial", f)
		if q.veto {
			a.Verdict = "DOWNGRADE_MODE"
			a.DowngradeTo = paper.SketchPlusAppendix
			if q.mode.DowngradeCount > 0 {
				a.DowngradeTo = paper.ShortBlueprint
			}
		}
	}
	if q.changeEditor != nil {
		q.changeEditor(&a)
	}
	return a, a.Verdict
}

func (q *fixtureRound) review(c int) {
	var body any
	var verdict string
	family, model := "openai", v3OpenAI
	switch c {
	case 1:
		body, verdict = q.statements()
	case 2:
		body, verdict = q.star()
		family, model = "anthropic", v3Anthropic
	case 3:
		body, verdict = q.editorAudit()
	}
	if q.defect == fmt.Sprintf("prover-%d", c) {
		family, model = q.P.ProverFamily, q.P.ProverModel
	}
	if c == 2 && q.defect == "same-family" {
		family, model = "openai", v3OpenAI
	}
	spec := contours[c]
	report := []byte(fmt.Sprintf("Scientific report, round %d, contour %d.\n", q.n, c))
	env := paper.PCReviewEnvelope{SchemaVersion: paper.PCReviewSchema, Role: spec.role, Round: q.n, Family: family, Model: model, SessionID: fmt.Sprintf("r%dc%d", q.n, c), Bindings: q.reviewed, Verdict: verdict, ReportSHA256: q.put(q.dir+spec.report, report), StructuredOutputSHA256: q.json(q.dir+spec.structured, body), StructuredOutputSchema: spec.schema}
	if c == 2 && q.defect == "same-session" {
		env.SessionID = fmt.Sprintf("r%dc1", q.n)
	}
	if c == 1 && q.defect == "router-session" {
		env.SessionID = "router"
	}
	if c == 1 && q.defect == "old-session" {
		env.SessionID = "r1c1"
	}
	if c == 1 && q.defect == "other-model" {
		env.Model = v3Anthropic
	}
	env.Signature = q.sign(novelty.V3PCReview, env)
	if c == 1 && q.defect == "unkeyed-rehash" {
		env.ReportSHA256 = q.put(q.dir+spec.report, []byte("Replacement report."))
		env.StructuredOutputSHA256 = q.put(q.dir+spec.structured, append(v3Bytes(q.t, body), '\n'))
	}
	q.reviews[c] = q.json(q.dir+spec.review, env)
}

var executionOrder = []int{0, 1, 2, 3}

func (q *fixtureRound) step(c int, event, waiver string) {
	q.sequence++
	cp := paper.RoundCheckpoint{SchemaVersion: paper.RoundCheckpointSchema, RunID: q.P.RunID, Round: q.n, Sequence: q.sequence, Event: event, ExecutedContours: executionOrder[:c+1], UnexecutedContours: executionOrder[c+1:], PrevCheckpointSHA256: q.checkpoint, BuildMetaSHA256: q.bindings.BuildMetaSHA256, C0AttemptSHA256: q.attempt, Contour0ReceiptSHA256: q.bindings.Contour0ReceiptSHA256, ReviewSHA256: q.reviews[c], AuthorizingWaiverSHA256: waiver}
	if q.defect == "checkpoint-link" && c == 1 {
		cp.PrevCheckpointSHA256 = ""
	}
	if q.defect == "checkpoint-skip" && c == 2 {
		cp.ExecutedContours = []int{0, 2}
	}
	if q.defect == "checkpoint-waiver" && waiver != "" {
		cp.AuthorizingWaiverSHA256 = ""
	}
	cp.Signature = q.sign(novelty.V3RoundCheckpoint, cp)
	q.checkpoint = q.json(fmt.Sprintf("%scheckpoint_%02d.json", q.dir, q.sequence), cp)
}

func (q *fixtureRound) close(c int, action string) {
	r := paper.RoundReceipt{SchemaVersion: paper.RoundReceiptSchema, RunID: q.P.RunID, Round: q.n, PrevRoundReceiptSHA256: q.previousReceipt, CheckpointSHA256: q.checkpoint, BuildMetaSHA256: q.bindings.BuildMetaSHA256, ExecutedContours: executionOrder[:c+1], UnexecutedContours: executionOrder[c+1:], DowngradeAppliedInRound: action == "downgrade_redraft", NextAction: action}
	if q.defect == "round-link" {
		r.PrevRoundReceiptSHA256 = ""
	}
	r.Signature = q.sign(novelty.V3RoundReceipt, r)
	q.receipt = q.json(q.dir+"round_receipt.json", r)
	q.previousReceipt = q.receipt
}

func (q *fixtureRound) decision(c int, outcome string) {
	q.decisions++
	d := paper.PCDecision{SchemaVersion: paper.PCDecisionSchema, RunID: q.P.RunID, Sequence: q.decisions, Round: q.n, Outcome: outcome, RejectedAtContour: -1, ExecutedContours: executionOrder[:c+1], UnexecutedContours: executionOrder[c+1:], PrevDecisionSHA256: q.previousDecision, AuthorizingWaiverSHA256: q.authorization, CheckpointSHA256: q.checkpoint, RoundReceiptSHA256: q.receipt, BuildMetaSHA256: q.bindings.BuildMetaSHA256, ExplorerHTMLSHA256: q.explorer, PromotedSHA256: q.promoted}
	if outcome == "FATAL_REJECT" {
		d.RejectedAtContour = c
		d.Waivable = true
	}
	switch q.defect {
	case "premature-explorer":
		d.ExplorerHTMLSHA256 = digest(q.explorerPage(q.hash(q.dir + "statement_audit.json")))
	case "premature-inventory":
		d.PromotedSHA256 = map[string]string{"statement_audit.json": q.hash(q.dir + "statement_audit.json")}
	case "missing-inventory":
		d.PromotedSHA256 = nil
	case "missing-explorer-hash":
		d.ExplorerHTMLSHA256 = ""
	}
	if q.defect == "decision-link" && q.decisions == 2 {
		d.PrevDecisionSHA256 = ""
	}
	if q.defect == "decision-waiver" && q.decisions == 2 {
		d.AuthorizingWaiverSHA256 = ""
	}
	d.Signature = q.sign(novelty.V3PCDecision, d)
	q.previousDecision = q.json(fmt.Sprintf("07_referee/decisions/d%02d.json", q.decisions), d)
	q.json(decisionPath, d)
	q.authorization = ""
}

func (q *fixtureRound) waiver(c int, outcome string) string {
	target, path := q.previousDecision, ownerOverridePath
	if outcome == paper.AdvanceToPC {
		target, path = q.attempt, q.dir+"c0_waiver.json"
	}
	if outcome == paper.AdvanceToContour3 {
		target, path = q.reviews[2], q.dir+"c2_waiver.json"
	}
	o := paper.OwnerOverride{SchemaVersion: paper.OwnerOverrideSchema, RunID: q.P.RunID, Round: q.n, TargetArtifactSHA256: target, AuditReceiptSHA256: q.bindings.AuditReceiptSHA256, BuildMetaSHA256: q.bindings.BuildMetaSHA256, PaperTeXSHA256: q.bindings.PaperTeXSHA256, PaperPDFSHA256: q.bindings.PaperPDFSHA256, OverriddenFindings: q.blocking[c], TargetOutcome: outcome, Rationale: "This specific dispute concerns only exposition.", SignedAtUTC: "2026-12-17T23:45:00Z"}
	switch q.defect {
	case "wrong-target":
		o.TargetArtifactSHA256 = q.bindings.BuildMetaSHA256
	case "waiver-skip":
		o.TargetOutcome = paper.ReadyForArXiv
	case "cross-round":
		o.Round--
	case "reassigned":
		o.OverriddenFindings[0].FindingSHA256 = digest([]byte("different"))
	case "omitted-override":
		o.OverriddenFindings = nil
	case "wrong-build":
		o.BuildMetaSHA256 = q.bindings.PaperPDFSHA256
	case "short-rationale":
		o.Rationale = "OK"
	}
	env := paper.OwnerOverrideEnvelope{Override: o, OwnerSignature: q.sign(novelty.V3OwnerPaperOverride, o)}
	if q.defect == "forged-owner" {
		env.OwnerSignature[0] ^= 1
	}
	return q.json(path, env)
}

func (q *fixtureRound) promote(c int) {
	q.promoted = map[string]string{}
	for _, spec := range contours[1 : c+1] {
		for _, name := range []string{spec.review, spec.report, spec.structured} {
			q.promoted[name] = q.put(refDir+name, load(q.t, q.Path(q.dir+name)))
		}
	}
	audit := q.promoted["statement_audit.json"]
	if q.defect == "stale-explorer" {
		audit = digest([]byte("prior audit"))
	}
	q.explorer = q.put(htmlPath, q.explorerPage(audit))
}

func (q *fixtureRound) pause(c int) {
	q.step(c, fmt.Sprintf("c%d_waivable_pause", c), "")
	q.decision(c, "FATAL_REJECT")
}

func (q *fixtureRound) advance(c int, outcome string) {
	q.authorization = q.waiver(c, outcome)
	q.step(c, fmt.Sprintf("c%d_waived_advance", c), q.authorization)
}

func (q *fixtureRound) publishRound() {
	if q.mechanical != "" {
		q.pause(0)
		q.advance(0, paper.AdvanceToPC)
	} else {
		q.step(0, "c0_pass", "")
	}
	for c := 1; c <= 3; c++ {
		q.review(c)
		switch {
		case c == 2 && q.archive:
			q.step(c, "c2_archive", "")
			q.close(c, "terminal")
			q.promote(c)
			q.decision(c, paper.ArchiveOnly)
			return
		case c == 2 && q.fatal != "":
			q.pause(c)
			if q.terminal != "" {
				q.close(c, "terminal")
				q.waiver(c, q.terminal)
				q.promote(c)
				return
			}
			q.advance(c, paper.AdvanceToContour3)
		case (q.revise == c || c == 3 && q.veto) && q.last:
			q.step(c, fmt.Sprintf("c%d_exhausted", c), "")
			q.close(c, "terminal")
			q.decision(c, "FATAL_REJECT")
			if q.terminal != "" {
				q.waiver(c, q.terminal)
				q.promote(c)
			}
			return
		case c == 3 && q.veto:
			q.step(c, "c3_downgrade", "")
			q.close(c, "downgrade_redraft")
			q.mode.Mode, q.mode.PreviousMode = paper.SketchPlusAppendix, q.mode.Mode
			q.mode.DowngradeCount++
			q.mode.PriorModeDecisionSHA256 = q.hash(v3Mode)
			q.mode.C3ReviewSHA256 = q.reviews[c]
			q.mode.ProofAllocation = paper.ProofAllocation{Appendix: []string{q.profile.ResolvedProofDecl}}
			return
		case q.revise == c:
			q.step(c, fmt.Sprintf("c%d_revise", c), "")
			q.close(c, "rebuttal")
			return
		case c == 3:
			q.step(c, "c3_approve", "")
			q.close(c, "terminal")
			q.promote(c)
			q.decision(c, paper.ReadyForArXiv)
		default:
			q.step(c, fmt.Sprintf("c%d_pass", c), "")
		}
	}
}

func expectV3(t *testing.T, f *runfixture.Run, stage int, reason string) {
	t.Helper()
	got, err := Check(t.Context(), CheckOptions{RunDir: f.Dir, PolicyPath: f.K.Config.PolicyPath, ThroughStage: 7})
	if got.FailedStage != stage || (err == nil) != (stage == 0) || (got.Status == "PASS") != (stage == 0) || err != nil && !strings.Contains(err.Error(), reason) {
		t.Fatalf("want stage %d %q, got %+v: %v", stage, reason, got, err)
	}
}

func TestV3LegacyAndStageBoundary(t *testing.T) {
	legacy := legacyComplete(t)
	expectV3(t, legacy, 4, "missing proof provenance")
	// Independently retain the live v1 manuscript rejection, even though
	// unsigned live proof evidence is now rejected two handoffs earlier.
	old := checkedArchiveProof(t, legacy)
	must(t, old.audit())
	must(t, old.clearance(t.Context(), ""))
	if err := old.paper(); err == nil || !strings.Contains(err.Error(), "live paper requires ar.paper_build.v2") {
		t.Fatal(err)
	}
	runCheck(t, legacy, 7, 0, archive(t, legacy, legacy.P.TargetDecl))
	runCheck(t, legacy, 7, 2, archive(t, legacy, "other"))
	f := v3Fixture(t, roundCase{})
	runCheck(t, f, 7, 0, archive(t, f, f.P.TargetDecl))
	// Neither a forged mirror nor an unreadable final explorer can affect the
	// immutable Stage 6 handoff. Archival v2 must still replay all v3 checks.
	testkeys.Write(t, f.Path(decisionPath), paper.PCDecision{Outcome: paper.ReadyForArXiv})
	must(t, os.Remove(f.Path(htmlPath)))
	runCheck(t, f, 6, 0, "")
	expectV3(t, f, 7, "pc_decision.json is not the last immutable decision")
	runCheck(t, f, 7, 7, archive(t, f, f.P.TargetDecl))
	must(t, os.Remove(f.Path(decisionPath)))
	runCheck(t, f, 6, 0, "")
}

// Each control first verifies the same clean protocol branch; all negative
// siblings name the precise rejecting stage and invariant, not just any error.
func siblings(t *testing.T, good, bad []roundCase, stage int, reason string) {
	t.Helper()
	t.Parallel() // every pair owns a separate trust root and run directory
	expectV3(t, v3Fixture(t, good...), 0, "")
	expectV3(t, v3Fixture(t, bad...), stage, reason)
}

func TestV3AroBenchSignedControls(t *testing.T) {
	for _, tc := range []struct {
		defect string
		stage  int
		reason string
	}{
		{"", 0, ""},
		{"aro-rehash", 6, "C0_TABLE_UNAUTHORIZED_PRODUCER"},
		{"optimized", 6, "optimized oracle replay mismatch"},
		{"missing-optimized", 6, "optimized oracle replay mismatch"},
	} {
		t.Run("signed-"+tc.defect, func(t *testing.T) {
			f := paperFixtureForRun(t, aroRun(t, "run-aro"), "")
			expectV3(t, f.publish(roundCase{table: "aro", defect: tc.defect}), tc.stage, tc.reason)
		})
	}
}

func TestV3HistoricalTableReplayWire(t *testing.T) {
	for _, producer := range []string{"grid", "star"} {
		f := v3Fixture(t, roundCase{table: producer})
		before := load(t, f.Path(v3Contour))
		env := artifact[paper.Contour0Envelope](t, f, v3Contour)
		replay := env.Receipt.TableReplays[0]
		legacy := map[string]string{
			"authority": string(replay.Authority), "producer": replay.Producer, "label": replay.Label,
			"script_sha256": replay.ScriptSHA256, "metrics_sha256": replay.MetricsSHA256,
			"optimized_metrics_sha256": replay.OptimizedMetricsSHA256,
		}
		if !bytes.Equal(v3Bytes(t, legacy), v3Bytes(t, replay)) {
			t.Fatal("changed historical TableReplayRecord wire schema")
		}
		runCheck(t, f, 7, 0, archive(t, f, f.P.TargetDecl))
		if !bytes.Equal(before, load(t, f.Path(v3Contour))) {
			t.Fatal("modified archived Contour 0 receipt")
		}
	}
}

func TestV3SignedNegativeControls(t *testing.T) {
	for _, tc := range []struct {
		name, defect, table string
		stage               int
		reason              string
	}{
		{"N1", "phantom", "", 6, "C0_BIB_PHANTOM"},
		{"N2a", "prover-1", "", 7, "formalist: PC family independence violation"},
		{"N2a-star", "prover-2", "", 7, "a_star: PC family independence violation"},
		{"N2a-editor", "prover-3", "", 7, "editor: PC family independence violation"},
		{"N2b", "same-family", "", 7, "a_star: PC family independence violation"},
		{"router-prover", "router-prover", "", 6, "router family independence violation"},
		{"router-signature", "router-signature", "", 6, "mode_decision Ed25519 signature"},
		{"model-policy", "other-model", "", 7, "PC family independence violation"},
		{"session", "same-session", "", 7, "duplicate PC session_id"},
		{"router-session", "router-session", "", 7, "duplicate PC session_id"},
		{"N3j", "stale-source", "", 7, "RC-01: stale source_extracts_sha256 review binding"},
		{"N5a", "defense", "", 6, "C0_DEFENSE_INVALID"},
		{"N5c", "stale-defense", "", 7, "PC review binding mismatch"},
		{"N6a", "raster-tex", "", 6, "C0_RASTER_TEX"},
		{"N6b", "raster-pdf", "", 6, "C0_RASTER_PDF"},
		{"N6c", "overlap", "", 6, "C0_TEXT_OVERLAP"},
		{"N7b", "unkeyed-rehash", "", 7, "invalid PC Ed25519 signature"},
		{"N8a", "drafter-script", "grid", 6, "C0_TABLE_UNAUTHORIZED_PRODUCER"},
		{"N8b", "table-value", "star", 6, "C0_TABLE_CHECK_FAIL: builtin tab:pep"},
		{"unregistered-producer", "unregistered", "grid", 6, "C0_TABLE_UNAUTHORIZED_PRODUCER"},
		{"optimized-replay", "optimized", "grid", 6, "optimized oracle replay mismatch"},
		{"missing-optimized-replay", "missing-optimized", "grid", 6, "optimized oracle replay mismatch"},
		{"C0-signature", "bad-seal", "", 6, "invalid contour0_receipt Ed25519 signature"},
		{"redaction-unattested", "no-redaction", "", 6, "missing secret_redaction_checked"},
		{"raw-secret", "secret", "", 6, "C0_SECRET_LEAK"},
		{"encoded-secret", "encoded-secret", "", 6, "C0_SECRET_LEAK"},
		{"base64-secret", "base64-secret", "", 6, "C0_SECRET_LEAK"},
		{"audited-explorer", "stale-explorer", "", 7, "statement_audit_sha256 mismatch"},
		{"missing-inventory", "missing-inventory", "", 7, "incomplete or stale promoted_sha256"},
		{"missing-explorer-hash", "missing-explorer-hash", "", 7, "audited explorer_html_sha256 mismatch"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			siblings(t, []roundCase{{table: tc.table}}, []roundCase{{table: tc.table, defect: tc.defect}}, tc.stage, tc.reason)
		})
	}
}

func TestV3FormalCensus(t *testing.T) {
	for _, tc := range []struct{ name, preamble, env string }{
		{"N3a", "", "lemma"}, {"N3b", `\newtheorem{def}{Definition}`, "def"},
		{"N3c", `\newtheorem{observation}{Lemma}`, "observation"},
		{"custom-label", `\newtheorem{modeldefinition}[thm]{Remark}`, "modeldefinition"},
		{"declare-star", `\declaretheorem*[name={Lemma},style=plain]{remark}`, "remark"},
		{"newtheorem-star", `\newtheorem*{model}{Model}`, "model"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			good := roundCase{preamble: tc.preamble, extra: fmt.Sprintf(`\begin{%s}\label{aux}Auxiliary statement.\end{%s}`, tc.env, tc.env)}
			bad := good
			bad.changeStatement = func(a *paper.StatementAudit) { a.Entries = a.Entries[:1] }
			siblings(t, []roundCase{good}, []roundCase{bad}, 7, "omitted mandatory formal environment")
		})
	}
	t.Run("N3d", func(t *testing.T) {
		good := roundCase{preamble: `\newtheorem{modeldefinition}{Definition}`, extra: `\begin{modeldefinition}\label{aux}A definition.\end{modeldefinition}`}
		bad := good
		bad.preamble = `\newenvironment{modeldefinition}{\begin{definition}}{\end{definition}}`
		siblings(t, []roundCase{good}, []roundCase{bad}, 6, "C0_LATEX_UNSUPPORTED_ENV")
	})
	t.Run("N3e", func(t *testing.T) {
		siblings(t, []roundCase{{extra: `\begin{theorem*}\label{aux}True.\end{theorem*}`}}, []roundCase{{extra: `\begin{theorem*}True.\end{theorem*}`}}, 7, "unlabeled formal environment theorem*")
	})
	for _, name := range strings.Fields("theorem lemma proposition corollary definition conjecture claim fact assumption thm lem prop cor defn def conj") {
		for _, suffix := range []string{"", "*"} {
			env := name + suffix
			text := fmt.Sprintf(`\begin{%s}\label{f}A\end{%s}`, env, env)
			got, err := formalLabels(text)
			must(t, err)
			if !got["f"] {
				t.Fatal("not formal", env)
			}
			if _, err := formalLabels(strings.Replace(text, `\label{f}`, "", 1)); err == nil {
				t.Fatal("unlabeled", env)
			}
		}
	}
	for _, name := range strings.Fields("remark example notation observation proof note warning") {
		text := fmt.Sprintf(`\newtheorem{%s}{%s 1.}\begin{%s}Informal.\end{%s}`, name, strings.ToUpper(name), name, name)
		got, err := formalLabels(text)
		must(t, err)
		if len(got) != 0 {
			t.Fatal("incorrect informal exemption", name)
		}
	}
	for _, bad := range []string{`\renewenvironment{example}{}{}`, `\NewDocumentEnvironment{x}{m}{}{}`, `\def\wrap#1{\newtheorem{#1}{Title}}`,
		`\newcommand{\wrapper}[2]{\newtheorem{#1}{#2}}`, `\renewcommand\x{\declaretheorem{name}}`, `\newtheorem{foo}`, `\declaretheorem[title=Foo]{a,b}`,
		`\begin{lemma}\label{one}\label{two}\end{lemma}`, `\begin{lemma}\label{one}\end{lemma}\begin{theorem}\label{one}\end{theorem}`,
		`\begin{lemma}\begin{equation}\label{eq}\end{equation}\end{lemma}`, `\begin{lemma}\label{x}\end{theorem}`} {
		if _, err := formalLabels(bad); err == nil {
			t.Error("accepted", bad)
		}
		if _, err := formalLabels("% " + bad + "\n"); err != nil {
			t.Error("comment misclassified", bad, err)
		}
	}
}

func TestV3ExplorerProofBindings(t *testing.T) {
	b := paper.ReviewBindingsV2{ChallengeSHA256: digest([]byte("challenge")), AuditReceiptSHA256: digest([]byte("receipt"))}
	for status, statement := range map[string]string{"pending_pc": "", "audited": digest([]byte("audit"))} {
		t.Run(status, func(t *testing.T) {
			proof := map[string]string{"ChallengeSHA": b.ChallengeSHA256, "ReceiptSHA": b.AuditReceiptSHA256}
			check := func(doc map[string]any) error {
				raw := fmt.Sprintf(`<script>const data = %s;</script>`, v3Bytes(t, doc))
				return checkExplorer([]byte(raw), b, statement)
			}
			nested := func() map[string]any {
				return map[string]any{"audit_status": status, "statement_audit_sha256": statement, "Proofs": []any{proof}}
			}
			must(t, check(nested()))
			must(t, check(map[string]any{"audit_status": status, "statement_audit_sha256": statement,
				"challenge_sha256": b.ChallengeSHA256, "audit_receipt_sha256": b.AuditReceiptSHA256}))
			for name, change := range map[string]func(map[string]any){
				"empty": func(d map[string]any) { d["Proofs"] = []any{} },
				"second-only": func(d map[string]any) {
					d["Proofs"] = []any{map[string]string{"ChallengeSHA": "wrong", "ReceiptSHA": b.AuditReceiptSHA256}, proof}
				},
				"receipt": func(d map[string]any) {
					d["Proofs"] = []any{map[string]string{"ChallengeSHA": b.ChallengeSHA256, "ReceiptSHA": "wrong"}}
				},
				"partial": func(d map[string]any) { d["challenge_sha256"] = b.ChallengeSHA256 },
				"conflict": func(d map[string]any) {
					d["challenge_sha256"], d["audit_receipt_sha256"] = "wrong", b.AuditReceiptSHA256
				},
				"empty-top":      func(d map[string]any) { d["challenge_sha256"], d["audit_receipt_sha256"] = "", "" },
				"null-top":       func(d map[string]any) { d["challenge_sha256"], d["audit_receipt_sha256"] = nil, nil },
				"status":         func(d map[string]any) { delete(d, "audit_status") },
				"statement":      func(d map[string]any) { delete(d, "statement_audit_sha256") },
				"null-statement": func(d map[string]any) { d["statement_audit_sha256"] = nil },
			} {
				doc := nested()
				change(doc)
				if check(doc) == nil {
					t.Errorf("accepted %s", name)
				}
			}
		})
	}
}

func TestV3VectorInputs(t *testing.T) {
	root, err := os.OpenRoot(t.TempDir())
	must(t, err)
	defer root.Close()
	check := func(file string) error {
		name := "figure_inputs/" + file
		path := "06_paper/" + name
		raw := []byte("vector")
		must(t, root.MkdirAll(filepath.Dir(path), 0700))
		must(t, root.WriteFile(path, raw, 0600))
		s := sealedPaper{files: map[string]string{}, tex: []byte(`\includegraphics{` + name + `}`)}
		s.meta.FigureInputs = []paper.FigureInput{{Path: path, SHA256: digest(raw)}}
		return s.checkFigures(root, "06_paper/")
	}
	for _, name := range []string{"x.pdf", "-_1/v2/fig.1.eps", "dir/_f.svg"} {
		must(t, check(name))
	}
	for _, name := range []string{".hidden.pdf", "dir/.hidden.svg", "dir.v1/x.eps", "α.pdf", "nested/α.svg", "fig.tex", "fig.tikz", "fig.pgf", "fig.PDF"} {
		if err := check(name); err == nil || !strings.Contains(err.Error(), "invalid figure_inputs path") {
			t.Errorf("figure %q: %v", name, err)
		}
	}
}

func TestV3TeXLineEndings(t *testing.T) {
	for _, tc := range []struct {
		name, command string
		stage         int
		reason        string
	}{
		{"theorem", `\begin{theorem}\label{hidden}Not audited.\end{theorem}`, 7, "omitted mandatory formal environment"},
		{"table", `\begin{table}\label{tab:hidden}Unchecked.\end{table}`, 6, "C0_TABLE_CHECK_FAIL: incomplete replay inventory"},
		{"raster", `\includegraphics{raster.png}`, 6, "C0_RASTER_TEX"},
		{"input", `\input{hidden}`, 6, "C0_LATEX_UNSUPPORTED_ENV"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			siblings(t, []roundCase{{extra: "% " + tc.command}}, []roundCase{{extra: "% \r" + tc.command}}, tc.stage, tc.reason)
		})
	}
	t.Run("table-replay", func(t *testing.T) {
		const row = `99 & 999 & 0 & 0 & 0 & 0 & 0 & 0 & 0 & 0 \\`
		star := string(load(t, "../tablecheck/testdata/star_convex_p3.tex"))
		check := paper.TableCheckV2{Authority: paper.BuiltinGo, Producer: "star-convex", Label: "tab:pep"}
		metrics := v3Bytes(t, tablecheck.StarConvex())
		for _, sep := range []string{"", "\r", "\r\n"} {
			tex := strings.Replace(star, `\bottomrule`, "% "+sep+row+"\n\\bottomrule", 1)
			err := replayTables(check, []byte(tex), metrics)
			if sep == "" {
				must(t, err)
			} else if err == nil || !strings.Contains(err.Error(), "unexpected header or horizon rows") {
				t.Errorf("extra row after %q: %v", sep, err)
			}
		}
	})
	t.Run("grid-replay", func(t *testing.T) {
		f := legacyComplete(t)
		r := checkedArchiveProof(t, f)
		checks := artifact[BuildMeta](t, f, buildPath).TableChecks
		m := artifact[tablecheck.Metrics](t, f, metric)
		m.Scalars = []tablecheck.Scalar{{Name: "total", Type: "comment_tag", Anchor: "total", Value: "10", Rule: tablecheck.Rule{Mode: "exact_int"}}}
		raw := v3Bytes(t, m)
		f.Put(t, metric, raw)
		c := paper.TableCheckV2{Authority: paper.Stage3FalsifyOracle, Producer: "grid", Label: "tab:points"}
		for _, sep := range []string{"", "\r", "\r\n"} {
			for name, src := range map[string]string{
				"row":    strings.Replace(paperTeX, `\end{tabular}`, "% "+sep+`1 & 999 \\`+"\n\\end{tabular}", 1) + "\n% @metric:total\n10",
				"scalar": paperTeX + "\n% @metric:total\n% " + sep + "999\n10",
			} {
				for path, err := range map[string]error{
					"archival": r.tables(checks, map[string]bool{c.Label: true}, []byte(src)),
					"sealed":   replayTables(c, []byte(src), raw),
				} {
					if (err == nil) != (sep == "") {
						t.Errorf("%s %s after %q: %v", path, name, sep, err)
					}
				}
			}
		}
	})
	t.Run("bib-preamble-and-CR", func(t *testing.T) {
		prefix := "@preamble{\"prefix, suffix\"}\r\n% "
		entry := "@article{hidden,title={Unverified}}\r\n"
		siblings(t, []roundCase{{bibPrefix: prefix + entry}}, []roundCase{{bibPrefix: prefix + "\r" + entry}}, 6, "C0_BIB_PHANTOM")
	})
	if got := uncomment("a% hidden\r\nb\\% c% hidden\rd"); got != "a\nb\\% c\nd" {
		t.Fatalf("wrong CR/CRLF normalization: %q", got)
	}
}

func TestV3TeXScreen(t *testing.T) {
	// Each literal must be inert in a comment and independently rejected by
	// both readers, even when Stage 6 prevents a live Stage 7 handoff.
	check := func(t *testing.T, src string) {
		t.Helper()
		_, err := indexTeX("% " + src)
		must(t, err)
		_, err = formalLabels("% " + src)
		must(t, err)
		if _, err = indexTeX(src); err != unsupportedEnv {
			t.Errorf("Stage 6: %q: %v", src, err)
		}
		if _, err = formalLabels(src); err != unsupportedEnv {
			t.Errorf("Stage 7: %q: %v", src, err)
		}
	}
	for _, name := range strings.Fields(`input include InputIfFileExists IfFileExists @@input filecontents import subimport subfile includefrom verbatiminput lstinputlisting openin openout newwrite immediate write
		csname catcode scantokens everyeof makeatletter let futurelet ExplSyntaxOn directlua latelua lccode uccode lowercase uppercase active mathcode chardef
		theorem lemma proposition corollary definition claim conjecture assumption fact thm lem prop cor defn conj table tabular longtable tabularx halign
		UseName ExpandArgs NewEnvironmentCopy RenewEnvironmentCopy DeclareEnvironmentCopy NewCommandCopy RenewCommandCopy DeclareCommandCopy expandafter
		csuse csdef csedef csgdef csxdef cslet letcs csletcs newrobustcmd renewrobustcmd providerobustcmd AtBeginEnvironment BeforeBeginEnvironment LetLtxMacro
		VerbatimInput subincludefrom inputminted CatchFileDef CatchFileEdef newshadedtheorem newframedtheorem newtcolorbox NewTColorBox DeclareTColorBox newmdenv
		spnewtheorem newmdtheoremenv newtcbtheorem NewTcbTheorem declaretheoremstyle`) {
		check(t, `\`+name+`{x}`)
	}
	for _, name := range strings.Fields(`def edef gdef xdef newcommand renewcommand providecommand DeclareRobustCommand
		NewDocumentCommand RenewDocumentCommand ProvideDocumentCommand DeclareDocumentCommand
		NewExpandableDocumentCommand RenewExpandableDocumentCommand ProvideExpandableDocumentCommand DeclareExpandableDocumentCommand`) {
		args := ""
		if strings.HasSuffix(name, "DocumentCommand") {
			args = `{m}`
		}
		for _, target := range []string{`\begin`, `\end`, `\endcustom`, `\remark`, `\thm`, `\label`} {
			check(t, `\`+name+` `+target+args+`{x}`)
		}
		header := `\` + name + `\wrap` + args
		for _, body := range []string{`\begin{theorem}`, `\label{x}`, `\end{theorem}`, `\includegraphics{x}`, `\cite*{k}`, `\citep{k}`, `\parencite{k}`, `\lemma`} {
			check(t, header+`{{`+body+`}}`)
		}
		safe := header + `{{x}}\begin{theorem}\label{ok}Text.\end{theorem}`
		_, err := indexTeX(safe)
		must(t, err)
		_, err = formalLabels(safe)
		must(t, err)
	}
	for _, src := range []string{`\begin{filecontents}{x}data\end{filecontents}`, `\begin {filecontents*}{x}data\end {filecontents*}`,
		`\newcommand{\wrap}{\begin{theorem}\label{x}\end{theorem}}`, `\renewcommand{\label}{x}`, `\label{thm:#1}`,
		`\UseName{input}{hidden}`, `\UseName{begin}{theorem}`, `\NewEnvironmentCopy{remark}{theorem}`, `\csuse{input}{hidden}`,
		`\NewExpandableDocumentCommand\wrap{}{\begin{theorem}}`, `\NewDocumentCommand\a{}\relax\NewDocumentCommand\b{}{\begin{theorem}}`,
		`\def\a[{\relax}]\newcommand{\b}{\begin{theorem}}`, `\newcommand{\a}[1][a[b]{\relax}]\newcommand{\b}{\begin{theorem}}`,
		`\newcommand{\a}[1][{default}`, `\def\a\newcommand{\b}{x}`, `\newcommand\a\relax`, `\NewDocumentCommand\a m{x}`,
		`\def\a`, `\NewDocumentCommand{\a}{m}`, `\DeclareRobustCommand{\a}[1][\label{x}]{#1}`,
		`\begin{document}\newtheorem{foo}{Lemma}`, `\def\wrap{\custom}\newtheorem{custom}{Lemma}`,
		`^^5cinput{x}`, `\renewcommand* { \observation }{x}`, `\newtheorem{custom}{Lemma}\def\custom{x}`,
		`\newtheorem{custom}{Lemma}\custom Hidden.\endcustom`, `\def\custom{x}\newtheorem{custom}{Lemma}`,
		`\def\wrap#1{\newtheorem{#1}{Title}}`, `\newcommand{\wrap}{\declaretheorem{foo}}`, `\newenvironment{hidden}{}{}`} {
		check(t, src)
	}
	for _, src := range []string{
		`\begin{center}\end{center}\newtheorem{foo}{Lemma}`, `{\begin{document}\end{document}}\newtheorem{foo}{Lemma}`,
		`\newcommand*{\a}[1][{x[y]}]{#1}\DeclareRobustCommand\b[2]{#1#2}`, `\NewDocumentCommand{\a}{O{{x}}m}{#1}`,
		`\def\a[{\relax}]\newcommand{\b}{x}`, `\newcommand{\a}[1][a[b]{\relax}]\newcommand{\b}{x}`,
	} {
		_, err := indexTeX(src)
		must(t, err)
		_, err = formalLabels(src)
		must(t, err)
	}
	for name, src := range map[string]string{
		"inclusion": `\InputIfFileExists{other.tex}{}{}`, "io": `\openout1=paper.aux`,
		"filecontents": `\begin{filecontents*}{x}data\end{filecontents*}`, "tokenization": `^^5cinput{x}`,
		"catcode": `\catcode37=12`, "bare-formal": `\lemma Hidden.`, "bare-table": `\halign{#\cr 1\cr}`,
		"redefinition": `\DeclareRobustCommand{\endtheorem}{x}`, "constructor": `\NewTcbTheorem{foo}{Lemma}{}{bar}`,
		"wrapper": `\newcommand{\wrap}{\newtheorem{foo}{Lemma}}`,
	} {
		t.Run(name, func(t *testing.T) {
			const safe = `\def\R{\mathbb{R}}\newcommand*{\safe}[1]{#1}`
			siblings(t, []roundCase{{preamble: safe + "% " + src}}, []roundCase{{preamble: safe + src}}, 6, "C0_LATEX_UNSUPPORTED_ENV")
		})
	}
	t.Run("historical-snapshot", func(t *testing.T) {
		siblings(t, []roundCase{{revise: 1}, {}}, []roundCase{{revise: 1, preamble: `\@@input hidden`}, {}}, 7, "C0_LATEX_UNSUPPORTED_ENV")
	})
}

func TestV3StarredDeclarations(t *testing.T) {
	const use = `\begin{remark}Note.\end{remark}\begin{remark*}More.\end{remark*}`
	for name, preamble := range map[string]string{
		"explicit": `\newtheorem{remark}{Remark}\newtheorem*{remark*}{Remark}`,
		"fallback": `\newtheorem{remark}{Remark}`,
	} {
		t.Run(name, func(t *testing.T) {
			good := roundCase{preamble: preamble, extra: use}
			bad := good
			bad.preamble = strings.TrimSuffix(preamble, `{Remark}`) + `{Lemma}`
			siblings(t, []roundCase{good}, []roundCase{bad}, 7, "unlabeled formal environment remark")
		})
	}
	// A separately declared informal star wins over a formal unstarred name.
	text := `\newtheorem{remark}{Lemma}\newtheorem*{remark*}{Remark}\begin{remark*}Note.\end{remark*}`
	_, err := formalLabels(text)
	must(t, err)
	if _, err := formalLabels(strings.Replace(text, `\newtheorem*{remark*}{Remark}`, "", 1)); err == nil {
		t.Fatal("unstarred declaration not inherited")
	}
}

func TestV3FormalAndCitationSemantics(t *testing.T) {
	for _, tc := range []struct {
		name, reason string
		change       func(*paper.StatementAudit)
	}{
		{"N3f", "failed vacuousness_check", func(a *paper.StatementAudit) { a.Entries[0].VacuousnessCheck = "vacuous_fatal" }},
		{"N3g", "empty vacuousness_witness", func(a *paper.StatementAudit) { a.Entries[0].VacuousnessWitness = "  " }},
		{"N3h", "RC-01: citation semantic_status is not verified", func(a *paper.StatementAudit) { a.CitationSemantics[0].SemanticStatus = "unsupported" }},
		{"N3i", "RC-01: bib_key-bound source", func(a *paper.StatementAudit) {
			c := &a.CitationSemantics[0]
			c.SourcePDFSHA256 = digest([]byte("two"))
			c.PhysicalPage = 9
			c.EvidenceQuote = "Other evidence."
		}},
		{"bad-line", "proof_profile span", func(a *paper.StatementAudit) { a.Entries[0].LeanLineEnd++ }},
		{"bad-file", "proof_profile span", func(a *paper.StatementAudit) { a.Entries[0].LeanFile = v3Helper }},
		{"hypotheses", "hypotheses, quantifiers or constants mismatch", func(a *paper.StatementAudit) { a.Entries[0].HypothesesMatch = false }},
		{"quantifiers", "hypotheses, quantifiers or constants mismatch", func(a *paper.StatementAudit) { a.Entries[0].QuantifiersMatch = false }},
		{"constants", "hypotheses, quantifiers or constants mismatch", func(a *paper.StatementAudit) { a.Entries[0].ConstantsMatch = false }},
		{"duplicate-statement", "duplicate or unmatched formal", func(a *paper.StatementAudit) { a.Entries = append(a.Entries, a.Entries[0]) }},
		{"failed-statement", "unresolved statement finding", func(a *paper.StatementAudit) { a.Entries[0].Verdict = "FAIL" }},
		{"omitted-mention", "omitted citation_semantics", func(a *paper.StatementAudit) { a.CitationSemantics = a.CitationSemantics[:1] }},
		{"duplicate-citation", "duplicate or unmatched citation_semantics", func(a *paper.StatementAudit) { a.CitationSemantics[1] = a.CitationSemantics[0] }},
		{"empty-fact", "empty claimed_fact", func(a *paper.StatementAudit) { a.CitationSemantics[0].ClaimedFact = "\t" }},
		{"empty-quote", "empty claimed_fact or evidence_quote", func(a *paper.StatementAudit) { a.CitationSemantics[1].EvidenceQuote = "" }},
		{"wrong-quote", "bib_key-bound source", func(a *paper.StatementAudit) { a.CitationSemantics[0].EvidenceQuote = "Other evidence." }},
		{"foreign-abstract", "missing bibliographic evidence_quote", func(a *paper.StatementAudit) { a.CitationSemantics[1].EvidenceQuote = v3Quote }},
		{"unclassified", "unclassified citation_role", func(a *paper.StatementAudit) { a.CitationSemantics[0].CitationRole = "" }},
		{"misattributed", "semantic_status is not verified", func(a *paper.StatementAudit) { a.CitationSemantics[1].SemanticStatus = "misattributed" }},
		{"wrong-tex-line", "unmatched citation_semantics", func(a *paper.StatementAudit) { a.CitationSemantics[0].TeXLine++ }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			siblings(t, []roundCase{{}}, []roundCase{{changeStatement: tc.change}}, 7, tc.reason)
		})
	}
	t.Run("signed-bib-cannot-invent-pages", func(t *testing.T) {
		siblings(t, []roundCase{{}}, []roundCase{{defect: "false-binding", changeStatement: func(a *paper.StatementAudit) { a.CitationSemantics[0].PhysicalPage = 9 }}}, 7, "RC-01: bib_key-bound source")
	})
	t.Run("source-bullet", func(t *testing.T) {
		expectV3(t, v3Fixture(t, roundCase{changeStatement: func(a *paper.StatementAudit) {
			c := &a.CitationSemantics[1]
			c.CitationRole = "mathematical_claim"
			c.SourcePDFSHA256 = digest([]byte("two"))
			c.PhysicalPage = 10
		}}), 0, "")
	})
}

func TestV3MarkdownExtracts(t *testing.T) {
	src := fmt.Sprintf(`## First paper
- **canonical_id**: doi:10.1234/one
- source_pdf_sha256: %s
- verified_pages: [3, 4]

> %s

Compare DOI 10.1234/two and arXiv:2501.12345 for other statements.

- Excerpt (p. 3): The diagonal is reflexive. See DOI 10.1234/two.

## Second paper (DOI: 10.1234/two)
* SHA-256: %s
* Physical pp. 8–10

> Other evidence.
`, digest([]byte("one")), v3Quote, digest([]byte("two")))
	for name, quote := range map[string]string{"paragraph": v3Quote, "bullet": "The diagonal is reflexive."} {
		t.Run(name, func(t *testing.T) {
			withQuote := func(text string) roundCase {
				return roundCase{extracts: src, changeStatement: func(a *paper.StatementAudit) {
					a.CitationSemantics[0].EvidenceQuote = text
					c := &a.CitationSemantics[1]
					c.CitationRole, c.SourcePDFSHA256, c.PhysicalPage = "mathematical_claim", digest([]byte("two")), 8
				}}
			}
			siblings(t, []roundCase{withQuote(quote)}, []roundCase{withQuote("Other evidence.")}, 7, "RC-01: bib_key-bound source")
		})
	}
}

func TestV3ImmutableRejection(t *testing.T) {
	// Fork identical signed inputs, including timestamps and trust material.
	// Owner intent may change the suffix of the history, never d01 itself.
	base := newPaperFixture(t, "")
	fork, copied := *base, *base.Run
	copied.Dir = t.TempDir()
	must(t, os.CopyFS(copied.Dir, os.DirFS(base.Dir)))
	fork.Run = &copied
	advanced := base.publish(roundCase{fatal: "significance"})
	archived := fork.publish(roundCase{fatal: "significance", terminal: paper.ArchiveOnly})
	expectV3(t, advanced, 0, "")
	expectV3(t, archived, 0, "")
	const path = refDir + "decisions/d01.json"
	if !bytes.Equal(load(t, advanced.Path(path)), load(t, archived.Path(path))) {
		t.Fatal("C2 pause depends on future owner intent")
	}
	d := artifact[paper.PCDecision](t, archived, path)
	if d.ExplorerHTMLSHA256 != "" || len(d.PromotedSHA256) != 0 || d.RoundReceiptSHA256 != "" {
		t.Fatal("pause contains terminal metadata")
	}
	for _, spec := range contours[1:3] {
		for _, file := range []string{spec.review, spec.report, spec.structured} {
			t.Run(file, func(t *testing.T) {
				p := refDir + file
				raw := load(t, archived.Path(p))
				defer archived.Put(t, p, raw)
				archived.Put(t, p, append(raw, '\n'))
				expectV3(t, archived, 7, "promoted file differs from final round: "+file)
			})
		}
	}
	t.Run("unexecuted", func(t *testing.T) {
		p := refDir + contours[3].review
		archived.Put(t, p, load(t, advanced.Path(p)))
		defer func() { must(t, os.Remove(archived.Path(p))) }()
		expectV3(t, archived, 7, "stale promotion from unexecuted contour")
	})
	for _, base := range []roundCase{{fatal: "novelty", terminal: paper.ArchiveOnly}, {revise: 3, terminal: paper.ReadyForArXiv}} {
		for defect, reason := range map[string]string{"premature-explorer": "premature promotion", "premature-inventory": "premature promotion", "stale-explorer": "statement_audit_sha256 mismatch"} {
			t.Run(base.terminal+"/"+defect, func(t *testing.T) {
				bad := base
				bad.defect = defect
				siblings(t, []roundCase{base}, []roundCase{bad}, 7, reason)
			})
		}
	}
}

func TestV3AW01(t *testing.T) {
	dual := roundCase{mechanical: paper.C0ChkTeXWarn, fatal: "significance"}
	terminal := roundCase{revise: 3, terminal: paper.ReadyForArXiv}
	t.Run("N4a", func(t *testing.T) {
		siblings(t, []roundCase{terminal}, []roundCase{{revise: 3}}, 7, "unresolved FATAL_REJECT")
	})
	t.Run("N4b", func(t *testing.T) {
		bad := terminal
		bad.defect = "forged-owner"
		siblings(t, []roundCase{terminal}, []roundCase{bad}, 7, "invalid owner override Ed25519 signature")
	})
	t.Run("N4c-dual", func(t *testing.T) {
		f := v3Fixture(t, dual)
		expectV3(t, f, 0, "")
		for i, event := range []string{"c0_waivable_pause", "c0_waived_advance", "c1_pass", "c2_waivable_pause", "c2_waived_advance", "c3_approve"} {
			cp := artifact[paper.RoundCheckpoint](t, f, fmt.Sprintf("%scheckpoint_%02d.json", v3Prefix, i+1))
			if cp.Event != event {
				t.Fatal(cp.Event)
			}
		}
		for i := 1; i <= 3; i++ {
			d := artifact[paper.PCDecision](t, f, fmt.Sprintf("%sdecisions/d%02d.json", refDir, i))
			if (d.RoundReceiptSHA256 != "") != (i == 3) {
				t.Fatal("round sealed while paused")
			}
		}
		expectChangedSolution(t, f, mainPath, []byte(solution+"-- changed after approval"))
	})
	for _, code := range []paper.Contour0Code{paper.C0LaTeXOverfullMajor, paper.C0LaTeXUndefRef, paper.C0LaTeXUndefCite, paper.C0ChkTeXError, paper.C0LaTeXUnsupportedEnv, paper.C0SecretLeak, paper.C0TableCheckFail} {
		t.Run("N4c-"+string(code), func(t *testing.T) {
			bad := dual
			bad.mechanical = code
			siblings(t, []roundCase{dual}, []roundCase{bad}, 6, string(code)+": unwaived PDF lint finding")
		})
	}
	for _, defect := range []string{"micro-too-wide", "micro-vbox-detail", "micro-vbox-location"} {
		t.Run(defect, func(t *testing.T) {
			good := roundCase{mechanical: paper.C0LaTeXOverfullMicro}
			bad := good
			bad.defect = defect
			siblings(t, []roundCase{good}, []roundCase{bad}, 6, "invalid C0 micro-overflow")
		})
	}
	t.Run("N4c-C1", func(t *testing.T) {
		siblings(t, []roundCase{terminal}, []roundCase{{revise: 1, terminal: paper.ReadyForArXiv}}, 7, "no soundness override")
	})
	for _, category := range []string{"math", "scope", "defense"} {
		t.Run("N4c-C2-"+category, func(t *testing.T) {
			bad := dual
			bad.fatal = category
			siblings(t, []roundCase{dual}, []roundCase{bad}, 7, "AW-01: non-waivable soundness finding")
		})
	}
	for _, category := range []string{"significance", "novelty", "visual"} {
		t.Run("C2-"+category, func(t *testing.T) {
			expectV3(t, v3Fixture(t, roundCase{fatal: category}), 0, "")
			siblings(t, []roundCase{{fatal: category, terminal: paper.ArchiveOnly}}, []roundCase{{fatal: category, terminal: paper.ReadyForArXiv}}, 7, "AW-01: override outcome would skip a required contour")
		})
	}
	for _, tc := range []struct{ defect, reason string }{
		{"wrong-target", "stale override artifact binding"}, {"reassigned", "stale or reassigned override finding"},
		{"omitted-override", "incomplete override coverage"}, {"wrong-build", "stale override artifact binding"},
		{"short-rationale", "missing override rationale"}, {"forged-owner", "invalid owner override Ed25519 signature"},
		{"waiver-skip", "invalid AW-01 target outcome"},
	} {
		for _, base := range []roundCase{{mechanical: paper.C0LaTeXOverfullMicro}, {fatal: "visual"}} {
			name, stage := "C0-", 6
			if base.fatal != "" {
				name, stage = "C2-", 7
			}
			t.Run(name+tc.defect, func(t *testing.T) {
				bad := base
				bad.defect = tc.defect
				siblings(t, []roundCase{base}, []roundCase{bad}, stage, tc.reason)
			})
		}
	}
	t.Run("stale-cross-round", func(t *testing.T) {
		first := roundCase{revise: 1}
		bad := terminal
		bad.defect = "cross-round"
		siblings(t, []roundCase{first, terminal}, []roundCase{first, bad}, 7, "matching waivable rejection")
	})
	t.Run("no-unused-waiver", func(t *testing.T) {
		f := v3Fixture(t, roundCase{fatal: "novelty"})
		expectV3(t, f, 0, "")
		f.Put(t, ownerOverridePath, load(t, f.Path(v3Prefix+"c2_waiver.json")))
		expectV3(t, f, 7, "unexpected owner_override.json")
	})
}

func TestV3VisualAndArchive(t *testing.T) {
	for _, category := range []string{"math", "novelty", "significance", "visual", "scope", "defense"} {
		t.Run("AD-01-"+category, func(t *testing.T) {
			siblings(t, []roundCase{{archive: true}}, []roundCase{{archive: true, fatal: category}}, 7, "AD-01: ARCHIVE_ONLY requires below-bar significance and zero unresolved FATAL")
		})
	}
	t.Run("significance-bar", func(t *testing.T) {
		siblings(t, []roundCase{{archive: true}}, []roundCase{{archive: true, changeAStar: func(a *paper.AStarAudit) { a.SignificanceBelowVenueBar = false }}}, 7, "AD-01")
	})
	t.Run("N6d", func(t *testing.T) {
		siblings(t, []roundCase{{}}, []roundCase{{changeAStar: func(a *paper.AStarAudit) {
			a.PageVisualChecks[0].Verdict = "FATAL"
			a.Findings = []paper.AStarFinding{{FindingID: "C2-1", Category: "visual", Severity: "FATAL", Location: "p1", Detail: "A vector label covers the theorem."}}
		}}}, 7, "page_visual_checks: unresolved visual FATAL")
	})
	for _, tc := range []struct {
		name, reason string
		bad          roundCase
	}{
		{"missing-star-page", "incomplete page_visual_checks", roundCase{changeAStar: func(a *paper.AStarAudit) { a.PageVisualChecks = a.PageVisualChecks[:1] }}},
		{"missing-editor-page", "incomplete page_visual_checks", roundCase{changeEditor: func(a *paper.EditorAudit) { a.PageVisualChecks = nil }}},
		{"duplicate-star-page", "duplicate or unbound page_visual_checks", roundCase{changeAStar: func(a *paper.AStarAudit) { a.PageVisualChecks[1] = a.PageVisualChecks[0] }}},
		{"stale-editor-page", "duplicate or unbound page_visual_checks", roundCase{changeEditor: func(a *paper.EditorAudit) { a.PageVisualChecks[1].PageSHA256 = a.PageVisualChecks[0].PageSHA256 }}},
		{"duplicate-id", "duplicate or empty finding_id", roundCase{changeAStar: func(a *paper.AStarAudit) {
			f := paper.AStarFinding{FindingID: "C2-1", Category: "novelty", Severity: "MINOR", Detail: "Clarify."}
			a.Findings = []paper.AStarFinding{f, f}
		}}},
		{"duplicate-editor-id", "duplicate or empty finding_id", roundCase{changeEditor: func(a *paper.EditorAudit) {
			f := paper.EditorFinding{FindingID: "C3-7", Severity: "MINOR", Detail: "Clarify."}
			a.Findings = []paper.EditorFinding{f, f}
		}}},
	} {
		t.Run(tc.name, func(t *testing.T) { siblings(t, []roundCase{{}}, []roundCase{tc.bad}, 7, tc.reason) })
	}
}

func TestV3UnresolvedEditorialHistory(t *testing.T) {
	first := roundCase{revise: 3}
	last := roundCase{revise: 3, terminal: paper.ReadyForArXiv}
	bad := last
	bad.changeEditor = func(a *paper.EditorAudit) { a.PriorFindingResolutions[0].Status = paper.Open }
	siblings(t, []roundCase{first, last}, []roundCase{first, bad}, 7, "C3 prior_finding_resolutions: unresolved prior finding")
}

func TestV3CitationsAndSourceBoundaries(t *testing.T) {
	text := `\parencite{one,two} \cites[see]{one}[p. 7]{two}` + "\n" + `\textcite{one} % \cite{two}`
	s := sealedPaper{tex: []byte(text), bib: paper.BibVerification{Entries: map[string]paper.BibEntryResult{"one": {}, "two": {}}}}
	for i, key := range []string{"one", "two", "one", "two", "one"} {
		line, seq := 1, i+1
		if i == 4 {
			line, seq = 2, 1
		}
		s.bib.Occurrences = append(s.bib.Occurrences, paper.CitationOccurrence{OccurrenceID: fmt.Sprintf("CITE-%s-L%d-%d", key, line, seq), TeXLine: line, BibKey: key})
	}
	_, err := occurrences(&s)
	must(t, err)
	s.bib.Occurrences = s.bib.Occurrences[:4]
	if _, err := occurrences(&s); err == nil {
		t.Fatal("missing repeated citation")
	}
	h1, h2 := digest([]byte("one")), digest([]byte("two"))
	sources := frozenSources([]byte(fmt.Sprintf("- DOI `10.1234/one`, physical pp. 1–3, SHA-256 `%s`. First excerpt.\n- DOI `10.1234/two`, physical p. 8, SHA-256 `%s`. Second excerpt.", h1, h2)))
	b := paper.ExtractSourceBinding{CanonicalID: "doi:10.1234/one", SourcePDFSHA256: h1, VerifiedPages: []int{1, 2, 3}}
	c := paper.CitationOccurrenceAudit{SourcePDFSHA256: h1, PhysicalPage: 2, EvidenceQuote: "First excerpt."}
	if !sources[b.CanonicalID].supports(b, c) {
		t.Fatal("adjacent prose bullets did not bind separately")
	}
	c.EvidenceQuote = "Second excerpt."
	if sources[b.CanonicalID].supports(b, c) {
		t.Fatal("cross-bullet quotation accepted")
	}
	metadata := fmt.Sprintf("- Source A: DOI 10.1234/one\n- physical pp. 1–3\n- SHA-256 %s\n\nFirst excerpt.\n- Source B: arXiv:2501.12345\n\nSecond excerpt.\n", h1)
	sources = frozenSources([]byte(metadata))
	if sources[b.CanonicalID].supports(b, c) {
		t.Fatal("borrowed quotation across a source identity header")
	}
	c.EvidenceQuote = "First excerpt."
	if !sources[b.CanonicalID].supports(b, c) {
		t.Fatal("lost source identity and following paragraph")
	}
}

func TestV3History(t *testing.T) {
	t.Run("N7a", func(t *testing.T) {
		siblings(t, []roundCase{{veto: true}, {}}, []roundCase{{veto: true}, {veto: true}}, 7, "exhausted editor veto budget")
	})
	for c := 1; c <= 3; c++ {
		t.Run(fmt.Sprintf("RG-04-delta-C%d", c), func(t *testing.T) {
			first := roundCase{revise: c}
			siblings(t, []roundCase{first, {}}, []roundCase{first, {defect: "omitted-delta"}}, 7, "omitted rebuttal_delta finding")
		})
		t.Run(fmt.Sprintf("RG-04-prior-C%d", c), func(t *testing.T) {
			first := roundCase{revise: c}
			omit := roundCase{changeStatement: func(a *paper.StatementAudit) { a.PriorFindingResolutions = nil }, changeAStar: func(a *paper.AStarAudit) { a.PriorFindingResolutions = nil }, changeEditor: func(a *paper.EditorAudit) { a.PriorFindingResolutions = nil }}
			siblings(t, []roundCase{first, {}}, []roundCase{first, omit}, 7, fmt.Sprintf("C%d prior_finding_resolutions: omitted or extra prior finding", c))
		})
	}
	for _, state := range []paper.ResolutionStatus{paper.Open, paper.Regressed, paper.Waived, paper.SupersededByDowngrade, "unknown"} {
		t.Run("prior-"+string(state), func(t *testing.T) {
			first := roundCase{revise: 3}
			bad := roundCase{changeEditor: func(a *paper.EditorAudit) { a.PriorFindingResolutions[0].Status = state }}
			siblings(t, []roundCase{first, {}}, []roundCase{first, bad}, 7, "C3 prior_finding_resolutions")
		})
	}
	t.Run("superseded-by-veto", func(t *testing.T) {
		expectV3(t, v3Fixture(t, roundCase{veto: true}, roundCase{changeEditor: func(a *paper.EditorAudit) { a.PriorFindingResolutions[0].Status = paper.SupersededByDowngrade }}), 0, "")
	})
	for _, tc := range []struct {
		defect, reason string
		stage          int
	}{
		{"attempt-chain", "broken c0_attempt chain", 6}, {"checkpoint-link", "broken checkpoint chain", 7},
		{"checkpoint-skip", "broken checkpoint chain", 7}, {"checkpoint-waiver", "checkpoint evidence mismatch", 7},
		{"decision-link", "broken append-only decision chain", 7}, {"decision-waiver", "PC decision transition", 7},
	} {
		t.Run(tc.defect, func(t *testing.T) {
			good := roundCase{mechanical: paper.C0ChkTeXWarn, fatal: "significance"}
			bad := good
			bad.defect = tc.defect
			siblings(t, []roundCase{good}, []roundCase{bad}, tc.stage, tc.reason)
		})
	}
	for defect, reason := range map[string]string{"tex-diff": "tex_diff_sha256 mismatch", "round-link": "broken round_receipt chain", "old-session": "duplicate PC session_id"} {
		t.Run(defect, func(t *testing.T) {
			first := roundCase{revise: 2}
			siblings(t, []roundCase{first, {}}, []roundCase{first, {defect: defect}}, 7, reason)
		})
	}
	t.Run("unified-diff-vector", func(t *testing.T) {
		h, err := texDiffSHA256(1, []byte("x\ny\n"), []byte("x\nz\n"))
		must(t, err)
		if h != digest([]byte("--- r1/snapshot/paper.tex\n+++ r2/paper.tex\n@@ -1,2 +1,2 @@\n x\n-y\n+z\n")) {
			t.Fatal("wrong unified diff", h)
		}
	})
}

func TestV3ExactFileIdentities(t *testing.T) {
	t.Parallel() // One private signed run; mutations within it must stay serial.
	f := v3Fixture(t, roundCase{revise: 2}, roundCase{})
	expectV3(t, f, 0, "")
	for _, tc := range []struct {
		name, path string
		stage      int
		reason     string
	}{
		{"N3k", roundDir(2) + "statement_audit.json", 7, "structured_output_sha256 mismatch"},
		{"N5b", defensePath, 6, "frozen digest mismatch: 07_referee/DEFENSE_RU.md"},
		{"report", roundDir(2) + "FORMALIST_AUDIT.md", 7, "report_sha256 mismatch"},
		{"stale-pdf", pdfPath, 6, "frozen digest mismatch"}, {"stale-figure", v3Figure, 6, "frozen digest mismatch"},
		{"stale-page", "06_paper/pages/page-02.png", 6, "frozen digest mismatch"}, {"stale-extracts", admission.ExtractsPath, 6, "frozen digest mismatch"},
		{"draft", v3Draft, 6, "frozen digest mismatch"}, {"references", v3References, 6, "frozen digest mismatch"},
		{"explorer", htmlPath, 7, "audited explorer_html_sha256 mismatch"}, {"promotion", refDir + "statement_audit.json", 7, "promoted file differs from final round"},
		{"decision-mirror", decisionPath, 7, "pc_decision.json is not the last immutable decision"},
		{"attempt-bytes", v3Prefix + "c0_attempt_1.json", 7, "sealed C0 attempt"},
		{"round-receipt", v3Prefix + "round_receipt.json", 7, "invalid rebuttal_delta evidence binding"},
		{"checkpoint", v3Prefix + "checkpoint_01.json", 7, "broken checkpoint chain"},
		{"rebuttal-report", v3Prefix + "rebuttal_delta.md", 7, "invalid rebuttal_delta evidence binding"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			raw := load(t, f.Path(tc.path))
			defer f.Put(t, tc.path, raw)
			f.Put(t, tc.path, append(raw, '\n'))
			expectV3(t, f, tc.stage, tc.reason)
		})
	}
	for _, name := range []string{"paper.tex", "paper.pdf", "references.bib", "claim_map.json", "table_metrics.json", "bib_verification.json", "pdf_visual_lint.json", "proof_profile.json", "mode_decision.json", "DEFENSE_RU.md", "source_extracts.md", "explorer/draft.html", "build_meta.json", "contour0_receipt.json", "figure_inputs/diagram.pdf", "pages/page-01.png", "pages/page-02.png"} {
		t.Run("RG-04/"+name, func(t *testing.T) {
			path := v3Prefix + "snapshot/" + name
			raw := load(t, f.Path(path))
			defer f.Put(t, path, raw)
			must(t, os.Remove(f.Path(path)))
			expectV3(t, f, 7, path)
		})
	}
	for _, tc := range []struct {
		path, reason string
		stage        int
	}{
		{roundDir(2) + "c0_attempt_4.json", "invalid c0_attempt_ sequence", 6},
		{v3Prefix + "checkpoint_05.json", "invalid checkpoint_ sequence", 7},
		{v3Prefix + "round_receipt_copy.json", "unexpected or unexecuted round artifact", 7},
		{v3Prefix + "c3_review.json", "unexpected or unexecuted round artifact", 7},
		{v3Prefix + "snapshot/extra.pdf", "unexpected snapshot artifact", 7},
		{refDir + "decisions/d03.json", "sequence or budget", 7}, {refDir + "rounds/r4", "sequence or budget", 7},
	} {
		t.Run(tc.path, func(t *testing.T) {
			f.Put(t, tc.path, []byte("{}"))
			defer func() { must(t, os.Remove(f.Path(tc.path))) }()
			expectV3(t, f, tc.stage, tc.reason)
		})
	}
	expectV3(t, f, 0, "")
}

func TestV3SignatureRequiredAtEachLink(t *testing.T) {
	t.Parallel()
	f := v3Fixture(t, roundCase{})
	expectV3(t, f, 0, "")
	for _, tc := range []struct {
		path, reason string
		stage        int
	}{
		{v3Prefix + "c0_attempt_1.json", "invalid c0_attempt Ed25519 signature", 6},
		{v3Prefix + "checkpoint_01.json", "invalid checkpoint Ed25519 signature", 7},
		{v3Prefix + "round_receipt.json", "invalid round_receipt Ed25519 signature", 7},
		{refDir + "decisions/d01.json", "invalid PC decision Ed25519 signature", 7},
	} {
		t.Run(tc.path, func(t *testing.T) {
			raw := load(t, f.Path(tc.path))
			defer f.Put(t, tc.path, raw)
			const marker = `"signature":"`
			i := strings.Index(string(raw), marker)
			if i < 0 {
				t.Fatal("missing signature")
			}
			i += len(marker)
			forged := append([]byte{}, raw...)
			forged[i] = 'A'
			if raw[i] == 'A' {
				forged[i] = 'B'
			}
			f.Put(t, tc.path, forged)
			expectV3(t, f, tc.stage, tc.reason)
		})
	}
}

func TestV3ProofInventory(t *testing.T) {
	t.Parallel()
	tc := roundCase{extra: `\begin{lemma}\label{aux}True.\end{lemma}`}
	f := v3Fixture(t, tc)
	expectV3(t, f, 0, "")
	r := checkedProof(t, f)
	must(t, r.audit())
	must(t, r.paper())
	if !r.decls["reflexive"] || !r.decls["Solution.Main.reflexive"] || !r.decls["Solution.Helper.aux"] || r.decls["aux"] || r.spans["Solution.Helper.aux"].Visibility != "private" {
		t.Fatal("RC-04: incomplete or unverified declaration aliases", r.decls)
	}
	alias := tc
	alias.changeStatement = func(a *paper.StatementAudit) { a.Entries[0].LeanDecl = "reflexive" }
	expectV3(t, v3Fixture(t, alias), 0, "")
	alias.changeStatement = func(a *paper.StatementAudit) {
		e := &a.Entries[0]
		e.LeanDecl, e.LeanFile, e.LeanLineStart, e.LeanLineEnd = "Solution.Helper.aux", v3Helper, 2, 2
	}
	expectV3(t, v3Fixture(t, alias), 7, "proof_profile span")
	tc.defect = "unqualified-helper"
	expectV3(t, v3Fixture(t, tc), 6, "unbound or duplicate paper claim")
	expectChangedSolution(t, f, v3Helper, []byte("-- removed"))
}

func expectChangedSolution(t *testing.T, f *runfixture.Run, name string, body []byte) {
	t.Helper()
	r := checkedProof(t, f)
	f.Put(t, name, body)
	// Signed v4 inventories reject the mutation one handoff earlier. Keep
	// the independent Stage 5 negative control as well.
	expectV3(t, f, 4, "proof provenance")
	if err := r.audit(); err == nil || !strings.Contains(err.Error(), "solution hash mismatch") {
		t.Fatal("Stage 5 accepted a modified solution", err)
	}
}

func TestV3PositiveHistories(t *testing.T) {
	for name, cases := range map[string][]roundCase{
		"ready": {{}}, "archive": {{archive: true}}, "stage3-oracle": {{table: "grid"}}, "builtin": {{table: "star"}},
		"repeated labels": {{revise: 1}, {}}, "AStar rebuttal": {{revise: 2}, {}}, "editor rebuttal": {{revise: 3}, {}},
		"three rounds skip contour": {{revise: 3}, {revise: 1}, {}}, "downgrade": {{veto: true}, {}},
		"dual waiver": {{mechanical: paper.C0ChkTeXWarn, fatal: "significance"}},
		"C0 micro":    {{mechanical: paper.C0LaTeXOverfullMicro}}, "C2 terminal": {{fatal: "visual", terminal: paper.ArchiveOnly}},
		"C3 terminal": {{revise: 3, terminal: paper.ReadyForArXiv}}, "downgrade exhaustion": {{veto: true, terminal: paper.ArchiveOnly}},
		"RC-04": {{extra: `\begin{lemma}\label{aux}True.\end{lemma}`}},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			expectV3(t, v3Fixture(t, cases...), 0, "")
		})
	}
}
