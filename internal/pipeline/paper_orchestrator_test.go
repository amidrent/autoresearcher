package pipeline

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"image"
	"image/png"
	"io"
	"io/fs"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/tablecheck"
)

// Only transport boundaries are fake. These tests exercise the real Stage 5
// gate, mechanical checks, signing, explorer, durable log and replay verifier.
type offlinePaper struct {
	*paperFixture
	opts        PaperOptions
	services    paperServices
	cases       []roundCase
	trace       []string
	page        []byte
	delta       []paper.RebuttalDeltaEntry
	mutate      func(string, *paperResponse)
	mutateDraft func(map[string][]byte)
}

func newOfflinePaper(t *testing.T, cases ...roundCase) *offlinePaper {
	t.Helper()
	f := newPaperFixture(t, "")
	// Start with Stage 5 only, not even a precomputed proof profile.
	must(t, os.Remove(f.Path(v3Profile)))
	must(t, os.Remove(f.Path("06_paper")))
	return offlinePaperFor(t, f, cases...)
}

func offlinePaperFor(t *testing.T, f *paperFixture, cases ...roundCase) *offlinePaper {
	t.Helper()
	var b bytes.Buffer
	must(t, png.Encode(&b, image.NewRGBA(image.Rect(0, 0, 2, 2))))
	h := &offlinePaper{paperFixture: f, cases: cases, page: b.Bytes(), opts: PaperOptions{RunDir: f.Dir, PolicyPath: f.K.Config.PolicyPath, VenueProfile: "formal-math", MaxRounds: 3}}
	h.services = paperServices{actor: h.actor, transport: h, tools: paper.ToolOptions{Run: h.tool, LookPath: func(s string) (string, error) { return "/usr/bin/" + s, nil }}}
	return h
}

func paperRunForTest(ctx context.Context, h *offlinePaper) (PaperResult, error) {
	return executePaper(ctx, h.opts, h.services)
}

func (h *offlinePaper) scenario() roundCase {
	if h.n > 0 && h.n <= len(h.cases) {
		return h.cases[h.n-1]
	}
	return roundCase{}
}

func (h *offlinePaper) RoundTrip(req *http.Request) (*http.Response, error) {
	if req.URL.Host != "api.crossref.org" {
		h.t.Fatal("unexpected network route")
	}
	key := filepath.Base(req.URL.Path)
	title := "Reflexivity"
	if key == "one" {
		h.trace = append(h.trace, "0")
	} else if key == "two" {
		title = "Other evidence"
	} else {
		h.t.Fatalf("unexpected DOI: %s", key)
	}
	code := 200
	if h.scenario().defect == "phantom" {
		code = 404
	}
	body := fmt.Sprintf(`{"message":{"DOI":"10.1234/%s","title":[%q],"author":[{"family":"Smith"}],"published":{"date-parts":[[2020]]}}}`, key, title)
	if h.scenario().defect == "secret" {
		body = strings.Replace(body, "Smith", "private%2Bregistry%2Dfixture", 1)
	}
	return &http.Response{StatusCode: code, Header: http.Header{}, Body: io.NopCloser(strings.NewReader(body))}, nil
}

func (h *offlinePaper) tool(_ context.Context, dir string, argv []string) (paper.ToolOutput, error) {
	var out paper.ToolOutput
	args := strings.Join(argv, " ")
	trust := filepath.Dir(h.opts.PolicyPath)
	for _, want := range []string{"bwrap --unshare-net", "--tmpfs / ", "--tmpfs " + trust + "/keys", "--ro-bind /dev/null " + trust + "/credentials.env", "--clearenv", "--chdir /work --"} {
		if !strings.Contains(args, want) || strings.Contains(args, h.Dir) {
			h.t.Fatalf("unsafe Contour 0 sandbox: %s", args)
		}
	}
	cmd := argv[slices.Index(argv, "--")+1:]
	defect := h.scenario().mechanical
	switch cmd[0] {
	case "pdflatex":
		if !slices.Contains(cmd, "-no-shell-escape") {
			h.t.Fatal("unrestricted LaTeX")
		}
		if defect == paper.C0LaTeXCompileError {
			out.ExitCode = 1
			return out, nil
		}
		log := "Output written on paper.pdf"
		switch defect {
		case paper.C0LaTeXOverfullMicro:
			log = `Overfull \hbox (3.0pt too wide)`
		case paper.C0LaTeXOverfullMajor:
			log = `Overfull \hbox (3.1pt too wide)`
		case paper.C0LaTeXUndefRef:
			log = `LaTeX Warning: Reference 'thm' undefined`
		}
		must(h.t, os.WriteFile(filepath.Join(dir, "paper.log"), []byte(log), 0600))
		pdf := fmt.Sprintf("%%PDF-1.7\n%s-%d\n%%%%EOF\n", strings.Repeat("p", 1200), h.n)
		must(h.t, os.WriteFile(filepath.Join(dir, "paper.pdf"), []byte(pdf), 0600))
	case "bibtex":
	case "chktex":
		switch defect {
		case paper.C0ChkTeXWarn:
			out.Stdout, out.ExitCode = []byte("Warning:paper.tex:3:1:2:typography\n"), 2
		case paper.C0ChkTeXError:
			out.Stderr, out.ExitCode = []byte("Error 15: no match found\n"), 2
		}
	case "pdfimages":
		out.Stdout = []byte("page num type\n-------------\n")
		if defect == paper.C0RasterPDF {
			out.Stdout = append(out.Stdout, "1 0 image\n"...)
		}
	case "pdfinfo":
		out.Stdout = []byte("Pages: 1\nMediaBox: 0 0 100 100\n")
	case "pdftotext":
		out.Stdout = []byte(`<doc><page><word xMin="1" yMin="2" xMax="3" yMax="4">Proof</word></page></doc>`)
	case "pdftoppm":
		must(h.t, os.WriteFile(filepath.Join(dir, "page-1.png"), h.page, 0600))
	default:
		h.t.Fatalf("unexpected command: %s", cmd[0])
	}
	return out, nil
}

func (h *offlinePaper) draftForTest(req paperRequest) []byte {
	bindings := req.Bindings.(map[string]any)
	n := bindings["round"].(int)
	if n != h.n {
		h.delta, h.priorDelta = h.priorDelta, nil
	}
	h.n = n
	if bindings["attempt"].(int) > 1 && (!strings.Contains(req.Task, "Mechanical repair") || req.Evidence[texPath] == nil) {
		h.t.Fatal("repair without defect/evidence")
	}
	q := &fixtureRound{paperFixture: h.paperFixture}
	tex := fmt.Sprintf(`\documentclass{article}
\newtheorem{theorem}{Theorem}
\begin{document}\label{intro}Reflexivity.
\begin{theorem}\label{thm:main}Every natural number equals itself.\end{theorem}
Reflexivity is universal~\cite{one,two}.
\includegraphics{figure_inputs/diagram.pdf}
Revision %d.
\bibliographystyle{plain}\bibliography{references}
\end{document}
`, n)
	cm := ClaimMap{SchemaVersion: "ar.claim_map.v1", Claims: []Claim{{"intro", "intro", "reflexive", h.profile.AuditReceiptSHA256}, {"main", "thm:main", h.profile.ResolvedProofDecl, h.profile.AuditReceiptSHA256}}}
	files := map[string][]byte{"paper.tex": []byte(tex), "claim_map.json": v3Bytes(h.t, cm), "DEFENSE_RU.md": q.defense(), "figure_inputs/diagram.pdf": []byte("%PDF-1.7\nVector diagram\n%%EOF"),
		"references.bib": []byte("@article{one,title={Reflexivity},author={Smith},year={2020},doi={10.1234/one}}\n@article{two,title={Other evidence},author={Smith},year={2020},doi={10.1234/two}}\n")}
	if n >= 2 {
		if req.Evidence["prior/round_receipt.json"] == nil || !strings.Contains(req.Task, "rebuttal_delta.json") {
			h.t.Fatal("missing rebuttal evidence")
		}
		files["rebuttal_delta.md"] = []byte("I revised the statement, proof and discussion in response to the review.")
		files["rebuttal_delta.json"] = v3Bytes(h.t, map[string]any{"entries": h.delta})
	}
	if h.mutateDraft != nil {
		h.mutateDraft(files)
	}
	return v3Bytes(h.t, draftResponse{files})
}

func (h *offlinePaper) actor(_ context.Context, role, family string, req paperRequest) ([]byte, error) {
	if req.Evidence[admission.ProblemPath] == nil || req.Evidence[auditPath] == nil || req.Evidence[mainPath] == nil || !strings.Contains(req.Task, "read-only evidence") {
		h.t.Fatalf("incomplete %s input", role)
	}
	for path := range req.Evidence {
		if strings.Contains(path, "keys") || strings.Contains(path, "credentials") || strings.Contains(path, "rounds/") || strings.HasPrefix(path, refDir) && path != defensePath {
			h.t.Fatalf("exposed sibling or private file: %s", path)
		}
	}
	if role == "drafter" {
		h.trace = append(h.trace, "draft")
		return h.draftForTest(req), nil
	}
	if role == "router" {
		h.trace = append(h.trace, role)
		d := h.mode
		d.Family, d.VenueProfile = family, h.opts.VenueProfile
		env := paper.ModeDecisionEnvelope{Decision: d, Signature: h.sign(novelty.V3ModeDecision, d)}
		out := paperResponse{v3Bytes(h.t, env), d.Rationale, string(v3Bytes(h.t, d))}
		if h.mutate != nil {
			h.mutate(role, &out)
		}
		return v3Bytes(h.t, out), nil
	}
	b := req.Bindings.(paper.ReviewBindingsV2)
	h.n = b.Round
	var mode paper.ModeDecisionEnvelope
	must(h.t, novelty.Decode(req.Evidence[v3Mode], &mode))
	h.mode = mode.Decision
	q := &fixtureRound{paperFixture: h.paperFixture, roundCase: h.scenario(), checks: []paper.PageVisualCheck{{Page: 1, PageSHA256: digest(h.page), Verdict: "PASS", Detail: "The labels are legible."}}}
	if b.PaperTeXSHA256 != digest(req.Evidence[texPath]) || digest(req.Evidence[v3Figure]) != h.hash(v3Figure) || digest(req.Evidence["06_paper/pages/page-01.png"]) != digest(h.page) {
		h.t.Fatal("misbound manuscript evidence")
	}
	if b.Round > 1 && (b.PriorRoundReceiptSHA256 != digest(req.Evidence["prior/round_receipt.json"]) || b.PriorRebuttalDeltaSHA256 != digest(req.Evidence["prior/rebuttal_delta.json"])) {
		h.t.Fatal("unbound rebuttal")
	}
	var body any
	var verdict string
	var c int
	for i, spec := range contours[1:] {
		if role == spec.role {
			c = i + 1
		} else if req.Evidence["prior/"+spec.structured] != nil {
			h.t.Fatal("sibling review in evidence")
		}
	}
	h.trace = append(h.trace, fmt.Sprint(c))
	switch c {
	case 1:
		body, verdict = q.statements()
	case 2:
		body, verdict = q.star()
	case 3:
		body, verdict = q.editorAudit()
	default:
		h.t.Fatal(role)
	}
	report := fmt.Sprintf("Independent review round %d.\nVerdict: %s\n", b.Round, verdict)
	structured := v3Bytes(h.t, body)
	model := map[string]string{"openai": v3OpenAI, "anthropic": v3Anthropic, "google": "gemini-4-neon", "deepseek": deepSeekModel}[family]
	e := paper.PCReviewEnvelope{SchemaVersion: paper.PCReviewSchema, Role: role, Round: b.Round, Family: family, Model: model, SessionID: fmt.Sprintf("r%dc%d", b.Round, c), Bindings: b, Verdict: verdict, ReportSHA256: digest([]byte(report)), StructuredOutputSHA256: digest(structured), StructuredOutputSchema: contours[c].schema}
	e.Signature = h.sign(novelty.V3PCReview, e)
	out := paperResponse{v3Bytes(h.t, e), report, string(structured)}
	if h.mutate != nil {
		h.mutate(role, &out)
	}
	return v3Bytes(h.t, out), nil
}

func (h *offlinePaper) run(t *testing.T, outcome string, code int) PaperResult {
	t.Helper()
	r, err := paperRunForTest(t.Context(), h)
	if err != nil || r.Outcome != outcome || r.ExitCode() != code {
		t.Fatalf("trace %v: got %+v, %v; want %s/%d", h.trace, r, err, outcome, code)
	}
	if outcome == paper.ReadyForArXiv || outcome == paper.ArchiveOnly {
		runCheck(t, h.Run, 7, 0, "")
	}
	return r
}

func (h *offlinePaper) expectTrace(t *testing.T, want string) {
	t.Helper()
	if got := strings.Join(h.trace, " "); got != want {
		t.Fatalf("trace %q, want %q", got, want)
	}
}

func (h *offlinePaper) override(outcome string) PaperOverrideOptions {
	return PaperOverrideOptions{RunDir: h.Dir, PolicyPath: h.K.Config.PolicyPath, TargetOutcome: outcome, Rationale: "I dispute this particular non-soundness assessment based on the attached evidence."}
}

func (h *offlinePaper) signOwner(t *testing.T, outcome string) paper.OwnerOverride {
	t.Helper()
	env, err := PaperOverrideSign(t.Context(), h.override(outcome))
	must(t, err)
	if !novelty.VerifyV3(h.K.P, novelty.V3OwnerPaperOverride, env.Override, env.OwnerSignature) {
		t.Fatal("invalid owner signature")
	}
	return env.Override
}

func requireMissing(t *testing.T, h *offlinePaper, names ...string) {
	t.Helper()
	for _, name := range names {
		if _, err := os.Lstat(h.Path(name)); !errors.Is(err, fs.ErrNotExist) {
			t.Fatalf("unexpected %s: %v", name, err)
		}
	}
}

func TestPaperTwoContributorMoonshot(t *testing.T) {
	h := offlinePaperFor(t, moonshotPaperV3(t, "google"))
	var routes []string
	h.services.actor = func(ctx context.Context, role, family string, req paperRequest) ([]byte, error) {
		routes = append(routes, role+"/"+family)
		return h.actor(ctx, role, family, req)
	}
	// Exercise PaperRun's actual dispatch and signing path with only the
	// external tools, registry and model transports replaced. Then restart
	// through the public entry point with no transport overrides at all.
	result := h.run(t, paper.ReadyForArXiv, 0)
	h.expectTrace(t, "router draft 0 1 2 3")
	if got := strings.Join(routes, " "); got != "router/deepseek drafter/deepseek formalist/deepseek a_star/anthropic editor/deepseek" {
		t.Fatal("unexpected PC routes:", got)
	}
	if got, err := PaperRun(t.Context(), h.opts); err != nil || got != result {
		t.Fatalf("public PaperRun restart: %+v, %v", got, err)
	}
	runCheck(t, h.Run, 7, 0, "")
	runCheck(t, h.Run, 7, 0, archive(t, h.Run, h.P.TargetDecl))
}

func TestPaperRejectsSubstitutedRouterFamily(t *testing.T) {
	h := offlinePaperFor(t, moonshotPaperV3(t, "google"))
	h.services.actor = func(ctx context.Context, role, family string, req paperRequest) ([]byte, error) {
		if role != "router" || family != "deepseek" {
			t.Fatalf("unexpected dispatch: %s/%s", role, family)
		}
		// A genuine enrolled non-contributor signs an otherwise valid reply.
		h.mode.Model = v3Anthropic
		return h.actor(ctx, role, "anthropic", req)
	}
	if _, err := paperRunForTest(t.Context(), h); err == nil || !strings.Contains(err.Error(), "unbound initial router decision") {
		t.Fatal("substituted router family accepted", err)
	}
	h.expectTrace(t, "router")
	requireMissing(t, h, modePath, texPath, decisionPath)
}

func TestPaperRejectsAuxiliaryIdentities(t *testing.T) {
	for _, role := range []string{"router", "formalist"} {
		t.Run(role, func(t *testing.T) {
			h := offlinePaperFor(t, moonshotPaperV3(t, ""))
			want := "unbound initial router decision"
			if role == "router" {
				h.mode.Model = heliumModel
			} else {
				want = "PC family independence violation"
				h.mutate = func(got string, out *paperResponse) {
					if got != role {
						return
					}
					var e paper.PCReviewEnvelope
					must(t, novelty.Decode(out.Envelope, &e))
					e.Model = heliumModel
					e.Signature = h.sign(novelty.V3PCReview, e)
					out.Envelope = v3Bytes(t, e)
				}
			}
			if _, err := paperRunForTest(t.Context(), h); err == nil || !strings.Contains(err.Error(), want) {
				t.Fatal("auxiliary model was not rejected at its role boundary", err)
			}
			requireMissing(t, h, v3Prefix+"c1_review.json", decisionPath)
		})
	}
}

func TestPaperSequential(t *testing.T) {
	for _, tc := range []struct {
		name, result, trace string
		first               roundCase
	}{
		{"ready", paper.ReadyForArXiv, "router draft 0 1 2 3", roundCase{}},
		{"archive", paper.ArchiveOnly, "router draft 0 1 2", roundCase{archive: true}},
		{"formalist", paper.ReadyForArXiv, "router draft 0 1 draft 0 1 2 3", roundCase{revise: 1}},
		{"mathematician", paper.ReadyForArXiv, "router draft 0 1 2 draft 0 1 2 3", roundCase{revise: 2}},
		{"editor", paper.ReadyForArXiv, "router draft 0 1 2 3 draft 0 1 2 3", roundCase{revise: 3}},
		{"downgrade", paper.ReadyForArXiv, "router draft 0 1 2 3 draft 0 1 2 3", roundCase{veto: true}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			h := newOfflinePaper(t, tc.first)
			if tc.name == "editor" {
				// Exercise the actual Python mount inventory decoder for every
				// request, including all three role-local priors on rebuttal.
				h.services.actor = func(ctx context.Context, role, family string, req paperRequest) ([]byte, error) {
					cmd := exec.CommandContext(ctx, "python3", "-I", "-B", "-c", `
import pathlib,runpy,sys,tempfile
stage = runpy.run_path('../../scripts/ar-pc-runner.py')['stage']
with tempfile.TemporaryDirectory() as d:
    stage(sys.stdin.buffer.read(), sys.argv[1], pathlib.Path(d))`, role)
					cmd.Stdin = bytes.NewReader(v3Bytes(t, req))
					if b, err := cmd.CombinedOutput(); err != nil {
						t.Fatalf("%s shim rejected request: %v %s", role, err, b)
					}
					return h.actor(ctx, role, family, req)
				}
			}
			code := 0
			if tc.first.archive {
				code = 4
			}
			r := h.run(t, tc.result, code)
			h.expectTrace(t, tc.trace)
			if tc.first.archive {
				requireMissing(t, h, v3Prefix+"c3_review.json", refDir+"EDITOR_AUDIT.md")
			}
			if tc.first.revise != 0 || tc.first.veto {
				if r.Round != 2 || h.hash(v3Prefix+"statement_audit.json") == h.hash(roundDir(2)+"statement_audit.json") || h.hash(refDir+"statement_audit.json") != h.hash(roundDir(2)+"statement_audit.json") {
					t.Fatal("wrong promoted statement audit")
				}
				d := artifact[paper.RebuttalDelta](t, h.Run, v3Prefix+"rebuttal_delta.json")
				before := load(t, h.Path(v3Prefix+"snapshot/paper.tex"))
				diff, err := texDiffSHA256(1, before, load(t, h.Path(texPath)))
				must(t, err)
				if len(d.Entries) != 1 || d.TeXDiffSHA256 != diff || diff == digest(nil) {
					t.Fatalf("invalid rebuttal: %+v", d)
				}
				if tc.first.veto && artifact[paper.ModeDecisionEnvelope](t, h.Run, v3Mode).Decision.DowngradeCount != 1 {
					t.Fatal("editor veto not applied")
				}
			}
			h.put(paperStatePath, []byte(`{"round":100,"next_action":"forged"}`))
			if got := h.run(t, tc.result, code); got != r {
				t.Fatalf("restart changed outcome: %+v -> %+v", r, got)
			}
			h.expectTrace(t, tc.trace)
		})
	}
}

func TestPaperDualContinuation(t *testing.T) {
	t.Parallel() // Each history owns an independent trust tree, run and tool transport.
	h := newOfflinePaper(t, roundCase{mechanical: paper.C0ChkTeXWarn, fatal: "significance"})
	requireMissing(t, h, "06_paper", "07_referee")
	before := map[string]os.FileInfo{}
	digests := map[string]string{}
	freeze := func(names ...string) {
		for _, name := range names {
			st, err := os.Stat(h.Path(name))
			must(t, err)
			before[name], digests[name] = st, h.hash(name)
		}
	}
	rejected := h.run(t, paperRejected, 3)
	if !rejected.Waivable || rejected.RejectedAtContour != 0 {
		t.Fatal(rejected)
	}
	h.expectTrace(t, "router draft 0 draft 0 draft 0")
	freeze(v3Draft, buildPath, v3Contour, v3Prefix+"snapshot/explorer/draft.html", v3Prefix+"checkpoint_01.json", decisionFile(1))
	requireMissing(t, h, htmlPath, v3Prefix+"round_receipt.json", v3Prefix+"c1_review.json", formalistReport)
	for _, outcome := range []string{paper.ReadyForArXiv, paper.ArchiveOnly, paper.AdvanceToContour3} {
		if _, err := PaperOverrideSign(t.Context(), h.override(outcome)); err == nil {
			t.Fatal("C0 authorized", outcome)
		}
	}
	o := h.signOwner(t, paper.AdvanceToPC)
	if o.TargetArtifactSHA256 != h.hash(v3Prefix+"c0_attempt_3.json") {
		t.Fatal("wrong C0 target")
	}
	runCheck(t, h.Run, 6, 0, "")
	rejected = h.run(t, paperRejected, 3)
	if !rejected.Waivable || rejected.RejectedAtContour != 2 {
		t.Fatal(rejected)
	}
	h.expectTrace(t, "router draft 0 draft 0 draft 0 1 2")
	freeze(v3Prefix+"c0_waiver.json", v3Prefix+"checkpoint_02.json", v3Prefix+"checkpoint_03.json", v3Prefix+"checkpoint_04.json", decisionFile(2))
	requireMissing(t, h, htmlPath, v3Prefix+"round_receipt.json", v3Prefix+"c3_review.json", formalistReport)
	o = h.signOwner(t, paper.AdvanceToContour3)
	if o.TargetArtifactSHA256 != h.hash(v3Prefix+"c2_review.json") {
		t.Fatal("wrong C2 target")
	}
	h.run(t, paper.ReadyForArXiv, 0)
	freeze(v3Prefix+"checkpoint_05.json", v3Prefix+"checkpoint_06.json", v3Prefix+"round_receipt.json", decisionFile(3))
	h.run(t, paper.ReadyForArXiv, 0)
	h.expectTrace(t, "router draft 0 draft 0 draft 0 1 2 3")
	for name, old := range before {
		st, err := os.Stat(h.Path(name))
		if err != nil || !os.SameFile(st, old) || h.hash(name) != digests[name] {
			t.Fatal("rewritten history:", name, err)
		}
	}
	for i, event := range []string{"c0_waivable_pause", "c0_waived_advance", "c1_pass", "c2_waivable_pause", "c2_waived_advance", "c3_approve"} {
		cp := artifact[paper.RoundCheckpoint](t, h.Run, fmt.Sprintf("%scheckpoint_%02d.json", v3Prefix, i+1))
		if cp.Event != event {
			t.Fatalf("checkpoint %d: %s", i+1, cp.Event)
		}
	}
	if h.hash(decisionPath) != h.hash(decisionFile(3)) {
		t.Fatal("stale PC decision mirror")
	}
}

func TestPaperOverrideCLI(t *testing.T) {
	h := newOfflinePaper(t, roundCase{fatal: "visual"})
	h.run(t, paperRejected, 3)
	bin := filepath.Join(t.TempDir(), "autoresearcher")
	if out, err := exec.Command("go", "build", "-o", bin, "../../cmd/autoresearcher").CombinedOutput(); err != nil {
		t.Fatal(err, string(out))
	}
	a := artifact[paper.AStarAudit](t, h.Run, v3Prefix+"a_star_audit.json")
	hash := digest(v3Bytes(t, a.Findings[0]))
	for _, tc := range []struct {
		outcome, rationale, hash string
		code                     int
	}{
		{paper.ReadyForArXiv, "Editorial considerations are decisive here.", hash, 2},
		{paper.ArchiveOnly, "", hash, 2},
		{paper.ArchiveOnly, "Editorial considerations are decisive here.", digest(nil), 2},
		{paper.ArchiveOnly, "Editorial considerations are decisive here.", hash, 0},
	} {
		cmd := exec.Command(bin, "paper-override-sign", "--run-dir", h.Dir, "--clearance-policy", h.opts.PolicyPath, "--target-outcome", tc.outcome, "--rationale", tc.rationale, "--finding-sha256", tc.hash, "--json")
		out, err := cmd.CombinedOutput()
		if cmd.ProcessState.ExitCode() != tc.code {
			t.Fatalf("override CLI: %v %s", err, out)
		}
	}
	h.run(t, paper.ArchiveOnly, 4)
	cmd := exec.Command(bin, "paper-run", "--run-dir", h.Dir, "--clearance-policy", h.opts.PolicyPath, "--json")
	out, err := cmd.CombinedOutput()
	if cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != 4 || !bytes.Contains(out, []byte(`"outcome":"ARCHIVE_ONLY"`)) {
		t.Fatalf("terminal CLI resume: %v %s", err, out)
	}

	// Both CLI continuations, then an editor veto. The authorization from
	// d02 must survive a downgrade, redraft and a restart in the next round.
	h = newOfflinePaper(t, roundCase{mechanical: paper.C0ChkTeXWarn, fatal: "visual", veto: true})
	for _, outcome := range []string{paper.AdvanceToPC, paper.AdvanceToContour3} {
		h.run(t, paperRejected, 3)
		cmd = exec.Command(bin, "paper-override-sign", "--run-dir", h.Dir, "--clearance-policy", h.opts.PolicyPath, "--round", "1", "--target-outcome", outcome, "--rationale", h.override(outcome).Rationale, "--json")
		out, err = cmd.CombinedOutput()
		var env paper.OwnerOverrideEnvelope
		if err != nil || novelty.Decode(out, &env) != nil || env.Override.TargetOutcome != outcome {
			t.Fatalf("CLI continuation %s: %v %s", outcome, err, out)
		}
	}
	for _, path := range []string{v3Prefix + "checkpoint_05.json", v3Prefix + "round_receipt.json", modePath, v3Prefix + "rebuttal_delta.json", roundDir(2) + "snapshot"} {
		stop := errors.New("crash after waiver or downgrade")
		h.services.interrupt = func(point string) error {
			if point == "after:"+path {
				return stop
			}
			return nil
		}
		if _, err := paperRunForTest(t.Context(), h); !errors.Is(err, stop) {
			t.Fatalf("crash at %s: %v", path, err)
		}
	}
	h.services.interrupt = nil
	h.run(t, paper.ReadyForArXiv, 0)
	if d := artifact[paper.PCDecision](t, h.Run, decisionFile(3)); d.Round != 2 || d.AuthorizingWaiverSHA256 != h.hash(v3Prefix+"c2_waiver.json") {
		t.Fatal(d)
	}
	h.expectTrace(t, "router draft 0 draft 0 draft 0 1 2 3 draft 0 1 2 3")
}

func TestPaperRebuttalExhaustionAndRestart(t *testing.T) {
	for c := 1; c <= 3; c++ {
		t.Run(fmt.Sprint(c), func(t *testing.T) {
			t.Parallel()
			revise := roundCase{revise: c}
			h := newOfflinePaper(t, revise, revise, revise)
			stop := errors.New("simulated restart after handoff")
			for n := 1; n < 3; n++ {
				name := roundDir(n) + "round_receipt.json"
				h.services.interrupt = func(point string) error {
					if point == "after:"+name {
						return stop
					}
					return nil
				}
				if _, err := paperRunForTest(t.Context(), h); !errors.Is(err, stop) {
					t.Fatalf("round %d restart: %v", n, err)
				}
				if artifact[paper.RoundReceipt](t, h.Run, name).NextAction != "rebuttal" {
					t.Fatal("invalid handoff")
				}
				requireMissing(t, h, decisionFile(1), roundDir(n)+"rebuttal_delta.json")
			}
			h.services.interrupt = nil
			r := h.run(t, paperRejected, 3)
			if r.Round != 3 || r.RejectedAtContour != c || r.Waivable != (c == 3) {
				t.Fatal(r)
			}
			trace := "router" + strings.Repeat([]string{"", " draft 0 1", " draft 0 1 2", " draft 0 1 2 3"}[c], 3)
			h.expectTrace(t, trace)
			d := artifact[paper.PCDecision](t, h.Run, decisionFile(1))
			if len(d.PromotedSHA256) != 0 || d.ExplorerHTMLSHA256 != "" || d.RoundReceiptSHA256 == "" {
				t.Fatal(d)
			}
			requireMissing(t, h, htmlPath, refDir+"statement_audit.json", roundsDir+"/r4")
			if h.run(t, paperRejected, 3) != r {
				t.Fatal("restart rewrote exhaustion")
			}
			h.expectTrace(t, trace)
			if c == 3 {
				h.signOwner(t, paper.ReadyForArXiv)
				h.run(t, paper.ReadyForArXiv, 0)
			} else if _, err := PaperOverrideSign(t.Context(), h.override(paper.ArchiveOnly)); err == nil {
				t.Fatal("waived soundness")
			}
		})
	}
}

func TestPaperFinalRoundUnresolvedPrior(t *testing.T) {
	for _, tc := range []struct {
		name string
		c    int
		last roundCase
	}{
		{"request-changes", 1, roundCase{revise: 1, changeStatement: func(a *paper.StatementAudit) {
			a.Verdict = "REQUEST_CHANGES"
			a.PriorFindingResolutions[0].Status = paper.Open
		}}},
		{"mathematician", 2, roundCase{revise: 2, changeAStar: func(a *paper.AStarAudit) {
			a.PriorFindingResolutions[0].Status = paper.Regressed
		}}},
		{"editor", 3, roundCase{revise: 3, changeEditor: func(a *paper.EditorAudit) {
			a.PriorFindingResolutions[0].Status = paper.Open
		}}},
		{"downgrade", 3, roundCase{veto: true, changeEditor: func(a *paper.EditorAudit) {
			a.PriorFindingResolutions[0].Status = paper.Regressed
		}}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			h := newOfflinePaper(t, roundCase{revise: tc.c}, tc.last)
			h.opts.MaxRounds = 2
			r := h.run(t, paperRejected, 3)
			cp := fmt.Sprintf("%scheckpoint_%02d.json", roundDir(2), tc.c+1)
			receipt := roundDir(2) + "round_receipt.json"
			if got := artifact[paper.RoundCheckpoint](t, h.Run, cp).Event; got != fmt.Sprintf("c%d_exhausted", tc.c) {
				t.Fatal(got)
			}
			rr := artifact[paper.RoundReceipt](t, h.Run, receipt)
			if rr.NextAction != "terminal" || rr.CheckpointSHA256 != h.hash(cp) {
				t.Fatal(rr)
			}
			d := artifact[paper.PCDecision](t, h.Run, decisionFile(1))
			if d.Outcome != paperRejected || d.RejectedAtContour != tc.c || d.RoundReceiptSHA256 != h.hash(receipt) || d.Waivable || r.Waivable || r.DecisionSHA256 != h.hash(decisionFile(1)) {
				t.Fatal(d, r)
			}
			if h.run(t, paperRejected, 3) != r {
				t.Fatal("restart changed exhaustion")
			}
		})
	}
	t.Run("approval-still-blocked", func(t *testing.T) {
		h := newOfflinePaper(t, roundCase{revise: 3}, roundCase{changeEditor: func(a *paper.EditorAudit) {
			a.PriorFindingResolutions[0].Status = paper.Open
		}})
		h.opts.MaxRounds = 2
		if _, err := paperRunForTest(t.Context(), h); err == nil || !strings.Contains(err.Error(), "unresolved prior finding") {
			t.Fatalf("approval with open prior: %v", err)
		}
		requireMissing(t, h, decisionFile(1), roundDir(2)+"c3_review.json")
	})
}

func TestPaperDowngradeBudget(t *testing.T) {
	for _, tc := range []struct {
		name          string
		first, second roundCase
		round         int
	}{
		{"second-veto", roundCase{veto: true}, roundCase{veto: true}, 2},
		{"not-lower", roundCase{veto: true, changeEditor: func(a *paper.EditorAudit) { a.DowngradeTo = paper.FullProof }}, roundCase{}, 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			h := newOfflinePaper(t, tc.first, tc.second)
			r := h.run(t, paperRejected, 3)
			if r.Waivable || r.Round != tc.round || r.RejectedAtContour != 3 {
				t.Fatal(r)
			}
			if _, err := PaperOverrideSign(t.Context(), h.override(paper.ReadyForArXiv)); err == nil {
				t.Fatal("illegal veto was overrideable")
			}
			h.run(t, paperRejected, 3)
			h.expectTrace(t, "router"+strings.Repeat(" draft 0 1 2 3", tc.round))
		})
	}
	h := newOfflinePaper(t, roundCase{veto: true})
	h.opts.MaxRounds = 1
	r := h.run(t, paperRejected, 3)
	if !r.Waivable || r.Round != 1 || r.RejectedAtContour != 3 {
		t.Fatal(r)
	}
	h.opts.MaxRounds = 3
	if h.run(t, paperRejected, 3) != r {
		t.Fatal("changed budget reopened terminal round")
	}
	h.signOwner(t, paper.ArchiveOnly)
	h.run(t, paper.ArchiveOnly, 4)
}

func TestPaperNonwaivableMechanicalExhaustion(t *testing.T) {
	for _, code := range []paper.Contour0Code{paper.C0LaTeXCompileError, paper.C0LaTeXOverfullMajor, paper.C0LaTeXUndefRef, paper.C0ChkTeXError, paper.C0BibPhantom, paper.C0RasterPDF, paper.C0RasterTeX, paper.C0DefenseInvalid, paper.C0TableUnauthorizedProducer, paper.C0SecretLeak} {
		t.Run(string(code), func(t *testing.T) {
			t.Parallel()
			h := newOfflinePaper(t, roundCase{mechanical: code})
			switch code {
			case paper.C0BibPhantom:
				h.cases[0].defect = "phantom"
			case paper.C0SecretLeak:
				h.cases[0].defect = "secret"
				h.opts.CredentialsEnv = filepath.Join(t.TempDir(), "credentials.env")
				must(t, os.WriteFile(h.opts.CredentialsEnv, []byte("OPENALEX_API_KEY=private+registry-fixture\n"), 0600))
			case paper.C0RasterTeX:
				h.mutateDraft = func(f map[string][]byte) {
					f["paper.tex"] = bytes.Replace(f["paper.tex"], []byte("diagram.pdf"), []byte("diagram.png"), 1)
				}
			case paper.C0DefenseInvalid:
				h.mutateDraft = func(f map[string][]byte) { f["DEFENSE_RU.md"] = []byte("## 1. Задача") }
			case paper.C0TableUnauthorizedProducer:
				h.mutateDraft = func(f map[string][]byte) {
					f["paper.tex"] = append(f["paper.tex"], `\begin{table}\label{tab:custom}\begin{tabular}{l}a\\\end{tabular}\end{table}`...)
				}
			}
			r := h.run(t, paperRejected, 3)
			if r.Waivable || r.RejectedAtContour != 0 {
				t.Fatal(r)
			}
			a := artifact[paper.Contour0AttemptReceipt](t, h.Run, v3Prefix+"c0_attempt_3.json")
			if len(a.Findings) == 0 || a.Findings[0].Code != code {
				t.Fatalf("unexpected failure: %+v", a.Findings)
			}
			h.run(t, paperRejected, 3)
			h.expectTrace(t, "router draft 0 draft 0 draft 0")
			requireMissing(t, h, v3Prefix+"snapshot", v3Prefix+"c1_review.json", v3Contour, htmlPath)
			if _, err := PaperOverrideSign(t.Context(), h.override(paper.AdvanceToPC)); err == nil {
				t.Fatal("signed nonwaivable C0")
			}
		})
	}
}

func TestPaperOwnerMatrixAndTerminalPromotion(t *testing.T) {
	for _, category := range []string{"math", "scope", "defense", "novelty", "visual", "significance"} {
		t.Run(category, func(t *testing.T) {
			t.Parallel()
			h := newOfflinePaper(t, roundCase{fatal: category})
			r := h.run(t, paperRejected, 3)
			h.expectTrace(t, "router draft 0 1 2")
			want := slices.Contains([]string{"novelty", "visual", "significance"}, category)
			if r.Waivable != want || r.RejectedAtContour != 2 {
				t.Fatal(r)
			}
			if _, err := PaperOverrideSign(t.Context(), h.override(paper.ReadyForArXiv)); err == nil {
				t.Fatal("owner skipped the editor")
			}
			if !want {
				for _, outcome := range []string{paper.ArchiveOnly, paper.AdvanceToContour3} {
					if _, err := PaperOverrideSign(t.Context(), h.override(outcome)); err == nil {
						t.Fatal("waived soundness", category)
					}
				}
				return
			}
			d := h.hash(decisionFile(1))
			o := h.signOwner(t, paper.ArchiveOnly)
			if o.TargetArtifactSHA256 != d || len(o.OverriddenFindings) != 1 || o.OverriddenFindings[0].FindingCode != category {
				t.Fatal(o)
			}
			if _, err := PaperOverrideSign(t.Context(), h.override(paper.AdvanceToContour3)); err == nil {
				t.Fatal("second waiver for one rejection")
			}
			result := h.run(t, paper.ArchiveOnly, 4)
			if h.hash(decisionPath) != d || h.hash(decisionFile(1)) != d || result.OwnerOverrideSHA256 != h.hash(ownerOverridePath) {
				t.Fatal("mutated terminal rejection")
			}
			requireMissing(t, h, decisionFile(2), refDir+"c3_review.json", v3Prefix+"c2_waiver.json")
			h.run(t, paper.ArchiveOnly, 4)
			h.expectTrace(t, "router draft 0 1 2")
		})
	}
}

func TestPaperStage5FirstAndDraftPause(t *testing.T) {
	h := newOfflinePaper(t)
	receipt := load(t, h.Path(auditPath))
	h.put(auditPath, []byte("{}"))
	if _, err := paperRunForTest(t.Context(), h); err == nil || !strings.Contains(err.Error(), "stage 5") {
		t.Fatalf("Stage 5: %v", err)
	}
	requireMissing(t, h, "06_paper", "07_referee")
	h.put(auditPath, receipt)
	if _, err := PaperOverrideSign(t.Context(), h.override(paper.ArchiveOnly)); err == nil {
		t.Fatal("signed a Stage 5-only run")
	}
	requireMissing(t, h, "06_paper", "07_referee")
	h.opts.StopAfterDraft = true
	h.run(t, paperDrafted, 0)
	h.expectTrace(t, "router draft 0")
	runCheck(t, h.Run, 6, 0, "")
	if h.hash(v3Draft) != h.hash(htmlPath) {
		t.Fatal("missing draft index")
	}
	requireMissing(t, h, decisionPath, v3Prefix+"c1_review.json", paperLockPath)
	frozen := h.hash(v3Draft)
	h.opts.StopAfterDraft = false
	h.put(paperLockPath, []byte("2147483647\n"))
	must(t, os.Remove(h.Path(paperStatePath)))
	h.run(t, paper.ReadyForArXiv, 0)
	h.expectTrace(t, "router draft 0 1 2 3")
	if frozen != h.hash(v3Draft) || frozen == h.hash(htmlPath) {
		t.Fatal("mutable draft or stale index")
	}
}

func TestPaperLockAndScope(t *testing.T) {
	h := newOfflinePaper(t)
	root, err := openDir(h.Dir)
	must(t, err)
	defer root.Close()
	must(t, paperMkdir(root, "06_paper"))
	release, err := lockPaper(root)
	must(t, err)
	if _, err := paperRunForTest(t.Context(), h); err == nil {
		t.Fatal("stole live lock")
	}
	release()
	must(t, os.Symlink("../"+auditPath, h.Path(paperLockPath)))
	if _, err := paperRunForTest(t.Context(), h); err == nil {
		t.Fatal("followed lock symlink")
	}
	must(t, os.Remove(h.Path(paperLockPath)))
	must(t, os.Symlink("01_intake", h.Path("07_referee")))
	if _, err := paperRunForTest(t.Context(), h); err == nil {
		t.Fatal("followed stage alias")
	}
	requireMissing(t, h, "01_intake/rounds", paperLockPath)
	h.expectTrace(t, "")
}

func TestPaperCrashRecovery(t *testing.T) {
	t.Parallel()
	// Stop once on either side of each append/commit. Each new controller
	// starts without in-memory state and must not repurchase a signed review.
	h := newOfflinePaper(t)
	stopped := errors.New("simulated abrupt stop")
	var cuts []string
	for _, name := range []string{profilePath, modePath, texPath, v3Prefix + "c0_attempt_1.json", draftPath, buildPath, contour0Path, v3Prefix + "snapshot", v3Prefix + "checkpoint_01.json",
		v3Prefix + "FORMALIST_AUDIT.md", v3Prefix + "statement_audit.json", v3Prefix + "c1_review.json", v3Prefix + "checkpoint_02.json", v3Prefix + "c2_review.json", v3Prefix + "checkpoint_03.json", v3Prefix + "c3_review.json", v3Prefix + "checkpoint_04.json", htmlPath, refDir + "FORMALIST_AUDIT.md", refDir + "statement_audit.json", v3Prefix + "round_receipt.json", decisionFile(1), decisionPath} {
		cuts = append(cuts, "before:"+name, "after:"+name)
	}
	for _, cut := range cuts {
		h.services.interrupt = func(point string) error {
			if point == cut {
				return stopped
			}
			return nil
		}
		if _, err := paperRunForTest(t.Context(), h); !errors.Is(err, stopped) {
			t.Fatalf("%s: %v (trace %v)", cut, err, h.trace)
		}
	}
	h.services.interrupt = nil
	h.run(t, paper.ReadyForArXiv, 0)
	var pc []string
	for _, s := range h.trace {
		if s != "0" && s != "router" {
			pc = append(pc, s)
		}
	}
	if strings.Join(pc, " ") != "draft 1 2 3" {
		t.Fatalf("repeated work on restart: %v", h.trace)
	}
}

func TestPaperRejectsBadEvidenceBeforeAdvancing(t *testing.T) {
	for _, tc := range []struct {
		name, reason, trace string
		first               roundCase
	}{
		{"citation", "semantic_status", "router draft 0 1", roundCase{changeStatement: func(a *paper.StatementAudit) { a.CitationSemantics[0].SemanticStatus = "unsupported" }}},
		{"omitted-theorem", "omitted mandatory", "router draft 0 1", roundCase{changeStatement: func(a *paper.StatementAudit) { a.Entries = nil }}},
		{"vacuous", "vacuousness_witness", "router draft 0 1", roundCase{changeStatement: func(a *paper.StatementAudit) { a.Entries[0].VacuousnessWitness = "" }}},
		{"duplicate", "duplicate", "router draft 0 1 2", roundCase{revise: 2, changeAStar: func(a *paper.AStarAudit) { a.Findings = append(a.Findings, a.Findings[0]) }}},
		{"bad-archive", "AD-01", "router draft 0 1 2", roundCase{archive: true, fatal: "scope"}},
		{"router-prover", "unbound initial", "router", roundCase{}},
		{"same-family", "family independence", "router draft 0 1 2", roundCase{}},
		{"same-session", "duplicate PC session", "router draft 0 1", roundCase{}},
		{"structured", "structured_output_sha256", "router draft 0 1", roundCase{}},
		{"report", "report_sha256", "router draft 0 1", roundCase{}},
		{"signature", "Ed25519", "router draft 0 1", roundCase{}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			h := newOfflinePaper(t, tc.first)
			h.mutate = func(role string, out *paperResponse) {
				if role == "router" {
					if tc.name == "router-prover" {
						d := h.mode
						d.Family, d.Model = h.P.ProverFamily, h.P.ProverModel
						out.Structured = string(v3Bytes(t, d))
						out.Envelope = v3Bytes(t, paper.ModeDecisionEnvelope{Decision: d, Signature: h.sign(novelty.V3ModeDecision, d)})
					}
					return
				}
				var env paper.PCReviewEnvelope
				must(t, novelty.Decode(out.Envelope, &env))
				switch tc.name {
				case "same-family":
					env.Family, env.Model = "openai", v3OpenAI
				case "same-session":
					env.SessionID = "router"
				case "structured":
					out.Structured += "\n"
				case "report":
					out.Report += "replaced"
				}
				env.Signature = h.sign(novelty.V3PCReview, env)
				if tc.name == "signature" {
					env.Signature[0] ^= 1
				}
				out.Envelope = v3Bytes(t, env)
			}
			if _, err := paperRunForTest(t.Context(), h); err == nil || !strings.Contains(err.Error(), tc.reason) {
				t.Fatalf("expected %s, got %v", tc.reason, err)
			}
			h.expectTrace(t, tc.trace)
			requireMissing(t, h, decisionPath, htmlPath, formalistReport, v3Prefix+"round_receipt.json")
		})
	}
}

func TestPaperReconciliationAcrossSkippedContours(t *testing.T) {
	h := newOfflinePaper(t, roundCase{revise: 3}, roundCase{revise: 1})
	h.run(t, paper.ReadyForArXiv, 0)
	h.expectTrace(t, "router draft 0 1 2 3 draft 0 1 draft 0 1 2 3")
	a := artifact[paper.EditorAudit](t, h.Run, roundDir(3)+"editor_audit.json")
	if len(a.PriorFindingResolutions) != 1 || a.PriorFindingResolutions[0].PriorRound != 1 {
		t.Fatal(a)
	}
	for c := 1; c <= 3; c++ {
		t.Run(fmt.Sprintf("omitted-C%d", c), func(t *testing.T) {
			t.Parallel()
			h := newOfflinePaper(t, roundCase{revise: c}, roundCase{
				changeStatement: func(a *paper.StatementAudit) { a.PriorFindingResolutions = nil },
				changeAStar:     func(a *paper.AStarAudit) { a.PriorFindingResolutions = nil },
				changeEditor:    func(a *paper.EditorAudit) { a.PriorFindingResolutions = nil },
			})
			if _, err := paperRunForTest(t.Context(), h); err == nil || !strings.Contains(err.Error(), "prior_finding_resolutions") {
				t.Fatalf("omission not rejected: %v", err)
			}
			requireMissing(t, h, decisionPath, roundDir(2)+contours[c].review)
		})
	}
}

func TestPaperTamperedDurableHistory(t *testing.T) {
	t.Parallel()
	h := newOfflinePaper(t, roundCase{revise: 1})
	h.run(t, paper.ReadyForArXiv, 0)
	trace := strings.Join(h.trace, " ")
	for _, name := range []string{v3Prefix + "snapshot/pages/page-01.png", v3Prefix + "snapshot/DEFENSE_RU.md", v3Prefix + "rebuttal_delta.json", v3Prefix + "checkpoint_02.json", roundDir(2) + "c0_attempt_1.json", roundDir(2) + "round_receipt.json", decisionFile(1), decisionPath, buildPath, v3Figure, pdfPath, defensePath, "06_paper/pages/page-01.png", htmlPath} {
		old := load(t, h.Path(name))
		h.put(name, []byte("substituted"))
		if _, err := paperRunForTest(t.Context(), h); err == nil {
			t.Fatalf("accepted tampered %s", name)
		}
		if string(load(t, h.Path(name))) != "substituted" {
			t.Fatalf("overwrote altered %s", name)
		}
		h.put(name, old)
	}
	h.expectTrace(t, trace)
}

func TestPaperOwnerSigningChecksEntirePrefix(t *testing.T) {
	t.Parallel()
	h := newOfflinePaper(t, roundCase{mechanical: paper.C0LaTeXOverfullMicro, fatal: "novelty"})
	h.run(t, paperRejected, 3)
	for _, name := range []string{auditPath, v3Prefix + "snapshot/claim_map.json", v3Prefix + "c0_attempt_3.json", v3Prefix + "checkpoint_01.json", decisionFile(1), decisionPath, v3Draft} {
		b := load(t, h.Path(name))
		h.put(name, []byte("{}"))
		if _, err := PaperOverrideSign(t.Context(), h.override(paper.AdvanceToPC)); err == nil {
			t.Fatalf("waived changed %s", name)
		}
		requireMissing(t, h, v3Prefix+"c0_waiver.json")
		h.put(name, b)
	}
	h.signOwner(t, paper.AdvanceToPC)
	h.run(t, paperRejected, 3)
	h.signOwner(t, paper.ArchiveOnly)
	env := artifact[paper.OwnerOverrideEnvelope](t, h.Run, ownerOverridePath)
	old := load(t, h.Path(ownerOverridePath))
	env.OwnerSignature[0] ^= 1
	h.json(ownerOverridePath, env)
	if _, err := paperRunForTest(t.Context(), h); err == nil || !strings.Contains(err.Error(), "owner override Ed25519") {
		t.Fatalf("forged override: %v", err)
	}
	requireMissing(t, h, htmlPath, refDir+"c1_review.json", v3Prefix+"round_receipt.json")
	h.put(ownerOverridePath, old)
	h.run(t, paper.ArchiveOnly, 4)
}

func TestAroBenchAdmissionThroughStage7(t *testing.T) {
	testAroBenchRoute(t, "2026-12-ellipsoidal", false) // match ProblemID alone
}

func TestAroBenchMixedIdentifierPrecedence(t *testing.T) {
	testAroBenchRoute(t, "2026-12-star-convex-aro2", true)
}

func testAroBenchRoute(t *testing.T, id string, repair bool) {
	t.Helper()
	r := aroRun(t, id)
	prob, err := admission.LoadProblem(r.Dir)
	must(t, err)
	manifest, err := prob.ToCandidateManifest()
	must(t, err)
	if prob.RunID != id || manifest.Track != "track4" || manifest.DomainProfile != "optimization" || manifest.ProblemID != "btn-aro2-ellipsoidal-aarc" {
		t.Fatal("not an admitted optimization identity", prob)
	}
	f := paperFixtureForRun(t, r, "")
	must(t, os.Remove(f.Path(v3Profile)))
	must(t, os.Remove(f.Path("06_paper")))
	h := offlinePaperFor(t, f)
	tex, m := aroTable()
	raw := v3Bytes(t, m)
	calls, drafts := 0, 0
	h.services.tools.VenvSitePackages = t.TempDir()
	h.services.tools.Run = func(ctx context.Context, dir string, argv []string) (paper.ToolOutput, error) {
		cmd := argv[slices.Index(argv, "--")+1:]
		if cmd[0] != "python3" {
			return h.tool(ctx, dir, argv)
		}
		calls++
		want := []string{"python3", "-B"}
		if calls%2 == 0 {
			want = append(want, "-O")
		}
		want = append(want, paper.AroBenchScript, "--emit-table-metrics", "table_metrics.json")
		if !slices.Equal(cmd, want) || digest(load(t, filepath.Join(dir, paper.AroBenchScript))) != m.Digest {
			t.Fatalf("wrong oracle replay %d: %v", calls, cmd)
		}
		return paper.ToolOutput{}, os.WriteFile(filepath.Join(dir, "table_metrics.json"), raw, 0600)
	}
	h.services.actor = func(ctx context.Context, role, family string, req paperRequest) ([]byte, error) {
		if role == "drafter" {
			drafts++
			if calls != 2*drafts || !strings.Contains(req.Task, `\label{tab:aro-bench}`) || !strings.Contains(req.Task, string(raw)) || strings.Contains(req.Task, "builtin_go") {
				t.Fatalf("draft %d did not use the cached ARO oracle (%d executions)", drafts, calls)
			}
		}
		return h.actor(ctx, role, family, req)
	}
	h.mutateDraft = func(files map[string][]byte) {
		table := tex
		if repair && drafts == 1 {
			table = strings.Replace(tex, "179.5000", "999.0000", 1)
		}
		files["paper.tex"] = bytes.Replace(files["paper.tex"], []byte(`\end{document}`), []byte(table+`\end{document}`), 1)
	}
	h.run(t, paper.ReadyForArXiv, 0)
	wantDrafts := 1
	if repair {
		wantDrafts++
	}
	if drafts != wantDrafts || calls != 2+2*drafts {
		t.Fatalf("want one draft replay pair plus one pair per attempt; drafts=%d calls=%d", drafts, calls)
	}
	checkAroBenchSeal(t, h, raw)
}

func checkAroBenchSeal(t *testing.T, h *offlinePaper, raw []byte) {
	t.Helper()
	build := artifact[paper.BuildMetaV2](t, h.Run, buildPath)
	records := artifact[paper.Contour0Envelope](t, h.Run, v3Contour).Receipt.TableReplays
	want := paper.TableCheckV2{Authority: paper.AroBenchOracle, Label: "tab:aro-bench", Producer: "aro-bench",
		ProducerScript: "scripts/ar-aro-bench.py", ScriptSHA256: paper.AroBenchScriptSHA256, MetricsPath: v3Metrics, MetricsSHA256: digest(raw)}
	if !slices.Equal(build.TableChecks, []paper.TableCheckV2{want}) || !bytes.Equal(load(t, h.Path(v3Metrics)), raw) || len(records) != 1 {
		t.Fatal("incorrect sealed oracle", build.TableChecks, records)
	}
	if records[0].Authority != paper.AroBenchOracle || records[0].OptimizedMetricsSHA256 != digest(raw) || records[0].MetricsSHA256 != digest(raw) {
		t.Fatal("missing dual replay binding", records)
	}
	// Stage 1 requires a workspace boundary and Stage 2 rechecks both public
	// registries. Supply only those data files, no checkout, script or Python.
	workspace := t.TempDir()
	for _, name := range []string{"research/v6/do_not_duplicate_2026_12.json", "domains/ogu_aro/graveyard_witnesses/registry.json"} {
		dest := filepath.Join(workspace, name)
		must(t, os.MkdirAll(filepath.Dir(dest), 0700))
		must(t, os.WriteFile(dest, load(t, filepath.Join("../..", name)), 0600))
	}
	t.Chdir(workspace)
	t.Setenv("PATH", t.TempDir())
	runCheck(t, h.Run, 7, 0, "")
	runCheck(t, h.Run, 7, 0, archive(t, h.Run, h.P.TargetDecl))
}

func TestAroBenchSelection(t *testing.T) {
	tex, m := aroTable()
	if site := os.Getenv("AR_TEST_ARO_SITE_PACKAGES"); site != "" {
		t.Run("host-bwrap", func(t *testing.T) {
			live, err := paper.RunAroBench(t.Context(), paper.ToolOptions{VenvSitePackages: site})
			must(t, err)
			must(t, tablecheck.Check(tex, *live))
			raw := v3Bytes(t, live)
			if !bytes.Equal(raw, v3Bytes(t, m)) {
				t.Fatal("host oracle differs from the offline process fixture")
			}
			t.Logf("dual HiGHS replay: %d bytes, SHA-256 %s", len(raw), digest(raw))
		})
	}
	valid := admission.Problem{Track: "track4", DomainProfile: "optimization", RunID: "case4-ARO-moonshot"}
	checks := paperTables([]byte(tex), valid)
	if len(checks) != 1 || checks[0].Authority != paper.AroBenchOracle {
		t.Fatal(checks)
	}
	for _, prob := range []admission.Problem{
		{DomainProfile: "optimization", ProblemID: "parabolic-gd"},
		{DomainProfile: "optimization", RunID: "btn-std1-conic-aarc"},
		{DomainProfile: "optimization", ProblemID: "wave3a-quasar-gd"},
		{DomainProfile: "optimization", RunID: "aromatic"},
		{DomainProfile: "bsu-control", ProblemID: "btn-aro2-ellipsoidal-aarc"},
	} {
		r := &run{problem: prob}
		p := &paperFactory{pcHistory: &pcHistory{run: r}}
		got, err := p.draftOracle(&strings.Builder{})
		must(t, err)
		if got != nil || paperTables([]byte(tex), prob)[0].Authority == paper.AroBenchOracle || r.authorizeOracle(checks[0], m) == nil {
			t.Fatal("selected ARO for", prob)
		}
	}
	r := &run{problem: valid}
	must(t, r.authorizeOracle(checks[0], m))
	for _, field := range []string{"path", "producer", "metrics producer", "metrics digest", "coordinated digest"} {
		c, metrics := checks[0], m
		switch field {
		case "path":
			c.ProducerScript = admission.ScriptPath
		case "producer":
			c.Producer = "star-convex"
		case "metrics producer":
			metrics.Producer = "grid"
		case "metrics digest":
			metrics.Digest = digest(nil)
		case "coordinated digest":
			metrics.Digest, c.ScriptSHA256 = digest(nil), digest(nil)
		}
		if err := r.authorizeOracle(c, metrics); err == nil {
			t.Fatal("authorized altered", field)
		}
	}
}

func TestAroBenchDraftFailsClosed(t *testing.T) {
	for _, defect := range []string{"dependency", "optimized bytes", "digest", "producer", "scalar"} {
		t.Run(defect, func(t *testing.T) {
			r := &run{problem: admission.Problem{DomainProfile: "optimization", RunID: "bsu-t1-noisy-adr-aro"}}
			p := &paperFactory{ctx: t.Context(), pcHistory: &pcHistory{run: r}, opts: PaperOptions{VenueProfile: "formal-math"}}
			p.tools.LookPath = func(name string) (string, error) { return name, nil }
			p.tools.VenvSitePackages = t.TempDir()
			p.tools.Run = func(_ context.Context, dir string, argv []string) (paper.ToolOutput, error) {
				_, m := aroTable()
				switch defect {
				case "dependency":
					return paper.ToolOutput{ExitCode: 2}, nil
				case "digest":
					m.Digest = digest(nil)
				case "producer":
					m.Producer = "grid"
				case "scalar":
					m.Scalars = []tablecheck.Scalar{{Name: "extra"}}
				case "optimized bytes":
					if slices.Contains(argv, "-O") {
						m.Tables[0].Cells[3].Expected = "99.0000"
					}
				}
				return paper.ToolOutput{}, os.WriteFile(filepath.Join(dir, "table_metrics.json"), v3Bytes(t, m), 0600)
			}
			if task, err := p.paperTask(drafterRole, nil); err == nil || !strings.Contains(err.Error(), "ARO draft oracle") || task != "" || p.aroMetrics != nil {
				t.Fatalf("failed oracle fell back to builtin: %v", err)
			}
		})
	}
}

func TestPaperBuiltinOracleAndRepair(t *testing.T) {
	h := newOfflinePaper(t)
	data := load(t, "../tablecheck/testdata/bsu_t1.tex")
	h.mutateDraft = func(files map[string][]byte) {
		tables := data
		if len(h.trace) == 2 {
			tables = bytes.Replace(data, []byte("0.125 & 2.5"), []byte("0.126 & 2.5"), 1)
		}
		files["paper.tex"] = bytes.Replace(files["paper.tex"], []byte(`\end{document}`), append(bytes.Clone(tables), `\end{document}`...), 1)
	}
	h.run(t, paper.ReadyForArXiv, 0)
	h.expectTrace(t, "router draft 0 draft 0 1 2 3")
	a := artifact[paper.Contour0AttemptReceipt](t, h.Run, v3Prefix+"c0_attempt_1.json")
	if len(a.Findings) != 1 || a.Findings[0].Code != paper.C0TableCheckFail {
		t.Fatal(a)
	}
	sealed := artifact[paper.BuildMetaV2](t, h.Run, buildPath)
	if len(sealed.TableChecks) != 3 || sealed.TableChecks[0].Producer != "bsu-t1-noisy-adr" || sealed.TableChecks[0].Authority != paper.BuiltinGo {
		t.Fatal(sealed.TableChecks)
	}
}

func TestPaperShimConfinement(t *testing.T) {
	trust := t.TempDir()
	must(t, os.Chmod(trust, 0700))
	install := func(sub string) string {
		must(t, os.Mkdir(filepath.Join(trust, sub), 0700))
		name := filepath.Join(trust, sub, "pc-a_star-anthropic")
		must(t, os.WriteFile(name, []byte("not executed"), 0700))
		return name
	}
	install("bin")
	if _, err := paperShim(trust, "a_star", "anthropic"); err == nil {
		t.Fatal("accepted bin-only shim")
	}
	name := install("runners")
	deepseek := filepath.Join(trust, "runners", "pc-router-deepseek")
	must(t, os.WriteFile(deepseek, []byte("not executed"), 0700))
	if path, err := paperShim(trust, "router", "deepseek"); err != nil || path != deepseek {
		t.Fatal(path, err)
	}
	if path, err := paperShim(trust, "a_star", "anthropic"); err != nil || path != name {
		t.Fatal(path, err)
	}
	must(t, os.Symlink(name, filepath.Join(trust, "runners", "pc-formalist-google")))
	if _, err := paperShim(trust, "formalist", "google"); err == nil {
		t.Fatal("accepted shim symlink")
	}
	if _, err := paperShim(trust, "../a_star", "anthropic"); err == nil {
		t.Fatal("unconfined route")
	}
}

func TestPaperTransportSanitizesStderr(t *testing.T) {
	trust := t.TempDir()
	must(t, os.Chmod(trust, 0700))
	must(t, os.Mkdir(filepath.Join(trust, "runners"), 0700))
	shim := filepath.Join(trust, "runners", "pc-formalist-google")
	const base = "PC transport failed for formalist/google: exit status 2"
	const safe = "paper transport failed: transcript-io"
	for _, tc := range []struct{ stderr, want string }{
		{" \t" + safe + "\n", base + ": " + safe},
		{"paper transport failed\n", base + ": paper transport failed"},
		{"private-value", base},
		{safe + "\nprivate-value", base},
		{safe + "/private-value", base},
		{safe + strings.Repeat(" ", 256) + "private-value", base},
	} {
		script := "#!/bin/sh\nprintf '%s' '" + tc.stderr + "' >&2\nexit 2\n"
		must(t, os.WriteFile(shim, []byte(script), 0700))
		_, err := installedPaperActor(trust)(t.Context(), "formalist", "google", paperRequest{})
		if err == nil || err.Error() != tc.want {
			t.Fatalf("got %v, want %q", err, tc.want)
		}
	}
}

func TestPaperActorRequiresTrustedFamily(t *testing.T) {
	p := &paperFactory{pcHistory: &pcHistory{run: &run{}}, q: &roundReplay{}}
	p.problem.ProverFamily, p.problem.RefereeFamily = "google", "unregistered"
	p.q.reviews[1] = &pcReview{env: paper.PCReviewEnvelope{Family: "openai"}}
	p.policy.RedTeamPubs = map[string][]byte{"anthropic": {1}}
	if _, family := p.actor(2); family != "anthropic" {
		t.Fatal("expected trusted independent fallback, got", family)
	}
	p.policy.RedTeamPubs = nil
	p.problem.ReviewerFamily = "openai"
	if _, family := p.actor(2); family != "" {
		t.Fatal("routed without a trusted independent family:", family)
	}
}

func TestPaperPreflightAndUntrustedStaging(t *testing.T) {
	h := newOfflinePaper(t)
	h.services.tools.LookPath = func(string) (string, error) { return "", fs.ErrNotExist }
	if _, err := paperRunForTest(t.Context(), h); !errors.Is(err, paper.ErrMissingTool) {
		t.Fatalf("preflight: %v", err)
	}
	h.expectTrace(t, "")
	for _, name := range []string{"figure_inputs/plot.jpg", "../01_intake/Challenge.lean", "build_tables.py", "figure_inputs/x/../../file.pdf"} {
		h := newOfflinePaper(t)
		h.mutateDraft = func(files map[string][]byte) { files[name] = []byte("unsafe") }
		if _, err := paperRunForTest(t.Context(), h); err == nil {
			t.Fatal("accepted staged file", name)
		}
		requireMissing(t, h, texPath, defensePath, claimsPath, v3Prefix+"c0_attempt_1.json")
		h.expectTrace(t, "router draft")
	}
}
