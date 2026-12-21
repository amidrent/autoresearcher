package paper

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/rand"
	"errors"
	"net/http"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/tablecheck"
)

func testWire(t *testing.T, v any) []byte {
	t.Helper()
	b, err := novelty.Canonical(v)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func mechanicalFixture(t *testing.T) (*os.Root, MechanicalOptions, *fixtureTools) {
	t.Helper()
	root := bibRoot(t)
	tools := fakeTools(t, root)
	audit := []byte(`{"status":"verified"}`)
	putTest(t, root, auditFile, audit)
	profile := ProofProfile{SchemaVersion: ProofProfileSchema, AuditReceiptSHA256: sumBytes(audit), TargetDecl: defenseTarget}
	putTest(t, root, profileFile, testWire(t, profile))
	putTest(t, root, claimFile, []byte(`{"schema_version":"ar.claim_map.v1"}`))
	putTest(t, root, modeFile, []byte(`{"mode":"full_proof"}`))
	defense := strings.ReplaceAll(defenseDoc(strings.Repeat("я", 120), questions), defenseSHA[:8], profile.AuditReceiptSHA256[:8])
	putTest(t, root, defenseFile, []byte(defense))
	o := MechanicalOptions{RunID: "run-a", Round: 1, Attempt: 1, VenueProfile: "math-optimization", Bib: onlyCrossref(t), Tools: tools.options()}
	return root, o, tools
}

func putAttempt(t *testing.T, root *os.Root, a Contour0AttemptReceipt) string {
	t.Helper()
	// The production pipeline owns the v3 signature domain. Exercise the
	// payload boundary and the digest of the actual signed bytes here.
	_, key, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	a.Signature = ed25519.Sign(key, testWire(t, a))
	raw := append(testWire(t, a), '\n')
	putTest(t, root, attemptFile(a.Round, a.Attempt), raw)
	return sumBytes(raw)
}

func setBuiltin(t *testing.T, root *os.Root, o *MechanicalOptions, producer string) {
	t.Helper()
	m, ok := tablecheck.BuiltinMetrics(producer)
	if !ok {
		t.Fatal("not builtin")
	}
	for _, table := range m.Tables {
		o.TableChecks = append(o.TableChecks, TableCheckV2{Authority: BuiltinGo, Producer: producer, Label: table.Label})
	}
	name := "bsu_t1.tex"
	if producer == "star-convex" {
		name = "star_convex_p3.tex"
	}
	tex, err := os.ReadFile("../tablecheck/testdata/" + name)
	if err != nil {
		t.Fatal(err)
	}
	putTest(t, root, texFile, append([]byte("\\cite{one}\n"), tex...))
}

func c0Trace(t *testing.T, id string) []byte {
	t.Helper()
	return testWire(t, map[string]any{"schema_version": "ar.citations_trace.v1", "max_queries": 3, "entries": []any{
		map[string]any{"used_in_winning_proof": true, "canonical_id": id, "disposition": "used_in_winning_proof"},
		map[string]any{"used_in_winning_proof": false, "canonical_id": "doi:10.1234/unused", "disposition": "abandoned"},
	}})
}

func TestWinningCitationsNonwaivable(t *testing.T) {
	for _, tc := range []struct {
		name, tex, id string
		pass          bool
	}{
		{"literal", `\cite{one}`, "https://doi.org/10.1234/ONE", true},
		{"uncited", "Not referenced.", "doi:10.1234/one", false},
		{"comment", `% \cite{one}`, "10.1234/one", false},
		{"nocite", `\nocite{one}`, "doi:10.1234/one", false},
		{"escaped", `\\cite{one}`, "doi:10.1234/one", false},
		{"other-work", `\cite{one}`, "doi:10.1234/missing", false},
		{"broken-identifier", `\cite{one}`, "doi:invalid", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root, o, _ := mechanicalFixture(t)
			putTest(t, root, texFile, []byte(tc.tex))
			trace := c0Trace(t, tc.id)
			putTest(t, root, citationTraceFile, trace)
			o.CitationsTraceSHA256 = sumBytes(trace)
			result, err := RunMechanicalChecks(t.Context(), root, o)
			if err != nil || result.CanSeal() != tc.pass {
				t.Fatal(result.Attempt, err)
			}
			if !tc.pass && (result.Attempt.Status != C0NonwaivableFatal || len(result.Attempt.Findings) != 1 || result.Attempt.Findings[0].Code != C0BibInvalid || result.Attempt.Findings[0].Location != citationTraceFile) {
				t.Fatal(result.Attempt)
			}
			if tc.pass {
				putAttempt(t, root, result.Attempt)
				putTest(t, root, citationTraceFile, append(trace, '\n'))
				if _, _, err := SealBuildMeta(root, result, sumBytes(nil)); err == nil || !strings.Contains(err.Error(), citationTraceFile) {
					t.Fatal("stale proof trace at seal", err)
				}
			}
		})
	}
}

func TestWinningCitationsCanonicalIdentifiers(t *testing.T) {
	for _, tc := range []struct {
		name, id, identifier, fields string
		pass                         bool
	}{
		{"arxiv", "arxiv:2501.12345v2", "arxiv:2501.12345v2", `url={https://arxiv.org/pdf/2501.12345v2.pdf}`, true},
		{"different-version", "arxiv:2501.12345v1", "arxiv:2501.12345v2", `eprint={2501.12345v2}`, false},
		{"url", "https://example.org/files/Alpha", "doi:10.1234/one", `url={https://example.org/files/Alpha}`, true},
		{"case-sensitive-path", "https://example.org/files/Alpha", "doi:10.1234/one", `url={https://example.org/files/alpha}`, false},
		{"hidden-in-note", "https://example.org/files/Alpha", "doi:10.1234/one", `note={https://example.org/files/Alpha}`, false},
		{"lookup-not-in-bib", "doi:10.1234/one", "doi:10.1234/one", `note={A work}`, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			refs := []byte(`@comment{url={https://example.org/files/Alpha}} @article{A,title={Book},author={Doe},year=2025,` + tc.fields + `}`)
			tex := []byte(`\cite{A}`)
			occ, _ := ExtractCitations(string(tex))
			bib := BibVerification{Entries: map[string]BibEntryResult{"A": {BibKey: "A", Verified: true, CanonicalID: tc.identifier}}, Occurrences: occ}
			mentionOnly, err := CheckWinningCitations(c0Trace(t, tc.id), refs, tex, bib)
			if (err == nil) != tc.pass || tc.pass && !mentionOnly["A"] {
				t.Fatal("unfrozen source must be mention-only", err)
			}
		})
	}
}

func TestWinningURLCannotBorrowFrozenDOI(t *testing.T) {
	const id = "doi:10.1234/one"
	const link = "https://example.org/other"
	refs := []byte(`@article{A,title={Book},author={Doe},year=2025,doi={10.1234/one},url={` + link + `}}`)
	tex := []byte(`\cite{A}`)
	occ, _ := ExtractCitations(string(tex))
	bib := BibVerification{Entries: map[string]BibEntryResult{"A": {BibKey: "A", Verified: true, CanonicalID: id, ExtractSourceBinding: ExtractSourceBinding{CanonicalID: id}}}, Occurrences: occ}
	for traceID, restricted := range map[string]bool{id: false, link: true} {
		got, err := CheckWinningCitations(c0Trace(t, traceID), refs, tex, bib)
		if err != nil || got["A"] != restricted {
			t.Fatal("wrong mention restriction", traceID, got, err)
		}
	}
}

func TestRC12PassBindsExactArtifacts(t *testing.T) {
	root, o, f := mechanicalFixture(t)
	setBuiltin(t, root, &o, "bsu-t1-noisy-adr")
	fig := FigureInput{"06_paper/figure_inputs/phase.pdf", sumBytes([]byte("vector"))}
	putTest(t, root, fig.Path, []byte("vector"))
	o.FigureInputs = []FigureInput{fig}
	putTest(t, root, metricsFile, []byte("drafter metrics never trusted"))
	f.onCommand = func(name, _ string) {
		if name == "pdflatex" {
			for _, file := range []string{bibReportFile, metricsFile} {
				if _, err := root.Stat(file); err != nil {
					t.Fatalf("stage order: %v", err)
				}
			}
		}
	}
	r, err := RunMechanicalChecks(t.Context(), root, o)
	if err != nil || r.Attempt.Status != C0Pass || !r.CanSeal() || len(r.Attempt.Findings) != 0 {
		t.Fatal(err, r.Attempt)
	}
	if _, err := root.Stat(buildFile); !errors.Is(err, os.ErrNotExist) {
		t.Fatal("build sealed too early")
	}
	if _, _, err := SealBuildMeta(root, r, "missing"); err == nil {
		t.Fatal("sealed before durable attempt")
	}
	attemptSHA := putAttempt(t, root, r.Attempt)
	if _, _, err := SealBuildMeta(root, r, "missing"); err == nil {
		t.Fatal("sealed before draft")
	}
	draft := []byte("<html>pending_pc</html>")
	putTest(t, root, draftFile, draft)
	if _, _, err := SealBuildMeta(root, r, defenseSHA); err == nil {
		t.Fatal("accepted caller-supplied wrong digest")
	}
	build, receipt, err := SealBuildMeta(root, r, sumBytes(draft))
	if err != nil {
		t.Fatal(err)
	}
	if build.SchemaVersion != BuildMetaV2Schema || build.VenueProfile != o.VenueProfile || !slices.Equal(build.FigureInputs, []FigureInput{fig}) || len(build.TableChecks) != 3 {
		t.Fatal(build)
	}
	if receipt.SchemaVersion != Contour0ReceiptSchema || receipt.C0Status != C0Pass || receipt.RunID != o.RunID || receipt.Round != 1 || !receipt.SecretRedactionChecked || len(receipt.Pages) != 1 || len(receipt.TableReplays) != 3 || receipt.C0AttemptSHA256 != attemptSHA {
		t.Fatal(receipt)
	}
	for file, sha := range map[string]string{
		texFile: build.PaperTeXSHA256, bibFile: build.ReferencesBibSHA256, pdfFile: build.PaperPDFSHA256, claimFile: build.ClaimMapSHA256, metricsFile: build.TableMetricsSHA256, defenseFile: build.DefenseRUSHA256, extractsFile: build.SourceExtractsSHA256, profileFile: build.ProofProfileSHA256, modeFile: build.ModeDecisionSHA256, bibReportFile: build.BibVerificationSHA256, lintFile: build.PDFVisualLintSHA256, draftFile: build.ExplorerDraftSHA256, buildFile: receipt.BuildMetaSHA256, receipt.Pages[0].Path: receipt.Pages[0].SHA256,
	} {
		if sha != sumBytes(readTest(t, root, file)) {
			t.Errorf("unbound artifact %s", file)
		}
	}
	for i, c := range build.TableChecks {
		if c.Producer != "bsu-t1-noisy-adr" || c.Authority != BuiltinGo || c.MetricsPath != metricsFile || c.MetricsSHA256 != build.TableMetricsSHA256 || c.ScriptSHA256 != "" || c.Label != receipt.TableReplays[i].Label || receipt.TableReplays[i].MetricsSHA256 != c.MetricsSHA256 {
			t.Fatal(c)
		}
	}
	for _, file := range []string{texFile, bibFile, extractsFile, defenseFile, modeFile, profileFile, claimFile, metricsFile, pdfFile, bibReportFile, lintFile, draftFile, receipt.Pages[0].Path, fig.Path} {
		original := readTest(t, root, file)
		putTest(t, root, file, []byte("changed"))
		if _, _, err := SealBuildMeta(root, r, sumBytes(draft)); err == nil {
			t.Errorf("sealed changed artifact %s", file)
		}
		putTest(t, root, file, original)
	}
	changed := r.Attempt
	changed.Status = C0WaivableFatal
	putAttempt(t, root, changed)
	if _, _, err := SealBuildMeta(root, r, sumBytes(draft)); err == nil {
		t.Fatal("sealed substituted attempt")
	}
}

func TestEmptyTableMetricsAreArrays(t *testing.T) {
	root, o, _ := mechanicalFixture(t)
	r, err := RunMechanicalChecks(t.Context(), root, o)
	if err != nil || r.Attempt.Status != C0Pass {
		t.Fatal(r.Attempt, err)
	}
	m, err := tablecheck.Decode(readTest(t, root, metricsFile))
	if err != nil || m.Tables == nil || m.Scalars == nil || len(m.Tables)+len(m.Scalars) != 0 {
		t.Fatal(m, err)
	}
}

func TestRC12WaivableOnlyOnThirdAttempt(t *testing.T) {
	root, o, f := mechanicalFixture(t)
	f.log = microLog
	f.chk = ToolOutput{Stdout: []byte("Warning:paper.tex:6:4:5:Style"), ExitCode: 2}
	var previous string
	for a := 1; a <= 3; a++ {
		o.Attempt = a
		r, err := RunMechanicalChecks(t.Context(), root, o)
		if err != nil || r.Attempt.Status != C0WaivableFatal || r.CanSeal() != (a == 3) || r.Attempt.PrevAttemptSHA256 != previous || len(r.Attempt.Findings) != 2 || r.Attempt.Findings[0].FindingID != "C0-LATEX-OVERFULL-MICRO-1" || r.Attempt.Findings[1].FindingID != "C0-CHKTEX-WARN-1" {
			t.Fatal(a, r.Attempt, err)
		}
		previous = putAttempt(t, root, r.Attempt)
		if a < 3 {
			if _, _, err := SealBuildMeta(root, r, defenseSHA); err == nil {
				t.Fatal("waivable retry sealed too early")
			}
			continue
		}
		draft := []byte("pending_pc")
		putTest(t, root, draftFile, draft)
		build, receipt, err := SealBuildMeta(root, r, sumBytes(draft))
		if err != nil || receipt.C0Status != C0WaivableFatal || receipt.C0AttemptSHA256 != previous || !receipt.SecretRedactionChecked || build.ExplorerDraftSHA256 != sumBytes(draft) {
			t.Fatal(err, receipt)
		}
	}
	o.Attempt = 4
	if _, err := RunMechanicalChecks(t.Context(), root, o); err == nil {
		t.Fatal("unbounded retries")
	}
}

func TestNonwaivableAndStageOrder(t *testing.T) {
	for _, code := range []Contour0Code{C0BibPhantom, C0DefenseInvalid, C0LaTeXOverfullMajor, C0ChkTeXError, C0LaTeXCompileError, C0LaTeXUnsupportedEnv, C0SecretLeak} {
		t.Run(string(code), func(t *testing.T) {
			root, o, f := mechanicalFixture(t)
			switch code {
			case C0BibPhantom:
				o.Bib.Transport = testRoundTrip(func(*http.Request) (*http.Response, error) { return httpReply(404, "missing") })
			case C0DefenseInvalid:
				putTest(t, root, defenseFile, []byte("TODO"))
			case C0LaTeXOverfullMajor:
				f.log = majorLog
			case C0ChkTeXError:
				f.chk = ToolOutput{ExitCode: 2, Stdout: []byte("Error: bad punctuation\nWarning: another issue")}
			case C0LaTeXCompileError:
				f.fail = "pdflatex"
			case C0LaTeXUnsupportedEnv:
				putTest(t, root, texFile, []byte(`\let\wrapped\newtheorem{}\wrapped{foo}{Lemma}`))
			case C0SecretLeak:
				o.Bib.Credentials = testCredentials(t)
				putTest(t, root, texFile, []byte("fixture%2Fkey=="))
			}
			for a := 1; a <= 3; a++ {
				o.Attempt = a
				r, err := RunMechanicalChecks(t.Context(), root, o)
				if err != nil || r.Attempt.Status != C0NonwaivableFatal || !hasCode(r.Attempt.Findings, code) || r.CanSeal() {
					t.Fatal(r.Attempt, err)
				}
				if (code == C0BibPhantom || code == C0DefenseInvalid || code == C0LaTeXUnsupportedEnv || code == C0SecretLeak) && len(f.commands) != 0 {
					t.Fatal("advanced past failed check")
				}
				putAttempt(t, root, r.Attempt)
				if _, _, err := SealBuildMeta(root, r, defenseSHA); err == nil {
					t.Fatal("sealed nonwaivable attempt")
				}
			}
		})
	}
}

func TestN8aRejectDrafterOracle(t *testing.T) {
	for _, check := range []TableCheckV2{
		{Authority: Stage3FalsifyOracle, Producer: "deterministic", ProducerScript: "06_paper/build_tables.py"},
		{Authority: BuiltinGo, Producer: "deterministic"},
		{Authority: BuiltinGo, Producer: "bsu-t1-noisy-adr", ProducerScript: "06_paper/build_tables.py"},
		{Authority: Stage3FalsifyOracle, Producer: "deterministic", ProducerScript: "03_falsify/../06_paper/build_tables.py"},
		{Authority: "script", Producer: "deterministic"},
	} {
		root, o, f := mechanicalFixture(t)
		// Even a coherent manuscript/metrics/script triple is not authority.
		putTest(t, root, texFile, []byte(`\cite{one}
\begin{table}\label{tab:phase}\begin{tabular}{rr}
Input & Output \\
\midrule
1 & 999 \\
\end{tabular}\end{table}`))
		script := []byte(`import hashlib, json, pathlib, sys
value = {"schema_version":"ar.metrics.v1","producer":"deterministic","producer_sha256":hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),"tables":[{"label":"tab:phase","header_checks":[],"skip_row_keys":[],"cells":[{"row_key":"1","col":2,"expected":"999","mode":"exact_int"}]}],"scalars":[]}
pathlib.Path(sys.argv[-1]).write_text(json.dumps(value, sort_keys=True, separators=(",", ":")))`)
		m := tablecheck.Metrics{Version: "ar.metrics.v1", Producer: "deterministic", Digest: sumBytes(script), Tables: []tablecheck.Table{{Label: "tab:phase", Cells: []tablecheck.Cell{{Row: "1", Col: 2, Expected: "999", Rule: tablecheck.Rule{Mode: "exact_int"}}}}}}
		fake := testWire(t, m)
		putTest(t, root, metricsFile, fake)
		putTest(t, root, "06_paper/build_tables.py", script)
		if err := tablecheck.Run(filepath.Join(root.Name(), texFile), m.Producer, filepath.Join(root.Name(), metricsFile), "tab:phase"); err != nil {
			t.Fatalf("incoherent negative control: %v", err)
		}
		check.MetricsPath = metricsFile
		check.MetricsSHA256 = sumBytes(fake)
		check.Label = "tab:phase"
		o.TableChecks = []TableCheckV2{check}
		r, err := RunMechanicalChecks(t.Context(), root, o)
		if err != nil || !hasCode(r.Attempt.Findings, C0TableUnauthorizedProducer) || len(f.commands) != 0 {
			t.Fatal(check, r.Attempt, err)
		}
	}
}

func TestN8bRespectBothRegisteredOracles(t *testing.T) {
	for _, name := range []string{"star-convex", "bsu-t1-noisy-adr"} {
		t.Run(name, func(t *testing.T) {
			root, o, _ := mechanicalFixture(t)
			setBuiltin(t, root, &o, name)
			r, err := RunMechanicalChecks(t.Context(), root, o)
			if err != nil || r.Attempt.Status != C0Pass {
				t.Fatal(r.Attempt, err)
			}
			orig := readTest(t, root, texFile)
			value := "22.25"
			if name == "bsu-t1-noisy-adr" {
				value = "0.00029996"
			}
			for _, bad := range [][]byte{bytes.Replace(orig, []byte(value), []byte("42"), 1), append(slices.Clone(orig), []byte(`\begin{table}\label{tab:phantom}\begin{tabular}{r}x\\ 123\\\end{tabular}\end{table}`)...)} {
				putTest(t, root, texFile, bad)
				r, err = RunMechanicalChecks(t.Context(), root, o)
				if err != nil || !hasCode(r.Attempt.Findings, C0TableCheckFail) || r.Attempt.Status != C0NonwaivableFatal {
					t.Fatal(r.Attempt, err)
				}
			}
			putTest(t, root, texFile, orig)
			o.TableChecks = o.TableChecks[1:]
			r, err = RunMechanicalChecks(t.Context(), root, o)
			if err != nil || !hasCode(r.Attempt.Findings, C0TableCheckFail) {
				t.Fatal(r.Attempt, err)
			}
		})
	}
}

func TestAroBenchScriptSHA256MatchesRepo(t *testing.T) {
	script, err := os.ReadFile(filepath.Join("../..", AroBenchScript))
	if err != nil {
		t.Fatal(err)
	}
	if got := sumBytes(script); got != AroBenchScriptSHA256 || !IsAuthorizedAroBenchSHA256(got) || IsAuthorizedAroBenchSHA256(sumBytes(nil)) {
		t.Fatalf("ARO release pin %q does not authenticate %q", AroBenchScriptSHA256, got)
	}
}

func TestAroBenchRejectBeforeExecution(t *testing.T) {
	original, err := os.ReadFile(filepath.Join("../..", AroBenchScript))
	if err != nil {
		t.Fatal(err)
	}
	for _, defect := range []string{"modified", "symlink", "producer", "path", "label", "script hash", "stage3 alias", "site symlink"} {
		t.Run(defect, func(t *testing.T) {
			repo, site := t.TempDir(), t.TempDir()
			name := filepath.Join(repo, AroBenchScript)
			if err := os.Mkdir(filepath.Dir(name), 0700); err != nil {
				t.Fatal(err)
			}
			c := TableCheckV2{Authority: AroBenchOracle, Producer: "aro-bench", Label: "tab:aro-bench", ProducerScript: AroBenchScript}
			script := original
			switch defect {
			case "modified":
				script = append(bytes.Clone(original), '\n')
			case "symlink":
				target, err := filepath.Abs(filepath.Join("../..", AroBenchScript))
				if err != nil {
					t.Fatal(err)
				}
				if err := os.Symlink(target, name); err != nil {
					t.Fatal(err)
				}
			case "producer":
				c.Producer = "grid"
			case "path":
				c.ProducerScript = admission.ScriptPath
			case "label":
				c.Label = "tab:other"
			case "script hash":
				c.ScriptSHA256 = sumBytes(nil)
			case "stage3 alias":
				c.Authority, c.ProducerScript = Stage3FalsifyOracle, admission.ScriptPath
			case "site symlink":
				link := filepath.Join(repo, "site-packages")
				if err := os.Symlink(site, link); err != nil {
					t.Fatal(err)
				}
				site = link
			}
			if defect != "symlink" {
				if err := os.WriteFile(name, script, 0600); err != nil {
					t.Fatal(err)
				}
			}
			o := ToolOptions{RepoRoot: repo, VenvSitePackages: site, LookPath: func(string) (string, error) {
				t.Fatal("reached tool preflight without authorization")
				return "", nil
			}}
			r := MechanicalResult{build: BuildMetaV2{TableChecks: []TableCheckV2{c}}}
			if _, err := r.computeMetrics(t.Context(), nil, MechanicalOptions{Tools: o}); err == nil || defect != "site symlink" && !errors.Is(err, errUnauthorized) {
				t.Fatalf("invalid oracle accepted or wrong rejection: %v", err)
			}
		})
	}
}

func TestAroBenchDualReplayFailures(t *testing.T) {
	for _, defect := range []string{"missing dependency", "optimized exit", "malformed"} {
		t.Run(defect, func(t *testing.T) {
			o := ToolOptions{VenvSitePackages: t.TempDir(), LookPath: func(s string) (string, error) { return s, nil }}
			var dirs []string
			o.Run = func(_ context.Context, dir string, argv []string) (ToolOutput, error) {
				if slices.Contains(dirs, dir) {
					t.Fatal("reused Python workspace")
				}
				dirs = append(dirs, dir)
				cmd := []string{"python3", "-B"}
				if len(dirs) == 2 {
					cmd = append(cmd, "-O")
				}
				cmd = append(cmd, AroBenchScript, "--emit-table-metrics", "table_metrics.json")
				if !slices.Equal(argv[slices.Index(argv, "--")+1:], cmd) {
					t.Fatal(argv)
				}
				script, err := os.ReadFile(filepath.Join(dir, AroBenchScript))
				if err != nil || sumBytes(script) != AroBenchScriptSHA256 {
					t.Fatal("wrong script snapshot")
				}
				if defect == "missing dependency" || defect == "optimized exit" && len(dirs) == 2 {
					return ToolOutput{ExitCode: 2, Stderr: []byte("No module named scipy")}, nil
				}
				return ToolOutput{}, os.WriteFile(filepath.Join(dir, "table_metrics.json"), []byte("not JSON"), 0600)
			}
			want := 2
			if defect == "missing dependency" {
				want = 1
			}
			if m, err := RunAroBench(t.Context(), o); m != nil || !errors.Is(err, errTableMismatch) || len(dirs) != want {
				t.Fatalf("replay: %v, %v, %d calls", m, err, len(dirs))
			}
		})
	}
}

func stage3Fixture(t *testing.T, root *os.Root, o *MechanicalOptions, mutate func(*admission.Receipt)) []byte {
	t.Helper()
	pub, private, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	o.SweepPub = pub
	challenge := []byte("theorem sample : True := trivial")
	script := []byte("# frozen Stage 3 oracle\n")
	putTest(t, root, challengeFile, challenge)
	putTest(t, root, admission.ScriptPath, script)
	a := admission.Receipt{SchemaVersion: admission.ReceiptSchema, RunID: o.RunID, ProblemID: "sample", ScriptSHA256: sumBytes(script), ChallengeSHA256: sumBytes(challenge), SamplePointsSHA256: defenseSHA, SelfTestRefuted: true, PythonBSHA256: defenseSHA, PythonBOSHA256: defenseSHA, ExecutedAt: "2026-12-12T00:00:00Z", Survived: true, ExactArithmetic: true, CheckedPoints: 35}
	// Sign after mutation so each negative control exercises receipt semantics.
	if mutate != nil {
		mutate(&a)
	}
	a.Signature = ed25519.Sign(private, append([]byte("autoresearcher/v6/falsify/v1\x00"), testWire(t, a)...))
	putTest(t, root, admission.ReceiptPath, testWire(t, a))
	putTest(t, root, admission.ProblemPath, testWire(t, map[string]string{"run_id": o.RunID, "problem_id": "sample", "challenge_sha256": a.ChallengeSHA256}))
	putTest(t, root, texFile, []byte(`\cite{one}
\begin{table}\label{tab:sample}
\begin{tabular}{rr}
Value & Cost \\
\midrule
1 & 12 \\
\end{tabular}\end{table}`))
	metrics := tablecheck.Metrics{Version: "ar.metrics.v1", Producer: "sample", Digest: a.ScriptSHA256, Tables: []tablecheck.Table{{Label: "tab:sample", Cells: []tablecheck.Cell{{Row: "1", Col: 2, Expected: "12", Rule: tablecheck.Rule{Mode: "exact_int"}}}}}}
	raw := append(testWire(t, metrics), '\n')
	o.TableChecks = []TableCheckV2{{Authority: Stage3FalsifyOracle, Producer: "sample", ProducerScript: admission.ScriptPath, ScriptSHA256: a.ScriptSHA256, MetricsPath: metricsFile, MetricsSHA256: sumBytes(raw), Label: "tab:sample"}}
	return raw
}

func TestUA04SignedDualPythonReplay(t *testing.T) {
	for _, test := range []struct {
		name   string
		mutate func(*admission.Receipt)
	}{
		{"pass", nil}, {"changed script", nil}, {"forged signature", nil}, {"different run", nil}, {"wrong pub", nil},
		{"claimed hash", nil}, {"optimized divergence", nil}, {"metric hash", nil}, {"same wrong value", nil},
		{"did not survive", func(a *admission.Receipt) { a.Survived = false }},
		{"inexact arithmetic", func(a *admission.Receipt) { a.ExactArithmetic = false }},
		{"self-test not refuted", func(a *admission.Receipt) { a.SelfTestRefuted = false }},
		{"counterexample found", func(a *admission.Receipt) { a.CounterexamplesFound = 1 }},
		{"too few points", func(a *admission.Receipt) { a.CheckedPoints = 9 }},
		{"different Python digests", func(a *admission.Receipt) { a.PythonBOSHA256 = sumBytes([]byte("different")) }},
	} {
		tc := test.name
		t.Run(tc, func(t *testing.T) {
			root, o, f := mechanicalFixture(t)
			raw := stage3Fixture(t, root, &o, test.mutate)
			switch tc {
			case "changed script":
				putTest(t, root, admission.ScriptPath, []byte("different"))
			case "forged signature":
				var a admission.Receipt
				if err := novelty.Decode(readTest(t, root, admission.ReceiptPath), &a); err != nil {
					t.Fatal(err)
				}
				a.Signature[0] ^= 1
				putTest(t, root, admission.ReceiptPath, testWire(t, a))
			case "different run":
				o.RunID = "other"
			case "wrong pub":
				o.SweepPub = make([]byte, ed25519.PublicKeySize)
			case "claimed hash":
				o.TableChecks[0].ScriptSHA256 = defenseSHA
			case "metric hash":
				o.TableChecks[0].MetricsSHA256 = defenseSHA
			case "same wrong value":
				putTest(t, root, texFile, bytes.ReplaceAll(readTest(t, root, texFile), []byte("12"), []byte("13")))
			}
			var dirs []string
			f.python = func(dir string, cmd []string) ToolOutput {
				if slices.Contains(dirs, dir) {
					t.Fatal("reused writable workspace")
				}
				dirs = append(dirs, dir)
				want := []string{"python3", "-B"}
				if len(dirs) == 2 {
					want = append(want, "-O")
				}
				want = append(want, admission.ScriptPath, "--emit-table-metrics", "table_metrics.json")
				if !slices.Equal(cmd, want) {
					t.Fatal(cmd)
				}
				script, err := os.ReadFile(filepath.Join(dir, admission.ScriptPath))
				if err != nil || sumBytes(script) != o.TableChecks[0].ScriptSHA256 {
					t.Fatal("wrong script")
				}
				out := raw
				if len(dirs) == 2 && tc == "optimized divergence" {
					out = bytes.TrimSpace(out)
				}
				if err := os.WriteFile(filepath.Join(dir, "table_metrics.json"), out, 0600); err != nil {
					t.Fatal(err)
				}
				return ToolOutput{}
			}
			r, err := RunMechanicalChecks(t.Context(), root, o)
			if err != nil {
				t.Fatal(err)
			}
			switch tc {
			case "pass":
				if r.Attempt.Status != C0Pass || len(dirs) != 2 || !bytes.Equal(raw, readTest(t, root, metricsFile)) || len(r.replays) != 1 || r.replays[0].OptimizedMetricsSHA256 != sumBytes(raw) {
					t.Fatal(r.Attempt, dirs)
				}
			case "optimized divergence", "metric hash", "same wrong value":
				if !hasCode(r.Attempt.Findings, C0TableCheckFail) || len(dirs) != 2 {
					t.Fatal(r.Attempt, dirs)
				}
			default:
				if r.Attempt.Status != C0NonwaivableFatal || !hasCode(r.Attempt.Findings, C0TableUnauthorizedProducer) || len(dirs) != 0 || len(f.commands) != 0 {
					t.Fatal(r.Attempt, dirs)
				}
			}
		})
	}
}

func TestNoAliasPublication(t *testing.T) {
	root := bibRoot(t)
	before := readTest(t, root, extractsFile)
	if err := root.Symlink("../"+extractsFile, pdfFile); err != nil {
		t.Fatal(err)
	}
	if publishPaper(root, pdfFile, []byte("attack")) == nil {
		t.Fatal("followed artifact symlink")
	}
	if err := root.Symlink("../01_intake", "06_paper/pages"); err != nil {
		t.Fatal(err)
	}
	if publishPaper(root, "06_paper/pages/source_extracts.md", []byte("attack")) == nil || !bytes.Equal(before, readTest(t, root, extractsFile)) {
		t.Fatal("wrote through directory symlink")
	}
	if err := root.Link(extractsFile, metricsFile); err != nil {
		t.Fatal(err)
	}
	if publishPaper(root, metricsFile, []byte("attack")) == nil || !bytes.Equal(before, readTest(t, root, metricsFile)) || !bytes.Equal(before, readTest(t, root, extractsFile)) {
		t.Fatal("accepted or changed a hardlinked artifact")
	}
}
