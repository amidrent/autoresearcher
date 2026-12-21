package paper

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"image"
	"image/png"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"syscall"
	"testing"

	"autoresearcher/internal/novelty"
)

const (
	microLog    = `Overfull \hbox (1.8pt too wide) in paragraph at lines 5--8`
	majorLog    = `Overfull \hbox (14.5pt too wide) in paragraph at lines 10--11`
	pdfBytes    = "%PDF-1.7\nfinal compiled content\n%%EOF\n"
	imageHeader = "page   num  type   width height\n--------------------------------\n"
	infoOutput  = "Pages:           1\nMediaBox:      0.00 0.00 100.00 200.00\n"
	bboxOutput  = `<html><body><doc><page width="100" height="200"><flow><block><line><word xMin="10" yMin="10" xMax="20" yMax="20">one</word><word xMin="19.5" yMin="10" xMax="30" yMax="20">two</word></line></block></flow></page></doc></body></html>`
)

func TestAroBenchSandbox(t *testing.T) {
	root := t.TempDir()
	site := filepath.Join(root, ".venv/lib/python3.12/site-packages")
	if err := os.MkdirAll(site, 0700); err != nil {
		t.Fatal(err)
	}
	before, err := os.Stat(site)
	if err != nil {
		t.Fatal(err)
	}
	o := ToolOptions{RepoRoot: root}
	o.aroSite, err = o.pinSitePackages(root)
	if err != nil {
		t.Fatal(err)
	}
	defer o.aroSite.Close()
	// The original descriptor, not a replacement at the same pathname, must
	// remain the source of both read-only mounts.
	if err := os.Rename(site, site+".old"); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(site, 0700); err != nil {
		t.Fatal(err)
	}
	o.Run = func(_ context.Context, dir string, argv []string) (ToolOutput, error) {
		pinned, err := o.aroSite.Stat()
		if err != nil || !os.SameFile(pinned, before) {
			t.Fatal("lost original site-packages descriptor")
		}
		args := strings.Join(argv, " ")
		for _, want := range []string{
			"bwrap --unshare-net", "--clearenv", "--ro-bind-fd 3 /opt/site-packages",
			"--setenv PATH /usr/bin:/bin", "--setenv PYTHONPATH /opt/site-packages", "--setenv PYTHONHASHSEED 0",
			"--setenv OPENBLAS_NUM_THREADS 1", "--setenv OMP_NUM_THREADS 1", "--setenv MKL_NUM_THREADS 1", "--setenv HIGHS_THREADS 1",
			"--ro-bind " + filepath.Join(dir, AroBenchScript) + " /work/" + AroBenchScript,
		} {
			if strings.Count(args, want) != 1 {
				t.Fatalf("missing or duplicate %s: %s", want, args)
			}
		}
		if strings.Contains(args, site) || strings.Contains(args, "/usr/local/bin") || strings.Count(args, "--setenv PATH ") != 1 {
			t.Fatalf("ambient path exposed: %s", args)
		}
		return ToolOutput{}, nil
	}
	if _, err := o.isolated(t.Context(), t.TempDir(), []string{AroBenchScript}, "python3", "-B", AroBenchScript); err != nil {
		t.Fatal(err)
	}
}

func TestAroBenchSitePackagesResolution(t *testing.T) {
	repo := t.TempDir()
	o := ToolOptions{RepoRoot: repo}
	if _, err := o.pinSitePackages(repo); !errors.Is(err, ErrMissingTool) {
		t.Fatalf("missing virtual environment: %v", err)
	}
	for _, version := range []string{"python3.11", "python3.12"} {
		if err := os.MkdirAll(filepath.Join(repo, ".venv/lib", version, "site-packages"), 0700); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := o.pinSitePackages(repo); !errors.Is(err, ErrMissingTool) {
		t.Fatalf("ambiguous virtual environment: %v", err)
	}
	link := filepath.Join(repo, "redirect")
	if err := os.Symlink(filepath.Join(repo, ".venv/lib"), link); err != nil {
		t.Fatal(err)
	}
	o.VenvSitePackages = filepath.Join(link, "python3.12/site-packages")
	if f, err := o.pinSitePackages(repo); err == nil {
		f.Close()
		t.Fatal("accepted symlinked site-packages ancestor")
	}
}

func TestFinalLogClassification(t *testing.T) {
	for _, c := range []struct {
		line    string
		margins int
		code    Contour0Code
		pt      float64
	}{
		{microLog, 0, C0LaTeXOverfullMicro, 1.8}, {majorLog, 0, C0LaTeXOverfullMajor, 14.5},
		{microLog, 1, C0LaTeXOverfullMajor, 1.8}, {`Overfull \hbox (3.0pt too wide)`, 0, C0LaTeXOverfullMicro, 3},
		{`Overfull \hbox (3.001pt too wide)`, 0, C0LaTeXOverfullMajor, 3.001}, {`Overfull \hbox (0pt too wide)`, 0, C0LaTeXOverfullMajor, 0},
		{`Overfull \vbox (0.5pt too high)`, 0, C0LaTeXOverfullMajor, 0.5}, {`Underfull \vbox (badness 10000)`, 0, C0LaTeXOverfullMajor, 0},
		{`! LaTeX Error: missing file.`, 0, C0LaTeXCompileError, 0}, {`Missing character: There is no x in font`, 0, C0LaTeXMissingChar, 0},
		{"LaTeX Warning: Citation `foo' on page 3 undefined", 0, C0LaTeXUndefCite, 0},
		{"LaTeX Warning: Reference `thm:x' on page 1 undefined", 0, C0LaTeXUndefRef, 0},
		{"LaTeX Warning: Label `lem:a' multiply defined.", 0, C0LaTeXMultiplyDef, 0},
		{"LaTeX Warning: There were multiply-defined labels.", 0, C0LaTeXMultiplyDef, 0},
	} {
		f := ParseLaTeXLog("ok\n"+c.line, c.margins)
		if len(f) != 1 || !hasCode(f, c.code) || f[0].OverfullPt != c.pt || f[0].Location != "paper.log:2" {
			t.Errorf("%q: %#v", c.line, f)
		}
	}
	if f := ParseLaTeXLog("Underfull \\hbox (badness 10000)\nUnderfull \\vbox (badness 9999)", 0); len(f) != 0 {
		t.Fatal(f)
	}
}

func TestAD02RejectCustomEnvironments(t *testing.T) {
	for _, tex := range []string{
		`\newenvironment{modeldefinition}{}{}`, `\renewenvironment*{proof}{}{}`, `\NewDocumentEnvironment{box}{+b}{#1}{}`,
		`\def\model#1{\newtheorem{#1}{Model}}`, `\newcommand{\model}[1]{\declaretheorem[name=Model]{#1}}`,
		"\\renewcommand*{\\model}{%\n\\newtheorem*{x}{Foo}}", `\providecommand\foo{\declaretheorem*{a}}`,
		`\NewDocumentCommand\model{m}{\newtheorem{#1}{Lemma}}`, `\let\model\newtheorem`, `\csname newtheorem\endcsname`,
	} {
		if !UnsupportedEnvironment(tex) {
			t.Errorf("accepted wrapper %q", tex)
		}
	}
	for _, tex := range []string{`\newtheorem{observation}{Lemma}`, `\newtheorem*{definition}{Definition}`, `\declaretheorem[name=Lemma]{lem}`, `\newcommand{\R}{\mathbb{R}}`, "% \\newenvironment{bad}{}{}\n\\newtheorem{thm}{Theorem}", `\\newenvironment{not_a_command}`} {
		if UnsupportedEnvironment(tex) {
			t.Errorf("rejected direct declaration %q", tex)
		}
	}
}

func TestUnsupportedTeXCommands(t *testing.T) {
	for _, tex := range []string{
		`\input{fig}`, `\include{fig}`, `\InputIfFileExists{fig.pdf}{}{}`, `\@@input fig.pdf`, `\makeatletter`,
		`\scantokens{code}`, `\openin1=paper`, `\openout1=other`, `\newwrite\out`, `\immediate\write18{code}`,
		`\filecontents`, `\begin{filecontents}{x}`, "\\begin % comment\n {filecontents*}{x}",
		`\ExplSyntaxOn`, `\csname begin\endcsname`, `\catcode`, `^^5cinput`,
		`\let\mythm\newtheorem{}\mythm{foo}{Lemma}`, "\\let \\alias = %comment\n \\declaretheorem{foo}",
		`\let\alias=\relax`, `\futurelet\alias\next\foo`, `\let\mycite\cite`, `\def\doalias#1#2{\let#1#2}`, `\def\mylet{\let}`,
		`\UseName{begin}{theorem}`, `\NewEnvironmentCopy{hidden}{lemma}`, `\NewCommandCopy{\mycite}{\cite}`,
		`\csuse{begin}{theorem}`, `\halign{#&#\cr 1&2\cr}`, `\thm Hidden\endthm`, "% ignored\r\\begin{filecontents}{hidden.tex}",
		`\newtheorem{custom}{Lemma}\newcommand{\wrap}{\custom}`, `\newcommand{\wrap}{\endcustom}`,
		`\newcommand{\wrap}{\custom}\declaretheorem[name=Lemma]{custom}`, `\newtheorem{custom}{Lemma}\custom`,
		`\newcommand{\a}\relax\newcommand{\b}{\begin{theorem}}`, `\renewcommand\a[1]x{unrelated}`,
		`\NewDocumentCommand\a{}\relax\NewDocumentCommand\b{}{\begin{theorem}}`,
		`\NewDocumentCommand\a m{\relax}\NewDocumentCommand\b{}{\begin{theorem}}`,
		`\def\a[{\relax}]\newcommand{\b}{\begin{theorem}}`,
		`\newcommand{\a}[1][a[b]{\relax}]\newcommand{\b}{\begin{theorem}}`,
		`\NewExpandableDocumentCommand\wrap{}{\begin{theorem}}`,
		`\providecommand*{\a}[1][{x}]\relax{unrelated}`, "\\def\\hidden{% comment\r\\begin{theorem}\r}",
		`\let\begin\relax`, `\let\foo\end{foo}`, `\let\endfoo=\empty`, `\let\foo\newcommand`,
		`\futurelet\alias\next\newtheorem{foo}{Lemma}`, `\futurelet\alias\next\begin{foo}`,
		`\futurelet\alias\next\def`, `\let\foo\newenvironment`, `\begin{\envname}`,
		`\newtheorem*{custom}{Lemma}\let\hidden=\custom`, `\declaretheorem[name=Lemma]{custom}\futurelet\alias\next\custom`,
	} {
		if !UnsupportedEnvironment(tex) {
			t.Errorf("accepted %q", tex)
		}
	}
	for _, cmd := range []string{`\def`, `\edef`, `\gdef`, `\xdef`, `\newcommand`, `\renewcommand`, `\providecommand`, `\NewDocumentCommand`, `\RenewDocumentCommand`, `\ProvideDocumentCommand`, `\DeclareRobustCommand`} {
		target := `{\wrap}`
		switch {
		case strings.HasSuffix(cmd, "def"):
			target = `\wrap#1`
		case strings.HasSuffix(cmd, "DocumentCommand"):
			target += `{m}`
		default:
			target = `*` + target + `[1][{x}]`
		}
		for _, body := range []string{`\begin{lemma}`, `\end{lemma}`, `\newtheorem*{foo}{Lemma}`, `\declaretheorem[name=Lemma]{foo}`} {
			tex := cmd + target + "{%\n{" + body + "}}"
			if !UnsupportedEnvironment(tex) {
				t.Errorf("accepted %q", tex)
			}
		}
		if !UnsupportedEnvironment(cmd + strings.Replace(target, `\wrap`, `\endfoo`, 1) + "{}") {
			t.Errorf("accepted %s defining an environment terminator", cmd)
		}
		if UnsupportedEnvironment(cmd + target + `{{\mathbb{#1}}}{\begin{tikzpicture}\end{tikzpicture}}`) {
			t.Errorf("rejected ordinary %s followed by inline TikZ", cmd)
		}
	}
	for _, tex := range []string{`% \let\alias=\relax`, `\\futurelet`, `\\write`, `\\begin{filecontents}`, `% \InputIfFileExists`, `\% % \scantokens`} {
		if UnsupportedEnvironment(tex) {
			t.Errorf("rejected %q", tex)
		}
	}
}

func TestPDFSourceRejectsBareCommands(t *testing.T) {
	for _, name := range strings.Fields(`let futurelet UseName ExpandArgs NewEnvironmentCopy RenewEnvironmentCopy DeclareEnvironmentCopy
		NewCommandCopy RenewCommandCopy DeclareCommandCopy IfFileExists csuse csdef csgdef csedef csxdef cslet letcs
		newrobustcmd renewrobustcmd providerobustcmd AtBeginEnvironment BeforeBeginEnvironment LetLtxMacro halign expandafter
		spnewtheorem newmdtheoremenv newtcbtheorem NewTcbTheorem declaretheoremstyle directlua latelua everyeof lccode uccode
		lowercase uppercase active mathcode chardef import subimport subfile includefrom verbatiminput lstinputlisting immediate
		theorem lemma proposition corollary definition conjecture claim fact assumption proof thm lem prop cor defn conj table tabular endCustom`) {
		for _, tex := range []string{"% ignored\r\\" + name, `\newcommand{\wrap}{\` + name + `}`} {
			var lint PDFVisualLint
			checkSource(&lint, texFile, []byte(tex))
			if !hasCode(lint.Findings, C0LaTeXUnsupportedEnv) {
				t.Errorf("no unsupported environment finding for %q: %v", tex, lint.Findings)
			}
		}
	}
}

func TestRasterReference(t *testing.T) {
	for _, tex := range []string{
		`\includegraphics{plot.JPEG}`, `\includegraphics*[width=2in]{plot.png}`, "\\includegraphics %\n [trim={0 0 0 0}] {x.tiff}", `\% \includegraphics{a.jpg}`,
		`\includegraphics(x){a.png}`, `\includegraphics* [width=2in] "x"{a.png}`, `\includegraphics[width=2in]`, "% ignore\r\\includegraphics{plot.png}",
	} {
		if !rasterReference(tex) {
			t.Error(tex)
		}
	}
	for _, tex := range []string{`% \includegraphics{plot.png}`, `\includegraphics[width=2in]{plot.pdf}`, `\\includegraphics{plot.jpg}`} {
		if rasterReference(tex) {
			t.Error(tex)
		}
	}
}

type fixtureTools struct {
	t                       *testing.T
	root                    *os.Root
	commands                []string
	passes                  int
	log, images, info, bbox string
	chk                     ToolOutput
	fail, skip              string
	png                     []byte
	python                  func(string, []string) ToolOutput
	onCommand               func(string, string)
}

func fakeTools(t *testing.T, root *os.Root) *fixtureTools {
	t.Helper()
	var b bytes.Buffer
	if err := png.Encode(&b, image.NewRGBA(image.Rect(0, 0, 2, 2))); err != nil {
		t.Fatal(err)
	}
	return &fixtureTools{t: t, root: root, log: "Output written on paper.pdf\n", images: imageHeader, info: infoOutput, bbox: bboxOutput, png: b.Bytes()}
}

func (f *fixtureTools) options() ToolOptions {
	return ToolOptions{TrustDir: "/private/trust", ObserverToken: "/private/observer.token", LookPath: func(name string) (string, error) { return "/usr/bin/" + name, nil }, Run: f.run}
}

func (f *fixtureTools) run(_ context.Context, dir string, argv []string) (ToolOutput, error) {
	t := f.t
	t.Helper()
	home, err := os.UserHomeDir()
	if err != nil {
		t.Fatal(err)
	}
	args := strings.Join(argv, " ")
	cmd := argv[slices.Index(argv, "--")+1:]
	mount := "--bind"
	if slices.Contains([]string{"chktex", "pdfimages", "pdfinfo", "pdftotext"}, cmd[0]) {
		mount = "--ro-bind"
	}
	for _, required := range []string{
		"bwrap --unshare-net", "--unshare-pid", "--tmpfs / ", "--ro-bind-try /etc/alternatives/bibtex /etc/alternatives/bibtex",
		"--tmpfs " + home, "--tmpfs /private/trust/keys", "--ro-bind /dev/null /private/trust/credentials.env",
		"--ro-bind /dev/null /private/observer.token", mount + " " + dir + " /work", "--clearenv", "--chdir /work --",
	} {
		if !strings.Contains(args, required) {
			t.Fatalf("missing %s: %s", required, args)
		}
	}
	if strings.Contains(args, f.root.Name()) || strings.Contains(args, "--ro-bind / /") || strings.Contains(args, "--bind / /") {
		t.Fatalf("exposed run or host: %s", args)
	}
	name := cmd[0]
	f.commands = append(f.commands, name)
	if f.onCommand != nil {
		f.onCommand(name, dir)
	}
	if f.fail == name {
		return ToolOutput{ExitCode: 1}, nil
	}
	if f.skip == name {
		return ToolOutput{}, nil
	}
	write := func(path string, b []byte) {
		if err := os.WriteFile(filepath.Join(dir, path), b, 0600); err != nil {
			t.Fatal(err)
		}
	}
	if strings.HasPrefix(name, "pdf") && name != "pdflatex" {
		pdf, err := os.ReadFile(filepath.Join(dir, "paper.pdf"))
		if err != nil || string(pdf) != pdfBytes || !bytes.Equal(pdf, readTest(t, f.root, pdfFile)) || !strings.Contains(args, "--ro-bind "+dir+"/paper.pdf /work/paper.pdf") {
			t.Fatal("visual tool not bound to published bytes")
		}
	}
	switch name {
	case "python3":
		if f.python == nil || !strings.Contains(args, "--ro-bind "+dir+"/03_falsify/falsify.py /work/03_falsify/falsify.py") {
			t.Fatal("unauthorized Python")
		}
		return f.python(dir, cmd), nil
	case "pdflatex":
		if !slices.Contains(cmd, "-no-shell-escape") || slices.Contains(cmd, "-shell-escape") || !strings.Contains(args, "--ro-bind "+dir+"/paper.tex /work/paper.tex") {
			t.Fatal(cmd)
		}
		f.passes++
		if f.passes%3 != 0 {
			write("paper.log", []byte(majorLog))
			write("paper.pdf", []byte("%PDF-1.7\nearlier\n%%EOF"))
		} else {
			if _, err := os.Stat(filepath.Join(dir, "paper.pdf")); !errors.Is(err, os.ErrNotExist) {
				t.Fatal("stale pass PDF")
			}
			write("paper.log", []byte(f.log))
			write("paper.pdf", []byte(pdfBytes))
		}
	case "bibtex":
		if !slices.Equal(cmd, []string{"bibtex", "paper"}) {
			t.Fatal(cmd)
		}
	case "chktex":
		if !slices.Equal(cmd, []string{"chktex", "-q", "-f", "%k:%f:%l:%c:%n:%m\n", "-n1", "-n3", "-n8", "-n12", "-n13", "-n18", "-n24", "-n26", "-n36", "-n44", "paper.tex"}) {
			t.Fatal(cmd)
		}
		return f.chk, nil
	case "pdfimages":
		if !slices.Contains(cmd, "-list") {
			t.Fatal(cmd)
		}
		return ToolOutput{Stdout: []byte(f.images)}, nil
	case "pdfinfo":
		if !slices.Contains(cmd, "-box") {
			t.Fatal(cmd)
		}
		return ToolOutput{Stdout: []byte(f.info)}, nil
	case "pdftotext":
		if !slices.Contains(cmd, "-bbox-layout") {
			t.Fatal(cmd)
		}
		return ToolOutput{Stdout: []byte(f.bbox)}, nil
	case "pdftoppm":
		if strings.Join(cmd, " ") != "pdftoppm -png -r 150 paper.pdf page" {
			t.Fatal(cmd)
		}
		write("page-1.png", f.png)
	default:
		t.Fatal("unexpected tool", name)
	}
	return ToolOutput{}, nil
}

func TestF8F13IsolatedCompileExactPublication(t *testing.T) {
	root := bibRoot(t)
	putTest(t, root, pdfFile, []byte("stale"))
	putTest(t, root, "06_paper/unauthorized.sty", []byte("not an input"))
	fig := FigureInput{"06_paper/figure_inputs/phase.pdf", sumBytes([]byte("vector"))}
	putTest(t, root, fig.Path, []byte("vector"))
	f := fakeTools(t, root)
	f.onCommand = func(name, dir string) {
		if name == "pdflatex" && f.passes == 0 {
			var files []string
			err := filepath.WalkDir(dir, func(name string, d os.DirEntry, err error) error {
				if err == nil && !d.IsDir() {
					files = append(files, strings.TrimPrefix(name, dir+"/"))
				}
				return err
			})
			if err != nil || !slices.Equal(files, []string{"figure_inputs/phase.pdf", "paper.tex", "references.bib"}) {
				t.Fatal(files, err)
			}
		}
	}
	l, err := LintPDF(t.Context(), root, []FigureInput{fig}, f.options())
	if err != nil || len(l.Findings) > 0 || l.PageCount != 1 || len(l.Pages) != 1 || l.PaperPDFSHA256 != sumBytes([]byte(pdfBytes)) {
		t.Fatal(l, err)
	}
	if !slices.Equal(f.commands, strings.Fields("pdflatex bibtex pdflatex pdflatex chktex pdfimages pdfinfo pdftotext pdftoppm")) {
		t.Fatal(f.commands)
	}
	if l.Pages[0].Path != "06_paper/pages/page-01.png" || l.Pages[0].SHA256 != sumBytes(f.png) || !bytes.Equal(readTest(t, root, l.Pages[0].Path), f.png) {
		t.Fatal(l.Pages)
	}
	var disk PDFVisualLint
	if err := novelty.Decode(readTest(t, root, lintFile), &disk); err != nil || disk.PaperPDFSHA256 != sumBytes(readTest(t, root, pdfFile)) {
		t.Fatal(err, disk)
	}
	putTest(t, root, fig.Path, []byte("swapped"))
	if _, err := LintPDF(t.Context(), root, []FigureInput{fig}, f.options()); err == nil {
		t.Fatal("altered vector accepted")
	}
	for _, bad := range []string{"../bad.pdf", "06_paper/figure_inputs/../paper.pdf", "06_paper/figure_inputs/x.png", "06_paper/build_tables.py"} {
		if _, err := LintPDF(t.Context(), root, []FigureInput{{Path: bad}}, f.options()); err == nil {
			t.Error("unsafe inventory", bad)
		}
	}
}

func TestFigureInputsExcludeTeX(t *testing.T) {
	for _, ext := range []string{"tex", "tikz", "pgf", "pdf", "eps", "svg"} {
		t.Run(ext, func(t *testing.T) {
			root := bibRoot(t)
			f := fakeTools(t, root)
			name := "figure_inputs/nested/plot." + ext
			putTest(t, root, texFile, []byte(`\begin{tikzpicture}\draw (0,0)--(1,1);\end{tikzpicture}\includegraphics{`+name+`}`))
			allowed := ext == "pdf" || ext == "eps" || ext == "svg"
			data := []byte(`\cite{unverified}`)
			if allowed {
				data = []byte("vector")
			}
			fig := FigureInput{"06_paper/" + name, sumBytes(data)}
			putTest(t, root, fig.Path, data)
			lint, err := LintPDF(t.Context(), root, []FigureInput{fig}, f.options())
			if allowed && (err != nil || len(lint.Findings) != 0 || lint.PageCount != 1) {
				t.Fatal(lint, err)
			}
			if !allowed && (err == nil || len(f.commands) != 0) {
				t.Fatal("TeX figure reached compiler", err, f.commands)
			}
		})
	}
}

func TestChkTeXDiagnosticSeverity(t *testing.T) {
	const warning = "Warning:paper.tex:4:5:2:Non-breaking space before error message\n"
	for _, tc := range []struct {
		name             string
		output           ToolOutput
		warnings, errors int
		status           string
	}{
		{"error", ToolOutput{Stdout: []byte("Error:paper.tex:12:1:15:No match found\n"), ExitCode: 1}, 0, 1, C0NonwaivableFatal},
		{"error with zero exit", ToolOutput{Stderr: []byte("Error:paper.tex:12:1:15:No match found")}, 0, 1, C0NonwaivableFatal},
		{"unexpected", ToolOutput{Stdout: []byte("paper.tex:12:1:15:Warning: legacy format")}, 0, 1, C0NonwaivableFatal},
		{"unknown severity", ToolOutput{Stderr: []byte("warning:paper.tex:4:5:2:message")}, 0, 1, C0NonwaivableFatal},
		{"exit 1 silent", ToolOutput{ExitCode: 1}, 0, 1, C0NonwaivableFatal},
		{"exit 1 warning only", ToolOutput{Stdout: []byte(warning), ExitCode: 1}, 1, 1, C0NonwaivableFatal},
		{"warning", ToolOutput{Stdout: []byte(warning), ExitCode: 2}, 1, 0, C0WaivableFatal},
		{"warning with zero exit", ToolOutput{Stderr: []byte(warning)}, 1, 0, C0WaivableFatal},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root, o, f := mechanicalFixture(t)
			f.chk = tc.output
			r, err := RunMechanicalChecks(t.Context(), root, o)
			if err != nil || r.Attempt.Status != tc.status || hasCode(r.Attempt.Findings, C0ChkTeXError) != (tc.errors > 0) || hasCode(r.Attempt.Findings, C0ChkTeXWarn) != (tc.warnings > 0) {
				t.Fatal(r.Attempt, err)
			}
			var lint PDFVisualLint
			if err := novelty.Decode(readTest(t, root, lintFile), &lint); err != nil || lint.ChkTeXWarningCount != tc.warnings || lint.ChkTeXErrorCount != tc.errors {
				t.Fatal(lint, err)
			}
		})
	}
}

func TestPDFLintFindings(t *testing.T) {
	for _, c := range []struct {
		code   Contour0Code
		change func(*fixtureTools)
	}{
		{C0LaTeXCompileError, func(f *fixtureTools) { f.fail = "bibtex" }},
		{C0LaTeXCompileError, func(f *fixtureTools) { f.skip = "pdflatex" }},
		{C0LaTeXUndefRef, func(f *fixtureTools) { f.log = "LaTeX Warning: There were undefined references." }},
		{C0LaTeXOverfullMicro, func(f *fixtureTools) { f.log = microLog }},
		{C0LaTeXOverfullMajor, func(f *fixtureTools) { f.log = majorLog }},
		{C0ChkTeXWarn, func(f *fixtureTools) {
			f.chk = ToolOutput{Stdout: []byte("Warning:paper.tex:4:5:2:Non-breaking space"), ExitCode: 2}
		}},
		{C0ChkTeXError, func(f *fixtureTools) { f.chk = ToolOutput{Stderr: []byte("Error 15: no match found"), ExitCode: 2} }},
		{C0RasterPDF, func(f *fixtureTools) { f.images += " 1 0 image 20 50\n" }},
		{C0TextOverlap, func(f *fixtureTools) { f.bbox = strings.Replace(f.bbox, "19.5", "19.49", 1) }},
		{C0MarginOutOfBounds, func(f *fixtureTools) {
			f.log = microLog
			f.bbox = strings.Replace(f.bbox, `xMin="10"`, `xMin="-0.501"`, 1)
		}},
		{C0RasterTeX, func(f *fixtureTools) { putTest(t, f.root, texFile, []byte(`\includegraphics{photo.jpg}`)) }},
		{C0LaTeXUnsupportedEnv, func(f *fixtureTools) { putTest(t, f.root, texFile, []byte(`\newenvironment{modeldefinition}{}{}`)) }},
	} {
		t.Run(string(c.code), func(t *testing.T) {
			root := bibRoot(t)
			f := fakeTools(t, root)
			c.change(f)
			l, err := LintPDF(t.Context(), root, nil, f.options())
			if err != nil || !hasCode(l.Findings, c.code) {
				t.Fatal(l, err)
			}
			switch c.code {
			case C0LaTeXCompileError:
				if l.PaperPDFSHA256 != "" || len(l.Pages) > 0 {
					t.Fatal("stale output")
				}
			case C0LaTeXUnsupportedEnv, C0RasterTeX:
				if len(f.commands) > 0 {
					t.Fatal("unsafe TeX executed")
				}
			case C0MarginOutOfBounds:
				if l.MarginViolations != 1 || !hasCode(l.Findings, C0LaTeXOverfullMajor) || hasCode(l.Findings, C0LaTeXOverfullMicro) {
					t.Fatal(l)
				}
			case C0TextOverlap:
				if l.TextOverlapCount != 1 {
					t.Fatal(l)
				}
			case C0RasterPDF:
				if l.RasterImageCount != 1 {
					t.Fatal(l)
				}
			case C0ChkTeXWarn:
				if l.ChkTeXWarningCount != 1 || l.ChkTeXErrorCount != 0 {
					t.Fatal(l)
				}
			case C0ChkTeXError:
				if l.ChkTeXErrorCount == 0 {
					t.Fatal(l)
				}
			}
		})
	}
}

func TestLayoutEdgesAndMultiplePages(t *testing.T) {
	boxes, err := pageBounds([]byte("Pages: 2\nPage 1 MediaBox: 0 0 100 100\nPage 2 MediaBox: 0 0 50 80\n"))
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		x, y    string
		overlap int
	}{{"9.5", "9.49", 0}, {"9.49", "9.5", 0}, {"9.499", "9.499", 1}, {"0", "0", 1}} {
		xml := fmt.Sprintf(`<doc><page><word xMin="0" yMin="0" xMax="10" yMax="10">a</word><word xMin="%s" yMin="%s" xMax="10" yMax="10">a</word></page><page><word xMin="-0.5" yMin="-0.5" xMax="50.5" yMax="80.5">a</word></page></doc>`, tc.x, tc.y)
		l := PDFVisualLint{}
		if err := checkLayout(&l, boxes, []byte(xml)); err != nil || l.PageCount != 2 || l.TextOverlapCount != tc.overlap || l.MarginViolations != 0 {
			t.Fatal(tc, l, err)
		}
	}
	for _, bad := range []string{`<page>`, `<page><word/></page>`, strings.Replace(bboxOutput, "19.5", "NaN", 1), `<doc></doc>`} {
		if checkLayout(&PDFVisualLint{}, boxes[:1], []byte(bad)) == nil {
			t.Fatalf("accepted %s", bad)
		}
	}
}

func TestLayoutFontSlotsAndStrictXML(t *testing.T) {
	bounds := []box{{0, 0, 100, 200}}
	raw := strings.Replace(bboxOutput, "one", "\x01", 1)
	input := []byte(raw)
	var l PDFVisualLint
	if err := checkLayout(&l, bounds, input); err != nil || l.PageCount != 1 || len(l.Findings) != 0 {
		t.Fatal(l, err)
	}
	if string(input) != raw {
		t.Error("checkLayout mutated its input")
	}
	for _, bad := range []string{
		strings.Replace(raw, "<page ", "<page\x01", 1),
		strings.Replace(raw, "<word ", "<word\x01", 1),
		strings.Replace(raw, " yMin", "\x01yMin", 1),
		strings.Replace(raw, "</word>", "</word\x01>", 1),
		strings.Replace(raw, "</page>", "</page\x7f>", 1),
		strings.Replace(raw, "</word>", "</line>", 1),
		strings.Replace(raw, `xMin="10"`, `xMin="bad"`, 1),
		strings.Replace(raw, "two", "\xff", 1),
		strings.Replace(raw, "two", "<page/>", 1),
		`<doc/>`,
	} {
		if err := checkLayout(&PDFVisualLint{}, bounds, []byte(bad)); !errors.Is(err, errPDFTool) {
			t.Errorf("expected errPDFTool for %q, got %v", bad, err)
		}
	}
}

func TestLayoutTeXNegationOverstrike(t *testing.T) {
	for _, tc := range []struct {
		name, first, second string
		width, height       float64
		overlaps            int
	}{
		{"notin", "∈", "/", 16, 16, 0},
		{"reversed and trimmed", " / ", " &lt;\n", 10, 10, 0},
		{"slot before equals", "\x01=", "/", 10, 10, 1},
		{"slot after slash", "/\x01", "=", 10, 10, 1},
		{"DEL before less than", "\x7f&lt;", "/", 10, 10, 1},
		{"slash on slash", "/", "/", 10, 10, 1},
		{"slash and prose", "/", "foo", 10, 10, 1},
		{"non-relation glyph", "/", "+", 10, 10, 1},
		{"wide relation", "∈", "/", 16.01, 10, 1},
		{"tall slash", "/", "=", 10, 16.01, 1},
		{"multiple relations", "/", "≤≥", 10, 10, 1},
		{"multiple slashes", "//", "=", 10, 10, 1},
		{"font slot still occupies space", "\x01", "/", 10, 10, 1},
		{"prose", "one", "two", 10, 10, 1},
		{"numbers", "1", "2", 10, 10, 1},
	} {
		first := fmt.Sprintf(`<word xMin="0" yMin="0" xMax="%g" yMax="%g">%s</word>`, tc.width, tc.height, tc.first)
		second := fmt.Sprintf(`<word xMin="0" yMin="0" xMax="10" yMax="10">%s</word>`, tc.second)
		check := func(t *testing.T, a, b string) {
			t.Helper()
			raw := "<page>" + a + b + "</page>"
			var l PDFVisualLint
			if err := checkLayout(&l, []box{{0, 0, 100, 100}}, []byte(raw)); err != nil || l.TextOverlapCount != tc.overlaps || hasCode(l.Findings, C0TextOverlap) != (tc.overlaps > 0) {
				t.Fatal(l, err)
			}
		}
		t.Run(tc.name, func(t *testing.T) { check(t, first, second) })
		t.Run(tc.name+" reversed", func(t *testing.T) { check(t, second, first) })
	}
}

func previousRenders(t *testing.T, f *fixtureTools, count int) PDFVisualLint {
	t.Helper()
	dir := t.TempDir()
	for i := 1; i <= count; i++ {
		if err := os.WriteFile(filepath.Join(dir, fmt.Sprintf("page-%d.png", i)), f.png, 0600); err != nil {
			t.Fatal(err)
		}
	}
	old := PDFVisualLint{SchemaVersion: PDFVisualLintSchema, PageCount: count}
	if err := publishPages(f.root, dir, &old); err != nil {
		t.Fatal(err)
	}
	putTest(t, f.root, lintFile, testWire(t, old))
	return old
}

func TestRerenderWithFewerPages(t *testing.T) {
	root := bibRoot(t)
	f := fakeTools(t, root)
	old := previousRenders(t, f, 2)
	if _, err := LintPDF(t.Context(), root, nil, f.options()); err != nil {
		t.Fatal(err)
	}
	if _, err := root.Stat(old.Pages[1].Path); !errors.Is(err, os.ErrNotExist) {
		t.Fatal("stale render survived")
	}
	putTest(t, root, old.Pages[1].Path, []byte("unknown page"))
	if _, err := LintPDF(t.Context(), root, nil, f.options()); err == nil {
		t.Fatal("untracked page not rejected")
	}
	if string(readTest(t, root, old.Pages[1].Path)) != "unknown page" {
		t.Fatal("removed unowned output")
	}
}

func linkRender(t *testing.T, root *os.Root, page PageRender, kind string) string {
	t.Helper()
	const target = "06_paper/target.png"
	if err := root.Rename(page.Path, target); err != nil {
		t.Fatal(err)
	}
	if kind == "hardlink" {
		if err := root.Link(target, page.Path); err != nil {
			t.Fatal(err)
		}
		if st, err := root.Lstat(page.Path); err != nil || st.Sys().(*syscall.Stat_t).Nlink != 2 {
			t.Fatal("expected two links", err)
		}
	} else if err := root.Symlink("../target.png", page.Path); err != nil {
		t.Fatal(err)
	}
	if sumBytes(readTest(t, root, page.Path)) != page.SHA256 {
		t.Fatal("linked render must match the previous digest")
	}
	return target
}

func requireRejectedRerender(t *testing.T, f *fixtureTools, protected []string) {
	t.Helper()
	type snapshot struct {
		info os.FileInfo
		data []byte
	}
	before := make(map[string]snapshot)
	for _, name := range protected {
		info, err := f.root.Lstat(name)
		if err != nil {
			t.Fatal(err)
		}
		before[name] = snapshot{info, readTest(t, f.root, name)}
	}
	if _, err := LintPDF(t.Context(), f.root, nil, f.options()); err == nil {
		t.Fatal("accepted an unverified page")
	}
	for name, want := range before {
		info, err := f.root.Lstat(name)
		if err != nil || !os.SameFile(want.info, info) || !bytes.Equal(readTest(t, f.root, name), want.data) {
			t.Errorf("removed, replaced or changed %s: %v", name, err)
		}
	}
}

func TestRerenderChecksAllExcessBeforeRemoval(t *testing.T) {
	for _, mode := range []string{"shrink", "compile failure"} {
		// Page 1 is replaced on shrink; pages 2 and 3 are excess in both modes.
		for _, tc := range []struct {
			kind string
			page int
		}{
			{"hardlink", 1}, {"symlink", 1}, {"hardlink", 3}, {"symlink", 3}, {"tampered", 3}, {"unowned", 4},
		} {
			t.Run(fmt.Sprintf("%s/page-%02d/%s", mode, tc.page, tc.kind), func(t *testing.T) {
				root := bibRoot(t)
				f := fakeTools(t, root)
				old := previousRenders(t, f, 3)
				protected := []string{lintFile, old.Pages[1].Path, old.Pages[2].Path}
				if mode == "compile failure" {
					f.fail = "pdflatex"
				}
				if mode == "compile failure" || tc.page == 1 {
					protected = append(protected, old.Pages[0].Path)
				}
				switch tc.kind {
				case "unowned":
					const path = "06_paper/pages/page-04.png"
					putTest(t, root, path, f.png)
					protected = append(protected, path)
				case "tampered":
					putTest(t, root, old.Pages[tc.page-1].Path, []byte("unverified"))
				default:
					protected = append(protected, linkRender(t, root, old.Pages[tc.page-1], tc.kind))
				}
				requireRejectedRerender(t, f, protected)
			})
		}
	}
}

func TestRerenderAfterCompileFailure(t *testing.T) {
	root := bibRoot(t)
	f := fakeTools(t, root)
	f.info = "Pages: 2\nPage 1 MediaBox: 0 0 100 100\nPage 2 MediaBox: 0 0 100 100\n"
	f.bbox = `<doc><page/><page/></doc>`
	f.onCommand = func(name, dir string) {
		if name == "pdftoppm" {
			if err := os.WriteFile(filepath.Join(dir, "page-2.png"), f.png, 0600); err != nil {
				t.Fatal(err)
			}
		}
	}
	old, err := LintPDF(t.Context(), root, nil, f.options())
	if err != nil || len(old.Pages) != 2 || len(old.Findings) != 0 {
		t.Fatal(old, err)
	}
	f = fakeTools(t, root)
	f.fail = "pdflatex"
	failed, err := LintPDF(t.Context(), root, nil, f.options())
	if err != nil || !hasCode(failed.Findings, C0LaTeXCompileError) || len(failed.Pages) != 0 || !bytes.Equal(readTest(t, root, lintFile), testWire(t, failed)) {
		t.Fatal(failed, err)
	}
	for _, p := range old.Pages {
		if _, err := root.Stat(p.Path); !errors.Is(err, os.ErrNotExist) {
			t.Fatal("render survived empty lint", p.Path, err)
		}
	}
	f.fail = ""
	fixed, err := LintPDF(t.Context(), root, nil, f.options())
	if err != nil || len(fixed.Pages) != 1 || len(fixed.Findings) != 0 || verifyPages(root, fixed.Pages) != nil {
		t.Fatal(fixed, err)
	}
}

func TestCompileFailureDoesNotRetireChangedPage(t *testing.T) {
	root := bibRoot(t)
	f := fakeTools(t, root)
	old, err := LintPDF(t.Context(), root, nil, f.options())
	if err != nil || len(old.Pages) != 1 {
		t.Fatal(old, err)
	}
	name := old.Pages[0].Path
	putTest(t, root, name, []byte("changed"))
	f.fail = "pdflatex"
	if _, err := LintPDF(t.Context(), root, nil, f.options()); err == nil {
		t.Fatal("published empty inventory over an unverified render")
	}
	if string(readTest(t, root, name)) != "changed" || !bytes.Equal(readTest(t, root, lintFile), testWire(t, old)) {
		t.Fatal("retired changed render or replaced its previous inventory")
	}
}

func TestPDFInfrastructureFailsClosed(t *testing.T) {
	root := bibRoot(t)
	for _, missing := range pdfTools {
		f := fakeTools(t, root)
		o := f.options()
		o.LookPath = func(name string) (string, error) {
			if name == missing {
				return "", os.ErrNotExist
			}
			return name, nil
		}
		if _, err := LintPDF(t.Context(), root, nil, o); !errors.Is(err, ErrMissingTool) || !strings.Contains(err.Error(), missing) || len(f.commands) > 0 {
			t.Errorf("%s: %v", missing, err)
		}
	}
	for _, skip := range []string{"pdfimages", "pdfinfo", "pdftotext", "pdftoppm"} {
		f := fakeTools(t, root)
		f.skip = skip
		if _, err := LintPDF(t.Context(), root, nil, f.options()); err == nil {
			t.Error("accepted empty result", skip)
		}
	}
	f := fakeTools(t, root)
	f.onCommand = func(name, _ string) {
		if name == "chktex" {
			putTest(t, root, pdfFile, []byte("replaced"))
		}
	}
	if _, err := LintPDF(t.Context(), root, nil, f.options()); err == nil {
		t.Fatal("did not notice stale published bytes")
	}
}
