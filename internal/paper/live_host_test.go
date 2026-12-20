//go:build host_lean

package paper

import (
	"bytes"
	"context"
	"crypto/sha256"
	"fmt"
	"image"
	"image/png"
	"net"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
)

// F8-live: no provider sessions, ambient home, or real trust material. All
// probes run in production bwrap namespaces; missing tools are test failures.
type liveHost struct {
	root  *os.Root
	tools ToolOptions
	probe string
}

func loopbackCanary(t *testing.T) int {
	t.Helper()
	ln, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { ln.Close() })
	// A refused connection to a closed host port would prove nothing.
	conn, err := net.DialTimeout("tcp4", ln.Addr().String(), time.Second)
	if err != nil {
		t.Fatal(err)
	}
	conn.Close()
	return ln.Addr().(*net.TCPAddr).Port
}

func newLiveHost(t *testing.T) liveHost {
	t.Helper()
	root := testRoot(t)
	base := root.Name()
	t.Setenv("HOME", filepath.Join(base, "home"))
	t.Setenv("TMPDIR", base)
	t.Setenv("PATH", "/usr/bin:/bin")
	const observer = "home/.local/state/ar-observer/observer.token"
	hidden := []string{"parent.canary", "sibling/c1_review.json", "home/private.canary"}
	for _, key := range []string{"owner", "sweep", "redteam-google", "redteam-openai", "redteam-anthropic", "redteam-deepseek"} {
		hidden = append(hidden, "trust/keys/"+key+".ed25519")
	}
	masked := []string{"trust/credentials.env", observer}
	stages := []string{challengeFile, admission.ClearancePath, admission.ScriptPath, "04_proof/Solution/Main.lean", auditFile}
	files := slices.Concat(hidden, masked)
	for _, name := range stages {
		files = append(files, "evidence/"+name)
	}
	for _, name := range files {
		putTest(t, root, name, []byte("canary:"+name))
		t.Cleanup(func() {
			if string(readTest(t, root, name)) != "canary:"+name {
				t.Errorf("host canary changed: %s", name)
			}
		})
	}
	if err := root.Mkdir("staging", 0700); err != nil {
		t.Fatal(err)
	}
	ns, err := os.Readlink("/proc/self/ns/net")
	if err != nil {
		t.Fatal(err)
	}
	config := fmt.Sprintf("base, hidden, masked, stages, host_net, port = %q, %s, %s, %s, %q, %d\n",
		base, testWire(t, hidden), testWire(t, masked), testWire(t, stages), ns, loopbackCanary(t))
	tools := ToolOptions{TrustDir: filepath.Join(base, "trust"), ObserverToken: filepath.Join(base, observer)}
	return liveHost{root, tools, config + liveProbe}
}

// This code also runs in the signed oracle under -O. Never use Python assert.
const liveProbe = `
def probe(role, inputs=()):
    import errno, os, socket, stat
    from pathlib import Path
    root = Path(base)
    evidence = root / 'evidence'

    def denied(path, mode):
        try:
            with path.open(mode):
                raise RuntimeError(f'unexpected {mode} access: {path}')
        except OSError as e:
            if e.errno not in (errno.ENOENT, errno.EROFS, errno.EACCES, errno.EPERM):
                raise

    def readonly(path):
        if not path.read_bytes() or not os.statvfs(path).f_flag & os.ST_RDONLY:
            raise RuntimeError(f'missing or writable input: {path}')
        denied(path, 'r+b')

    for name in hidden:
        denied(root / name, 'rb')
        denied(root / name, 'r+b')
    if any((root / 'trust/keys').iterdir()) or (root / 'sibling').exists():
        raise RuntimeError('visible keys or sibling directory')
    for name in masked:
        path = root / name
        info = path.stat()
        flags = os.statvfs(path).f_flag
        if not stat.S_ISCHR(info.st_mode) or info.st_rdev != os.stat('/dev/null').st_rdev or not flags & os.ST_RDONLY:
            raise RuntimeError(f'not a read-only /dev/null mask: {path}')
        # Rootless bwrap can additionally set nodev on the device bind.
        if flags & os.ST_NODEV:
            denied(path, 'rb')
        elif path.read_bytes():
            raise RuntimeError(f'nonempty device mask: {path}')

    if role == 'c0':
        for name in stages:
            denied(evidence / name, 'rb')
            denied(evidence / name, 'r+b')
        for name in inputs:
            readonly(Path(name))
        if Path.cwd() != Path('/work') or os.readlink('/proc/self/ns/net') == host_net:
            raise RuntimeError('missing C0 workspace or network isolation')
        with socket.socket() as sock:
            sock.settimeout(1)
            if sock.connect_ex(('127.0.0.1', port)) not in (errno.ECONNREFUSED, errno.ENETUNREACH, errno.EHOSTUNREACH):
                raise RuntimeError('host loopback not isolated')
        return

    if Path.cwd() != evidence or (root / 'staging').exists() or (root / 'private').exists():
        raise RuntimeError('wrong role workspace')
    for name in stages:
        path = evidence / name
        if path.read_text() != 'canary:evidence/' + name:
            raise RuntimeError(f'wrong evidence: {name}')
        readonly(path)
        denied(path.parent / 'new-file', 'xb')
    # Only the disposable transcript and provider refresh file are writable
    # host mounts, plus staging for the drafter. Never expose host settings.
    import json
    home = root / 'home'
    agy = home / '.gemini/antigravity-cli'
    settings, onboarding = agy / 'settings.json', agy / 'cache/onboarding.json'
    agy_auth, pi_auth = agy / 'antigravity-oauth-token', home / '.pi/agent/auth.json'
    brain, session = agy / 'brain', Path('/run/ar-transcript')
    blocked = [home / '.local/share/devin/credentials.toml', home / '.gemini/config/mcp_config.json', brain / 'host.canary']
    if family == 'anthropic':
        auth, transcript = agy_auth, brain
        expected_auth = {'access_token': 'fixture-a'}
        blocked.append(pi_auth)
        if session.exists():
            raise RuntimeError('unexpected Pi session mount')
        readonly(settings)
        readonly(onboarding)
        config = json.loads(settings.read_bytes())
        workspaces = [str(evidence)] + (['/out'] if role == 'drafter' else [])
        if (config.get('useG1Credits') is not False or config.get('trustedWorkspaces') != workspaces or
                config.get('altScreenMode') != 'never' or config.get('toolPermission') != 'always-proceed'):
            raise RuntimeError('unsafe agy settings')
        state = json.loads(onboarding.read_bytes())
        if (state.get('onboardingComplete') is not True or state.get('consumerOnboardingComplete') is not True or
                state.get('enterpriseOnboardingComplete') is not False):
            raise RuntimeError('wrong agy onboarding state')
    else:
        auth, transcript = pi_auth, session
        blocked.extend([agy_auth, settings, onboarding])
        if brain.exists():
            raise RuntimeError('unexpected agy brain mount')
        if family == 'google':
            expected_auth = {'google-ai-ultra': {'access': 'fixture-g'}}
        elif family == 'deepseek':
            expected_auth = {'opencode-go': {'key': 'fixture-ds'}}
        else:
            expected_auth = {'openai': {'access': 'fixture-o'}}
    for path in blocked:
        denied(path, 'rb')
        denied(path, 'r+b')
    if json.loads(auth.read_bytes()) != expected_auth:
        raise RuntimeError('wrong or unfiltered provider credentials')
    if any(transcript.iterdir()):
        raise RuntimeError('transcript exposes private siblings')
    (transcript / 'probe').write_text('isolated')
    auth.write_text('refreshed')
    expected = [str(transcript), str(auth)]
    if role == 'drafter':
        expected.append('/out')
    dev = evidence.stat().st_dev
    device = f'{os.major(dev)}:{os.minor(dev)}'
    mounts = [line.split() for line in Path('/proc/self/mountinfo').read_text().splitlines()]
    writable = [m[4] for m in mounts if m[2] == device and 'rw' in m[5].split(',')]
    if sorted(writable) != sorted(expected):
        raise RuntimeError(f'unexpected writable host mounts: {writable}')
    if role == 'drafter':
        Path('/out/paper.tex').write_text('staged')
    else:
        if Path('/out').exists():
            raise RuntimeError('reviewer has /out')
        denied(Path('/out/paper.tex'), 'xb')
`

const launchPCProbe = `
import os, runpy, sys
from pathlib import Path
from types import SimpleNamespace
runner, base, role, family, code = sys.argv[1:]
root = Path(base)
args = SimpleNamespace(role=role, family=family, trust_dir=str(root/'trust'), bwrap_bin='/usr/bin/bwrap')
staging = root/'staging' if role == 'drafter' else None
pc = runpy.run_path(runner)
private = root/'private'
transcript = private/'transcript'
transcript.mkdir(mode=0o700, parents=True)
mount, _ = pc['oauth_mount'](args, root/'home', private)
config = pc['agy_config_mounts'](args, root/'home', root/'evidence', private, staging)
cmd = pc['sandbox'](args, root/'home', root/'evidence', mount, staging, transcript, config)
os.execv(cmd[0], cmd + ['/usr/bin/python3', '-I', '-B', '-c', code])
`

func requireLiveProbe(t *testing.T, dir string, argv []string) {
	t.Helper()
	out, err := runTool(t.Context(), dir, argv)
	if err != nil || out.ExitCode != 0 || string(out.Stdout) != "F8-live OK\n" {
		t.Fatalf("live namespace probe: %v, exit %d: %s %s", err, out.ExitCode, out.Stdout, out.Stderr)
	}
}

func TestF8LiveDrafterAndPC(t *testing.T) {
	runner, err := filepath.Abs("../../scripts/ar-pc-runner.py")
	if err != nil {
		t.Fatal(err)
	}
	for _, role := range []string{"drafter", "router", "formalist", "a_star", "editor"} {
		for _, family := range []string{"openai", "google", "anthropic", "deepseek"} {
			t.Run(role+"/"+family, func(t *testing.T) {
				h := newLiveHost(t)
				// Drafting, mechanical repair and rebuttal use the same role.
				const agy = "home/.gemini/antigravity-cli/"
				canaries := map[string]string{
					"home/.pi/agent/auth.json":                 `{"google-ai-ultra":{"access":"fixture-g"},"openai":{"access":"fixture-o"},"opencode-go":{"key":"fixture-ds"}}`,
					"home/.local/share/devin/credentials.toml": "[auth]\naccess_token=\"fixture-d\"\n",
					"home/.gemini/config/mcp_config.json":      `{"host":true}`,
					agy + "antigravity-oauth-token":            `{"access_token":"fixture-a"}`,
					agy + "brain/host.canary":                  "host brain",
					agy + "settings.json":                      `{"host":true}`,
					agy + "cache/onboarding.json":              `{"host":true}`,
				}
				for path, data := range canaries {
					putTest(t, h.root, path, []byte(data))
				}
				code := h.probe + fmt.Sprintf("\nfamily = %q\nprobe(%q)\nprint('F8-live OK')", family, role)
				requireLiveProbe(t, h.root.Name(), []string{"/usr/bin/python3", "-I", "-B", "-c", launchPCProbe, runner, h.root.Name(), role, family, code})
				for path, data := range canaries {
					if string(readTest(t, h.root, path)) != data {
						t.Fatalf("host canary changed: %s", path)
					}
				}
				if string(readTest(t, h.root, "private/transcript/probe")) != "isolated" {
					t.Fatal("missing private transcript")
				}
				auth := "private/auth.json"
				if family == "anthropic" {
					auth = "private/antigravity-oauth-token"
				}
				if string(readTest(t, h.root, auth)) != "refreshed" {
					t.Fatal("refresh did not reach the private auth copy")
				}
				if role == "drafter" && string(readTest(t, h.root, "staging/paper.tex")) != "staged" {
					t.Fatal("draft did not reach the private host staging directory")
				}
			})
		}
	}
}

// Probe each tool's exact mount/namespace prefix, then execute the original
// command unmodified. No synthetic exit codes, logs, PDFs or tool outputs.
func (h liveHost) probePDF(t *testing.T, dir string, argv []string) {
	t.Helper()
	start := slices.Index(argv, "--") + 1
	if start == 0 || start >= len(argv) || argv[0] != "bwrap" || !slices.Contains(argv[:start], "--unshare-net") {
		t.Fatal("missing real C0 network sandbox")
	}
	cmd := argv[start:]
	inputs := []string{"paper.pdf"}
	switch cmd[0] {
	case "pdflatex", "bibtex":
		inputs = []string{"paper.tex", "references.bib"}
		if cmd[0] == "pdflatex" && !slices.Contains(cmd, "-no-shell-escape") {
			t.Fatal("shell escape not disabled")
		}
	case "chktex":
		inputs = []string{"paper.tex"}
		if !slices.Contains(cmd, "%k:%f:%l:%c:%n:%m\n") {
			t.Fatal("missing typed ChkTeX diagnostics")
		}
	}
	code := h.probe + fmt.Sprintf("\nprobe('c0', %s)\nprint('F8-live OK')", testWire(t, inputs))
	requireLiveProbe(t, dir, append(slices.Clone(argv[:start]), "/usr/bin/python3", "-I", "-B", "-c", code))
}

const liveBib = `@book{one, author={Smith, Jane}, title={Linear Algebra}, publisher={Example Press}, year={2025}}`

func manuscript(body string) []byte {
	return []byte(`\documentclass{article}
\usepackage{graphicx}
\begin{document}
For every real number $x$, the identity $x+x=2x$ follows by distributivity~\cite{one}.
` + body + `
\bibliographystyle{plain}
\bibliography{references}
\end{document}
`)
}

func (h liveHost) lint(t *testing.T, body string, figures ...FigureInput) PDFVisualLint {
	t.Helper()
	putTest(t, h.root, texFile, manuscript(body))
	putTest(t, h.root, bibFile, []byte(liveBib))
	l, err := LintPDF(t.Context(), h.root, figures, h.tools)
	if err != nil || !bytes.Equal(readTest(t, h.root, lintFile), testWire(t, l)) {
		t.Fatalf("live PDF lint: %v, %+v", err, l)
	}
	return l
}

func requireLiveStatus(t *testing.T, l PDFVisualLint, code Contour0Code, status string) {
	t.Helper()
	m := MechanicalResult{Attempt: Contour0AttemptReceipt{Findings: l.Findings}}
	result, err := m.finish()
	if err != nil || result.Attempt.Status != status || code != "" && !hasCode(l.Findings, code) {
		t.Fatalf("expected %s / %s: %v, %+v", status, code, err, l)
	}
	for _, f := range l.Findings {
		if f.Code != code {
			t.Fatalf("unexpected additional finding: %+v", f)
		}
	}
}

func TestF8LiveContour0PDF(t *testing.T) {
	h := newLiveHost(t)
	var commands []string
	var compiled []byte
	h.tools.Run = func(ctx context.Context, dir string, argv []string) (ToolOutput, error) {
		h.probePDF(t, dir, argv)
		name := argv[slices.Index(argv, "--")+1]
		commands = append(commands, name)
		out, err := runTool(ctx, dir, argv)
		if err != nil || out.ExitCode != 0 {
			t.Fatalf("%s: %v, exit %d: %s %s", name, err, out.ExitCode, out.Stdout, out.Stderr)
		}
		if name == "pdflatex" {
			compiled, err = os.ReadFile(filepath.Join(dir, "paper.pdf"))
		}
		return out, err
	}
	l := h.lint(t, `For example, $2 \cdot 3 \notin S$.`)
	requireLiveStatus(t, l, "", C0Pass)
	if l.TextOverlapCount != 0 {
		t.Fatalf("unexpected math overlap: %+v", l)
	}
	if strings.Join(commands, " ") != "pdflatex bibtex pdflatex pdflatex chktex pdfimages pdfinfo pdftotext pdftoppm" {
		t.Fatal(commands)
	}
	if !bytes.Equal(compiled, readTest(t, h.root, pdfFile)) || l.PaperPDFSHA256 != fmt.Sprintf("%x", sha256.Sum256(compiled)) || l.RasterImageCount != 0 {
		t.Fatal("published PDF differs from final pass or contains raster images", l)
	}
	checkLivePage(t, h.root, l)
	t.Logf("PASS, %d page, 0 raster images, PDF SHA-256 %s", l.PageCount, l.PaperPDFSHA256)
}

func checkLivePage(t *testing.T, root *os.Root, l PDFVisualLint) {
	t.Helper()
	if l.PageCount != 1 || len(l.Pages) != 1 || l.Pages[0].Path != "06_paper/pages/page-01.png" {
		t.Fatal(l.Pages)
	}
	page := readTest(t, root, l.Pages[0].Path)
	cfg, err := png.DecodeConfig(bytes.NewReader(page))
	if err != nil || cfg.Width < 1000 || cfg.Height < 1000 || sumBytes(page) != l.Pages[0].SHA256 {
		t.Fatal("bad page render", cfg, err)
	}
}

func TestLiveContour0Diagnostics(t *testing.T) {
	t.Run("text overlap", func(t *testing.T) {
		l := newLiveHost(t).lint(t, `\par\noindent\rlap{collision}overlap`)
		requireLiveStatus(t, l, C0TextOverlap, C0NonwaivableFatal)
		if l.TextOverlapCount < 1 {
			t.Fatal(l)
		}
	})
	t.Run("warning", func(t *testing.T) {
		l := newLiveHost(t).lint(t, `See \cite{one}.`)
		requireLiveStatus(t, l, C0ChkTeXWarn, C0WaivableFatal)
		if l.ChkTeXWarningCount != 1 || l.ChkTeXErrorCount != 0 || !strings.HasPrefix(l.Findings[0].Detail, "Warning:paper.tex:") {
			t.Fatal(l)
		}
	})
	t.Run("error", func(t *testing.T) {
		// ChkTeX 1.7.8 treats a lone brace as a warning. A split argument
		// compiles in TeX but reliably triggers the real ChkTeX error 14.
		l := newLiveHost(t).lint(t, "\\begin\n{center}A centered line.\\end\n{center}")
		requireLiveStatus(t, l, C0ChkTeXError, C0NonwaivableFatal)
		if l.ChkTeXErrorCount < 1 || !strings.HasPrefix(l.Findings[0].Detail, "Error:paper.tex:") || !strings.Contains(l.Findings[0].Detail, ":14:") {
			t.Fatal(l)
		}
	})
	for _, tc := range []struct {
		pt     int
		code   Contour0Code
		status string
	}{{3, C0LaTeXOverfullMicro, C0WaivableFatal}, {4, C0LaTeXOverfullMajor, C0NonwaivableFatal}} {
		t.Run(string(tc.code), func(t *testing.T) {
			l := newLiveHost(t).lint(t, fmt.Sprintf(`\hbox to 10pt{\kern%dpt}`, 10+tc.pt))
			requireLiveStatus(t, l, tc.code, tc.status)
			if len(l.Findings) != 1 || l.Findings[0].OverfullPt != float64(tc.pt) || l.MarginViolations != 0 {
				t.Fatal(l)
			}
		})
	}
}

func TestLiveContour0Raster(t *testing.T) {
	h := newLiveHost(t)
	var picture bytes.Buffer
	if err := png.Encode(&picture, image.NewGray(image.Rect(0, 0, 8, 8))); err != nil {
		t.Fatal(err)
	}
	const include = `\includegraphics{plot.png}`
	putTest(t, h.root, "06_paper/plot.png", picture.Bytes())
	l := h.lint(t, include)
	requireLiveStatus(t, l, C0RasterTeX, C0NonwaivableFatal)
	if l.PaperPDFSHA256 != "" {
		t.Fatal("raster TeX reached compiler")
	}
	// Source rejection precedes compilation. Independently embed the PNG
	// in a PDF figure so only pdfimages can detect it in the next build.
	putTest(t, h.root, "carrier/plot.png", picture.Bytes())
	putTest(t, h.root, "carrier/plot.tex", []byte(`\documentclass{article}\usepackage{graphicx}\pagestyle{empty}\begin{document}`+include+`\end{document}`))
	out, err := h.tools.isolated(t.Context(), filepath.Join(h.root.Name(), "carrier"), []string{"plot.tex", "plot.png"}, "pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "plot.tex")
	if err != nil || out.ExitCode != 0 {
		t.Fatalf("raster carrier: %v %s %s", err, out.Stdout, out.Stderr)
	}
	pdf := readTest(t, h.root, "carrier/plot.pdf")
	fig := FigureInput{"06_paper/figure_inputs/plot.pdf", sumBytes(pdf)}
	putTest(t, h.root, fig.Path, pdf)
	l = h.lint(t, `\includegraphics[width=80pt]{figure_inputs/plot.pdf}`, fig)
	requireLiveStatus(t, l, C0RasterPDF, C0NonwaivableFatal)
	if l.RasterImageCount < 1 || l.PageCount != 1 {
		t.Fatal(l)
	}
}

const emitMetrics = `
import sys
if sys.argv[1:] == ['--emit-table-metrics', 'table_metrics.json']:
    import hashlib, json
    from pathlib import Path
    probe('c0', [__file__])
    if not sys.flags.dont_write_bytecode:
        raise RuntimeError('missing -B')
    digest = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    cell = dict(row_key='1', col=2, expected=str((1+1)**2), mode='exact_int')
    table = dict(label='tab:square', header_checks=[], skip_row_keys=[], cells=[cell])
    metrics = dict(schema_version='ar.metrics.v1', producer='square', producer_sha256=digest, tables=[table], scalars=[])
    Path(sys.argv[2]).write_text(json.dumps(metrics, sort_keys=True, separators=(',', ':')))
    print('F8-live', sys.flags.optimize)
    raise SystemExit(0)
`

func (h liveHost) signedOracle(t *testing.T) *runfixture.Run {
	t.Helper()
	run := runfixture.New(t)
	// Replace only the ephemeral fixture receipt. Have the real Stage 3
	// signer execute the square controls and authenticate this exact script.
	if err := os.Remove(run.Path(admission.ReceiptPath)); err != nil {
		t.Fatal(err)
	}
	private := []string{run.SweepKey, run.Path(challengeFile), run.Path(admission.ClearancePath), run.Path(admission.ScriptPath), run.Path(admission.ReceiptPath)}
	probe := h.probe + fmt.Sprintf("\nhidden.extend(%s)\n", testWire(t, private))
	script := append([]byte(probe+emitMetrics), runfixture.Script...)
	run.Put(t, admission.ScriptPath, script)
	opts := admission.FalsifyOptions{RunDir: run.Dir, PolicyPath: run.K.Config.PolicyPath, SweepKey: run.SweepKey, Timeout: 3 * time.Minute}
	var err error
	run.R, err = admission.FalsifyRun(t.Context(), opts)
	if err != nil || run.R.ScriptSHA256 != sumBytes(script) {
		t.Fatal("sign synthetic Stage 3 oracle", err)
	}
	return run
}

func TestF8LiveStage3Oracle(t *testing.T) {
	h := newLiveHost(t)
	run := h.signedOracle(t)
	root, err := os.OpenRoot(run.Dir)
	if err != nil {
		t.Fatal(err)
	}
	defer root.Close()
	tex := []byte(`% ar-stage3-producer: square
\begin{table}\label{tab:square}
\begin{tabular}{rr}
Input & Square \\
\midrule
1 & 4 \\
\end{tabular}\end{table}`)
	putTest(t, root, texFile, tex)
	var modes []string
	h.tools.Run = func(ctx context.Context, dir string, argv []string) (ToolOutput, error) {
		out, err := runTool(ctx, dir, argv)
		if err != nil || out.ExitCode != 0 {
			t.Fatalf("real oracle replay: %v, exit %d: %s", err, out.ExitCode, out.Stderr)
		}
		modes = append(modes, string(out.Stdout))
		return out, nil
	}
	m := MechanicalResult{Attempt: Contour0AttemptReceipt{RunID: run.P.RunID, InputSHA256: map[string]string{}}}
	m.build.PaperTeXSHA256 = sumBytes(tex)
	m.build.TableChecks = []TableCheckV2{{Authority: Stage3FalsifyOracle, Producer: "square", ProducerScript: admission.ScriptPath, Label: "tab:square"}}
	opts := MechanicalOptions{Tools: h.tools, SweepPub: run.K.P.SweepPub}
	if err := m.tables(t.Context(), root, opts); err != nil {
		t.Fatal(err)
	}
	sha := sumBytes(readTest(t, root, metricsFile))
	if !slices.Equal(modes, []string{"F8-live 0\n", "F8-live 1\n"}) || len(m.replays) != 1 {
		t.Fatalf("expected -B and -B -O replays: %q, %+v", modes, m.replays)
	}
	replay := m.replays[0]
	if replay.ScriptSHA256 != run.R.ScriptSHA256 || replay.MetricsSHA256 != sha || replay.OptimizedMetricsSHA256 != sha {
		t.Fatalf("expected byte-identical authorized metrics: %+v", replay)
	}
}
