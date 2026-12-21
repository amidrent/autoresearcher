package paper

import (
	"bytes"
	"context"
	"encoding/xml"
	"errors"
	"fmt"
	"image/png"
	"io"
	"io/fs"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"syscall"
	"time"
	"unicode/utf8"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/tablecheck"
)

var ErrMissingTool = errors.New("missing Contour 0 tool")

var pdfTools = []string{"bwrap", "pdflatex", "bibtex", "chktex", "pdfimages", "pdfinfo", "pdftotext", "pdftoppm"}

// ToolOptions is supplied by the trusted caller, never from a manuscript.
// A test runner receives the complete bwrap argv and its private scratch dir.
type ToolOptions struct {
	TrustDir         string
	ObserverToken    string
	RepoRoot         string
	VenvSitePackages string
	LookPath         func(string) (string, error)
	Run              func(context.Context, string, []string) (ToolOutput, error)

	// Set only on RunAroBench's local copy, held across both Python runs.
	aroSite *os.File
}

// Pin every component. A single O_NOFOLLOW on the leaf would still let an
// ancestor symlink redirect the mount to a different Python environment.
func pinToolDir(name string) (*os.File, error) {
	abs, err := filepath.Abs(name)
	if err != nil || filepath.Clean(name) != name || abs == "/" {
		return nil, errors.New("invalid Contour 0 directory")
	}
	dir, err := os.Open("/")
	if err != nil {
		return nil, err
	}
	for part := range strings.SplitSeq(abs[1:], "/") {
		fd, err := syscall.Openat(int(dir.Fd()), part, syscall.O_DIRECTORY|syscall.O_NOFOLLOW|syscall.O_CLOEXEC, 0)
		dir.Close()
		if err != nil {
			return nil, err
		}
		dir = os.NewFile(uintptr(fd), part)
	}
	return dir, nil
}

func (o ToolOptions) pinSitePackages(repo string) (*os.File, error) {
	name := o.VenvSitePackages
	if name == "" {
		// Keep discovery inside the checkout; its own pathname is not a glob.
		root, err := os.OpenRoot(repo)
		if err != nil {
			return nil, err
		}
		defer root.Close()
		matches, err := fs.Glob(root.FS(), ".venv/lib/python*/site-packages")
		if err != nil || len(matches) != 1 {
			return nil, fmt.Errorf("%w: expected one .venv site-packages", ErrMissingTool)
		}
		name = filepath.Join(repo, matches[0])
	}
	return pinToolDir(name)
}

type ToolOutput struct {
	Stdout, Stderr []byte
	ExitCode       int
}

func (o ToolOptions) preflight(names ...string) error {
	lookup := o.LookPath
	if lookup == nil {
		lookup = exec.LookPath
	}
	for _, name := range names {
		if path, err := lookup(name); err != nil || path == "" {
			return fmt.Errorf("%w: %s", ErrMissingTool, name)
		}
	}
	return nil
}

// Do not embed bytes.Buffer: its promoted ReadFrom would bypass Write's cap.
type toolBuffer struct{ data bytes.Buffer }

func (b *toolBuffer) Write(p []byte) (int, error) {
	if b.data.Len()+len(p) > 32<<20 {
		return 0, errors.New("Contour 0 tool output exceeded limit")
	}
	return b.data.Write(p)
}

func runTool(ctx context.Context, dir string, argv []string, files ...*os.File) (ToolOutput, error) {
	ctx, cancel := context.WithTimeout(ctx, 2*time.Minute)
	defer cancel()
	cmd := exec.CommandContext(ctx, argv[0], argv[1:]...)
	cmd.Dir = dir
	cmd.ExtraFiles = files
	cmd.Env = []string{"PATH=/usr/bin:/bin", "LC_ALL=C.UTF-8"}
	var stdout, stderr toolBuffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	err := cmd.Run()
	if ctx.Err() != nil {
		return ToolOutput{}, ctx.Err()
	}
	var exit *exec.ExitError
	if err != nil && !errors.As(err, &exit) {
		return ToolOutput{}, err
	}
	out := ToolOutput{stdout.data.Bytes(), stderr.data.Bytes(), cmd.ProcessState.ExitCode()}
	if out.ExitCode < 0 || bytes.HasPrefix(out.Stderr, []byte("bwrap:")) {
		return ToolOutput{}, errors.New("Contour 0 sandbox failed")
	}
	return out, nil
}

// A fresh mount namespace with an empty root, not a read-only bind of the
// host. The only writable host mount is a new disposable workspace. Even the
// files copied there as inputs are rebound read-only. No ambient env or shell.
func (o ToolOptions) isolated(ctx context.Context, dir string, inputs []string, command ...string) (ToolOutput, error) {
	home, err := os.UserHomeDir()
	if err != nil {
		return ToolOutput{}, err
	}
	trust, observer := o.TrustDir, o.ObserverToken
	if trust == "" {
		trust = filepath.Join(home, ".local/state/autoresearcher/trust")
	}
	if observer == "" {
		observer = filepath.Join(home, ".local/state/ar-observer/observer.token")
	}
	for _, name := range []string{home, trust, observer} {
		if !filepath.IsAbs(name) || name == "/" || filepath.Clean(name) != name {
			return ToolOutput{}, errors.New("invalid sandbox mask path")
		}
	}
	argv := []string{"bwrap", "--unshare-net", "--unshare-pid", "--unshare-ipc", "--unshare-uts", "--new-session", "--die-with-parent", "--tmpfs", "/", "--ro-bind", "/usr", "/usr"}
	for _, name := range []string{"/bin", "/lib", "/lib64", "/etc/ld.so.cache", "/etc/alternatives/bibtex", "/etc/texmf", "/etc/fonts", "/etc/chktexrc", "/var/lib/texmf", "/var/cache/fontconfig"} {
		argv = append(argv, "--ro-bind-try", name, name)
	}
	workspace := "--ro-bind"
	switch command[0] {
	case "python3", "pdflatex", "bibtex", "pdftoppm":
		workspace = "--bind"
	}
	argv = append(argv, "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--tmpfs", home,
		"--tmpfs", filepath.Join(trust, "keys"), "--ro-bind", "/dev/null", filepath.Join(trust, "credentials.env"),
		"--ro-bind", "/dev/null", observer, workspace, dir, "/work")
	for _, name := range inputs {
		if !fs.ValidPath(name) {
			return ToolOutput{}, errors.New("invalid sandbox input path")
		}
		argv = append(argv, "--ro-bind", filepath.Join(dir, name), "/work/"+name)
	}
	var files []*os.File
	argv = append(argv, "--clearenv", "--setenv", "LC_ALL", "C.UTF-8")
	if o.aroSite != nil {
		// os/exec maps ExtraFiles[0] to child fd 3. Never re-resolve the path.
		files = append(files, o.aroSite)
		argv = append(argv, "--ro-bind-fd", "3", "/opt/site-packages",
			"--setenv", "HOME", "/tmp", "--setenv", "PATH", "/usr/bin:/bin",
			"--setenv", "PYTHONPATH", "/opt/site-packages", "--setenv", "PYTHONHASHSEED", "0")
		for _, key := range []string{"OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "HIGHS_THREADS"} {
			argv = append(argv, "--setenv", key, "1")
		}
	} else {
		argv = append(argv, "--setenv", "HOME", home, "--setenv", "PATH", "/usr/local/bin:/usr/bin:/bin",
			"--setenv", "SOURCE_DATE_EPOCH", "1797465600", "--setenv", "FORCE_SOURCE_DATE", "1", "--setenv", "TZ", "UTC",
			"--setenv", "openout_any", "p", "--setenv", "openin_any", "p")
	}
	argv = append(argv, "--chdir", "/work", "--")
	argv = append(argv, command...)
	if o.Run != nil {
		return o.Run(ctx, dir, argv)
	}
	return runTool(ctx, dir, argv, files...)
}

var (
	figurePath   = regexp.MustCompile(`^06_paper/figure_inputs/(?:[A-Za-z0-9_-]+/)*[A-Za-z0-9_-][A-Za-z0-9_.-]*\.(?:pdf|eps|svg)$`)
	rasterSuffix = regexp.MustCompile(`(?i)\.(?:png|jpe?g|gif|bmp|tiff?|jp2|webp|p[bgp]m|pnm)\s*$`)
)

// UnsupportedEnvironment shares the inventory's bounded TeX grammar so that
// the compiler cannot see hidden environments or additional source files.
func UnsupportedEnvironment(tex string) bool {
	return tablecheck.UnsupportedEnvironment(tex)
}

func rasterReference(tex string) bool {
	clean := tablecheck.UncommentTeX(tex)
	for _, idx := range texControl.FindAllStringIndex(clean, -1) {
		if clean[idx[0]:idx[1]] != `\includegraphics` {
			continue
		}
		i := spaceEnd(clean, idx[1])
		if i < len(clean) && clean[i] == '*' {
			i = spaceEnd(clean, i+1)
		}
		for i < len(clean) && clean[i] == '[' {
			_, next, ok := balanced(clean, i)
			if !ok {
				return true
			}
			i = spaceEnd(clean, next)
		}
		if i >= len(clean) || clean[i] != '{' {
			return true
		}
		name, _, ok := balanced(clean, i)
		if !ok || rasterSuffix.MatchString(strings.Trim(name, " \"{}")) {
			return true
		}
	}
	return false
}

var (
	overflow    = regexp.MustCompile(`Overfull \\([hv])box\s*\(([0-9]+(?:\.[0-9]+)?)pt too (wide|high)\)`)
	badVertical = regexp.MustCompile(`Underfull \\vbox\s*\(badness\s+10000\)`)
)

// ParseLaTeXLog inspects only the final pass. Margin violations disqualify
// even a small horizontal excess from the style-only waiver class.
func ParseLaTeXLog(log string, marginViolations int) []Contour0Finding {
	out := []Contour0Finding{}
	for i, line := range strings.Split(log, "\n") {
		line = strings.TrimSpace(line)
		lower := strings.ToLower(line)
		var code Contour0Code
		var pt float64
		switch {
		case strings.HasPrefix(line, "!"), strings.Contains(lower, "latex error:"), strings.Contains(lower, "fatal error occurred"):
			code = C0LaTeXCompileError
		case strings.Contains(lower, "undefined") && strings.Contains(lower, "citation"):
			code = C0LaTeXUndefCite
		case strings.Contains(lower, "undefined") && strings.Contains(lower, "reference"):
			code = C0LaTeXUndefRef
		case strings.Contains(lower, "multiply defined"), strings.Contains(lower, "multiply-defined"):
			code = C0LaTeXMultiplyDef
		case strings.Contains(lower, "missing character:"):
			code = C0LaTeXMissingChar
		case strings.Contains(line, `Overfull \hbox`), strings.Contains(line, `Overfull \vbox`), badVertical.MatchString(line):
			code = C0LaTeXOverfullMajor
			if m := overflow.FindStringSubmatch(line); m != nil {
				v, err := strconv.ParseFloat(m[2], 64)
				if err == nil {
					pt = v
				}
				if m[1] == "h" && m[3] == "wide" && pt > 0 && pt <= 3 && marginViolations == 0 {
					code = C0LaTeXOverfullMicro
				}
			}
		}
		if code != "" {
			addFinding(&out, code, fmt.Sprintf("paper.log:%d", i+1), line, pt)
		}
	}
	return out
}

func checkSource(l *PDFVisualLint, name string, tex []byte) {
	if UnsupportedEnvironment(string(tex)) {
		addFinding(&l.Findings, C0LaTeXUnsupportedEnv, name, "unsupported environment or theorem wrapper", 0)
	}
	if rasterReference(string(tex)) {
		addFinding(&l.Findings, C0RasterTeX, name, "raster or unsupported graphics reference", 0)
	}
}

func scratchRead(dir, name string, limit int64) ([]byte, error) {
	root, err := os.OpenRoot(dir)
	if err != nil {
		return nil, err
	}
	defer root.Close()
	return readProofFile(root, name, limit)
}

func compilePDF(ctx context.Context, o ToolOptions, dir string, inputs []string, l *PDFVisualLint) ([]byte, []byte, error) {
	latex := []string{"pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "paper.tex"}
	for i, cmd := range [][]string{latex, {"bibtex", "paper"}, latex, latex} {
		// Never accept the log or PDF from an earlier pass.
		if i == 3 {
			for _, f := range []string{"paper.log", "paper.pdf"} {
				if err := os.Remove(filepath.Join(dir, f)); err != nil && !errors.Is(err, fs.ErrNotExist) {
					return nil, nil, err
				}
			}
		}
		result, err := o.isolated(ctx, dir, inputs, cmd...)
		if err != nil {
			return nil, nil, err
		}
		if result.ExitCode != 0 {
			addFinding(&l.Findings, C0LaTeXCompileError, texFile, fmt.Sprintf("%s pass %d failed (exit %d)", cmd[0], i+1, result.ExitCode), 0)
			return nil, nil, nil
		}
	}
	pdf, err := scratchRead(dir, "paper.pdf", maxPDFSize)
	log, logErr := scratchRead(dir, "paper.log", maxPaperSource)
	if err != nil || logErr != nil || !bytes.HasPrefix(pdf, []byte("%PDF-")) || !bytes.HasSuffix(bytes.TrimSpace(pdf), []byte("%%EOF")) {
		addFinding(&l.Findings, C0LaTeXCompileError, texFile, "missing or malformed final PDF or log", 0)
		return nil, nil, nil
	}
	return pdf, log, nil
}

func checkTeX(ctx context.Context, o ToolOptions, dir string, l *PDFVisualLint) error {
	out, err := o.isolated(ctx, dir, []string{"paper.tex"}, "chktex", "-q", "-f", "%k:%f:%l:%c:%n:%m\n", "-n1", "-n3", "-n8", "-n12", "-n13", "-n18", "-n24", "-n26", "-n36", "-n44", "paper.tex")
	if err != nil {
		return err
	}
	for line := range strings.SplitSeq(string(out.Stdout)+"\n"+string(out.Stderr), "\n") {
		line = strings.TrimSuffix(line, "\r")
		if strings.TrimSpace(line) == "" {
			continue
		}
		code := C0ChkTeXError // Error: and every unrecognized diagnostic fail closed.
		if strings.HasPrefix(line, "Warning:") {
			code = C0ChkTeXWarn
			l.ChkTeXWarningCount++
		} else {
			l.ChkTeXErrorCount++
		}
		addFinding(&l.Findings, code, texFile, line, 0)
	}
	// Exit 1 signals an error even when only warning lines were captured.
	warningsOnly := out.ExitCode == 2 && l.ChkTeXWarningCount > 0
	if out.ExitCode != 0 && !warningsOnly && l.ChkTeXErrorCount == 0 {
		l.ChkTeXErrorCount++
		addFinding(&l.Findings, C0ChkTeXError, texFile, "chktex failed without a usable diagnostic", 0)
	}
	return nil
}

var errPDFTool = errors.New("invalid PDF tool output")

func imageCount(raw []byte) (int, error) {
	lines := strings.Split(strings.TrimSpace(string(raw)), "\n")
	if len(lines) < 2 || !strings.HasPrefix(lines[0], "page") || !strings.Contains(lines[0], "type") || !strings.HasPrefix(lines[1], "---") {
		return 0, errPDFTool
	}
	return len(lines) - 2, nil
}

var (
	infoPages  = regexp.MustCompile(`(?m)^Pages:\s*([0-9]+)\s*$`)
	mediaBox   = regexp.MustCompile(`(?m)^(?:Page\s+([0-9]+)\s+)?MediaBox:[ \t]*([^\r\n]+)$`)
	renderName = regexp.MustCompile(`^page-([0-9]+)\.png$`)
)

type box struct{ x0, y0, x1, y1 float64 }

func parseBox(fields []string) (box, error) {
	var coords [4]float64
	if len(fields) != 4 {
		return box{}, errPDFTool
	}
	for i, s := range fields {
		v, err := strconv.ParseFloat(s, 64)
		if err != nil || math.IsNaN(v) || math.IsInf(v, 0) {
			return box{}, errPDFTool
		}
		coords[i] = v
	}
	if coords[0] > coords[2] || coords[1] > coords[3] {
		return box{}, errPDFTool
	}
	return box{coords[0], coords[1], coords[2], coords[3]}, nil
}

func pageBounds(info []byte) ([]box, error) {
	m := infoPages.FindSubmatch(info)
	if m == nil {
		return nil, errPDFTool
	}
	n, err := strconv.Atoi(string(m[1]))
	if err != nil || n < 1 || n > 10000 {
		return nil, errPDFTool
	}
	boxes := mediaBox.FindAllStringSubmatch(string(info), -1)
	if len(boxes) != n {
		return nil, errPDFTool
	}
	out := make([]box, n)
	for i, match := range boxes {
		if !(n == 1 && match[1] == "") && match[1] != strconv.Itoa(i+1) {
			return nil, errPDFTool
		}
		b, err := parseBox(strings.Fields(match[2]))
		if err != nil || b.x0 >= b.x1 || b.y0 >= b.y1 {
			return nil, errPDFTool
		}
		// Poppler reports word coordinates relative to the page origin.
		out[i] = box{0, 0, b.x1 - b.x0, b.y1 - b.y0}
	}
	return out, nil
}

type wordBox struct {
	box
	text string
}

// TeX can draw a negated relation as two overstruck glyphs.
func texNegation(a, b wordBox) bool {
	if a.x1-a.x0 > 16 || a.y1-a.y0 > 16 || b.x1-b.x0 > 16 || b.y1-b.y0 > 16 {
		return false
	}
	if b.text == "/" {
		a, b = b, a
	}
	const relations = "∈=<>≤≥⊂⊆⊃⊇≡∼≈≅⊨∥⊥≺≻⪯⪰⊏⊑⊐⊒→↔⇒⇔∣"
	r, size := utf8.DecodeRuneInString(b.text)
	return a.text == "/" && size == len(b.text) && strings.ContainsRune(relations, r)
}

func assessPage(l *PDFVisualLint, page int, bounds box, words []wordBox) {
	// Only active vertical intervals can intersect. Identical coordinates
	// still count if two distinct word elements occupy that rectangle.
	slices.SortFunc(words, func(a, b wordBox) int {
		if a.y0 < b.y0 {
			return -1
		}
		if a.y0 > b.y0 {
			return 1
		}
		return 0
	})
	margin, overlap := 0, 0
	for i, a := range words {
		if a.x0 < bounds.x0-0.5 || a.y0 < bounds.y0-0.5 || a.x1 > bounds.x1+0.5 || a.y1 > bounds.y1+0.5 {
			margin++
		}
		for _, b := range words[i+1:] {
			if b.y0+0.5 >= a.y1 {
				break
			}
			if min(a.x1, b.x1) > max(a.x0, b.x0)+0.5 && min(a.y1, b.y1) > b.y0+0.5 && !texNegation(a, b) {
				overlap++
			}
		}
	}
	loc := fmt.Sprintf("paper.pdf:p%d", page)
	if margin > 0 {
		l.MarginViolations += margin
		addFinding(&l.Findings, C0MarginOutOfBounds, loc, fmt.Sprintf("%d words outside MediaBox", margin), 0)
	}
	if overlap > 0 {
		l.TextOverlapCount += overlap
		addFinding(&l.Findings, C0TextOverlap, loc, fmt.Sprintf("%d intersecting word pairs", overlap), 0)
	}
}

func readWordText(d *xml.Decoder) (string, error) {
	var text strings.Builder
	for {
		tok, err := d.Token()
		if err != nil {
			return "", errPDFTool
		}
		switch t := tok.(type) {
		case xml.CharData:
			text.Write(t)
		case xml.EndElement:
			return strings.TrimSpace(text.String()), nil
		case xml.StartElement:
			return "", errPDFTool // Never swallow nested words or pages.
		}
	}
}

func checkLayout(l *PDFVisualLint, bounds []box, raw []byte) error {
	// Poppler can emit raw Computer Modern font slots in word text.
	// '@' survives TrimSpace but cannot act as XML whitespace or a name character.
	raw = bytes.Clone(raw)
	for i, b := range raw {
		if (b < 0x20 && b != '\t' && b != '\n' && b != '\r') || b == 0x7f {
			raw[i] = '@'
		}
	}
	d := xml.NewDecoder(bytes.NewReader(raw))
	page := 0
	inside := false
	var words []wordBox
	for {
		tok, err := d.Token()
		if err == io.EOF {
			break
		}
		if err != nil {
			return errPDFTool
		}
		switch t := tok.(type) {
		case xml.StartElement:
			switch t.Name.Local {
			case "page":
				if inside || page >= len(bounds) {
					return errPDFTool
				}
				inside = true
				words = words[:0]
			case "word":
				if !inside {
					return errPDFTool
				}
				attrs := map[string]string{}
				for _, a := range t.Attr {
					attrs[a.Name.Local] = a.Value
				}
				b, err := parseBox([]string{attrs["xMin"], attrs["yMin"], attrs["xMax"], attrs["yMax"]})
				if err != nil {
					return err
				}
				text, err := readWordText(d)
				if err != nil {
					return err
				}
				words = append(words, wordBox{b, text})
			}
		case xml.EndElement:
			if t.Name.Local == "page" {
				if !inside {
					return errPDFTool
				}
				assessPage(l, page+1, bounds[page], words)
				page++
				inside = false
			}
		}
	}
	if inside || page != len(bounds) {
		return errPDFTool
	}
	l.PageCount = page
	return nil
}

func publishPages(root *os.Root, dir string, l *PDFVisualLint) error {
	files, err := os.ReadDir(dir)
	if err != nil {
		return err
	}
	byNumber := make(map[int]string)
	for _, f := range files {
		m := renderName.FindStringSubmatch(f.Name())
		if m == nil {
			continue
		}
		n, err := strconv.Atoi(m[1])
		if err != nil || n < 1 || n > l.PageCount || byNumber[n] != "" {
			return errPDFTool
		}
		byNumber[n] = f.Name()
	}
	if len(byNumber) != l.PageCount {
		return errPDFTool
	}
	if err := root.Mkdir("06_paper/pages", 0700); err != nil && !errors.Is(err, fs.ErrExist) {
		return err
	}
	for i := 1; i <= l.PageCount; i++ {
		b, err := scratchRead(dir, byNumber[i], maxPDFSize)
		if err != nil {
			return err
		}
		if _, err := png.DecodeConfig(bytes.NewReader(b)); err != nil || !bytes.HasSuffix(b, []byte("\x00\x00\x00\x00IEND\xaeB`\x82")) {
			return errPDFTool
		}
		name := fmt.Sprintf("06_paper/pages/page-%02d.png", i)
		if err := publishPaper(root, name, b); err != nil {
			return err
		}
		l.Pages = append(l.Pages, PageRender{i, name, sumBytes(b)})
	}
	return nil
}

var errPageInventory = errors.New("stale or incomplete page inventory")

// Verify the current renders and account for every other directory entry,
// not just the paths that happen to appear in an earlier lint report.
func excessPages(root *os.Root, pages []PageRender) (map[string]bool, error) {
	dir, err := root.OpenFile("06_paper/pages", os.O_RDONLY|syscall.O_DIRECTORY|syscall.O_NOFOLLOW, 0)
	if len(pages) == 0 && errors.Is(err, fs.ErrNotExist) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	defer dir.Close()
	names, err := dir.Readdirnames(-1)
	if err != nil {
		return nil, err
	}
	extra := make(map[string]bool, len(names))
	for _, name := range names {
		extra["06_paper/pages/"+name] = true
	}
	for _, page := range pages {
		if !extra[page.Path] {
			return nil, errPageInventory
		}
		if err := verifyArtifact(root, page.Path, page.SHA256); err != nil {
			return nil, err
		}
		delete(extra, page.Path)
	}
	return extra, nil
}

func verifyPages(root *os.Root, pages []PageRender) error {
	extra, err := excessPages(root, pages)
	if len(extra) != 0 {
		return errPageInventory
	}
	return err
}

// A repair can shorten the manuscript, including down to zero renders on a
// compile failure. Authenticate the entire retirement set before any unlink.
func reconcilePages(root *os.Root, pages []PageRender) error {
	extra, err := excessPages(root, pages)
	if err != nil || len(extra) == 0 {
		return err
	}
	old, err := readProofFile(root, lintFile, maxPaperSource)
	var previous PDFVisualLint
	if err != nil || novelty.Decode(old, &previous) != nil || previous.SchemaVersion != PDFVisualLintSchema {
		return errPageInventory
	}
	var retire []string
	for i, p := range previous.Pages {
		if i < len(pages) || !extra[p.Path] {
			continue
		}
		if p.Page != i+1 || p.Path != fmt.Sprintf("06_paper/pages/page-%02d.png", p.Page) {
			return errPageInventory
		}
		if err := verifyArtifact(root, p.Path, p.SHA256); err != nil {
			return err
		}
		delete(extra, p.Path)
		retire = append(retire, p.Path)
	}
	if len(extra) != 0 {
		return errPageInventory
	}
	for _, name := range retire {
		if err := root.Remove(name); err != nil {
			return err
		}
	}
	return verifyPages(root, pages)
}

func visualTools(ctx context.Context, root *os.Root, o ToolOptions, dir string, l *PDFVisualLint) error {
	run := func(args ...string) ([]byte, error) {
		out, err := o.isolated(ctx, dir, []string{"paper.pdf"}, args...)
		if err != nil {
			return nil, err
		}
		if out.ExitCode != 0 {
			return nil, fmt.Errorf("%s: %w", args[0], errPDFTool)
		}
		return out.Stdout, nil
	}
	images, err := run("pdfimages", "-list", "paper.pdf")
	if err != nil {
		return err
	}
	l.RasterImageCount, err = imageCount(images)
	if err != nil {
		return err
	}
	if l.RasterImageCount > 0 {
		addFinding(&l.Findings, C0RasterPDF, pdfFile, "embedded raster images", 0)
	}
	info, err := run("pdfinfo", "-box", "-f", "1", "-l", "10000", "paper.pdf")
	if err != nil {
		return err
	}
	bounds, err := pageBounds(info)
	if err != nil {
		return err
	}
	bbox, err := run("pdftotext", "-bbox-layout", "paper.pdf", "-")
	if err != nil {
		return err
	}
	if err := checkLayout(l, bounds, bbox); err != nil {
		return err
	}
	if _, err := run("pdftoppm", "-png", "-r", "150", "paper.pdf", "page"); err != nil {
		return err
	}
	return publishPages(root, dir, l)
}

func copyFigures(root *os.Root, dir string, figures []FigureInput) ([]string, error) {
	inputs := []string{"paper.tex", "references.bib"}
	seen := map[string]bool{}
	for _, fig := range figures {
		if !figurePath.MatchString(fig.Path) || seen[fig.Path] || !fs.ValidPath(fig.Path) {
			return nil, errors.New("unsafe or duplicate vector input")
		}
		seen[fig.Path] = true
		raw, err := readProofFile(root, fig.Path, maxPDFSize)
		if err != nil || sumBytes(raw) != fig.SHA256 {
			return nil, errors.New("changed vector input")
		}
		name := strings.TrimPrefix(fig.Path, "06_paper/")
		to := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(to), 0700); err != nil {
			return nil, err
		}
		if err := os.WriteFile(to, raw, 0600); err != nil {
			return nil, err
		}
		inputs = append(inputs, name)
	}
	return inputs, nil
}

func buildAndLint(ctx context.Context, root *os.Root, figures []FigureInput, o ToolOptions, l *PDFVisualLint) error {
	tex, err := readProofFile(root, texFile, maxPaperSource)
	if err != nil {
		return err
	}
	l.PaperTeXSHA256 = sumBytes(tex)
	checkSource(l, texFile, tex)
	if len(l.Findings) > 0 {
		return nil
	}
	bib, err := readProofFile(root, bibFile, maxPaperSource)
	if err != nil {
		addFinding(&l.Findings, C0BibInvalid, bibFile, "mandatory external bibliography unavailable", 0)
		return nil
	}
	build, err := os.MkdirTemp("", "ar-c0-build-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(build)
	if err := os.WriteFile(filepath.Join(build, "paper.tex"), tex, 0600); err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(build, "references.bib"), bib, 0600); err != nil {
		return err
	}
	inputs, err := copyFigures(root, build, figures)
	if err != nil {
		return err
	}
	pdf, log, err := compilePDF(ctx, o, build, inputs, l)
	if err != nil || pdf == nil {
		return err
	}
	if err := publishPaper(root, pdfFile, pdf); err != nil {
		return err
	}
	l.PaperPDFSHA256 = sumBytes(pdf)
	// Discard all TeX-generated files (especially local tool configuration).
	// Lint and render only a read-only copy of the verified published bytes.
	lint, err := os.MkdirTemp("", "ar-c0-lint-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(lint)
	if err := os.WriteFile(filepath.Join(lint, "paper.tex"), tex, 0600); err != nil {
		return err
	}
	if err := checkTeX(ctx, o, lint, l); err != nil {
		return err
	}
	onDisk, err := readProofFile(root, pdfFile, maxPDFSize)
	if err != nil || !bytes.Equal(onDisk, pdf) {
		return errors.New("published PDF changed before lint")
	}
	if err := os.WriteFile(filepath.Join(lint, "paper.pdf"), onDisk, 0600); err != nil {
		return err
	}
	if err := visualTools(ctx, root, o, lint, l); err != nil {
		return err
	}
	l.Findings = append(ParseLaTeXLog(string(log), l.MarginViolations), l.Findings...)
	for _, f := range append(slices.Clone(figures), FigureInput{texFile, l.PaperTeXSHA256}, FigureInput{bibFile, sumBytes(bib)}, FigureInput{pdfFile, l.PaperPDFSHA256}) {
		if b, err := readProofFile(root, f.Path, maxPDFSize); err != nil || sumBytes(b) != f.SHA256 {
			return errors.New("input or published PDF changed during lint")
		}
	}
	return nil
}

// LintPDF compiles from the inventory, never from an existing paper.pdf.
// A non-nil error is an infrastructure/integrity failure, not a style finding.
func LintPDF(ctx context.Context, root *os.Root, figures []FigureInput, o ToolOptions) (PDFVisualLint, error) {
	l := PDFVisualLint{SchemaVersion: PDFVisualLintSchema, Pages: []PageRender{}, Findings: []Contour0Finding{}}
	if root == nil {
		return l, errors.New("missing run root")
	}
	if err := o.preflight(pdfTools...); err != nil {
		return l, err
	}
	if err := buildAndLint(ctx, root, figures, o, &l); err != nil {
		return l, err
	}
	b, err := novelty.Canonical(l)
	if err != nil {
		return l, err
	}
	if err := reconcilePages(root, l.Pages); err != nil {
		return l, err
	}
	return l, publishPaper(root, lintFile, b)
}
