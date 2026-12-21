package proof

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"maps"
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
	"autoresearcher/internal/v6/verifier"
)

// The controller supplies frozen .oleans. Empty build globs prevent Lake's
// setup-file from requesting a rebuild (and a second worker) for these roots.
const lakeProject = `name = "proofBranch"
moreServerArgs = ["-M", "4096", "-j", "2"]

[[lean_lib]]
name = "Challenge"
roots = ["Challenge"]
globs = []

[[lean_lib]]
name = "Solution"
roots = ["Solution"]
globs = []
`

const (
	launcherName = "ar-lean-lsp-bwrap.py"
	launcherPath = "/opt/engine/v6/" + launcherName
	buildPath    = ".lake/build/lib/lean"
	// Baseline list before importing the installed registry. The in-namespace
	// launcher then disables its complete complement, including unknown tools.
	disabledTools = "lean_multi_attempt,lean_declaration_file,lean_run_code,lean_build,lean_profile_proof,lean_redundant_hypotheses,lean_minimal_hypotheses,lean_verify,lean_code_actions,lean_references,lean_leansearch,lean_loogle,lean_leanfinder,lean_hammer_premise,lean_local_search,lean_get_widgets,lean_get_widget_source"
)

func (r ToolRuntime) scripts(b *domainBinds) ([]string, error) {
	repo, _, err := r.roots()
	if err != nil {
		return nil, err
	}
	dir := r.RunnerDir
	if dir == "" {
		dir = filepath.Join(repo, "scripts")
	}
	var args []string
	for _, item := range []struct{ dir, name string }{{dir, launcherName}, {filepath.Join(repo, "engine/v6"), "sandbox.py"}} {
		d, err := pinDir(item.dir, false, true)
		if err != nil {
			return nil, err
		}
		b.owned = append(b.owned, d)
		fd, err := b.file(d, item.name)
		if err != nil {
			return nil, err
		}
		args = append(args, "--ro-bind-fd", fd, "/opt/engine/v6/"+item.name)
	}
	return args, nil
}

// The static screen has no toolchain, site-packages, live branch or other
// run mount. The only candidate data it sees is a bounded stdin snapshot.
func (r ToolRuntime) screen(ctx context.Context, files map[string]string) ([]helperHeader, error) {
	var binds domainBinds
	defer binds.close()
	scripts, err := r.scripts(&binds)
	if err != nil {
		return nil, err
	}
	input, err := novelty.Canonical(files)
	if err != nil {
		return nil, err
	}
	args := append(domainArgs(), scripts...)
	args = append(args, "--chdir", "/opt", "--", "/usr/bin/python3", "-B", "-s", "-S", launcherPath, "--screen")
	ctx, cancel := context.WithTimeout(ctx, 15*time.Second)
	defer cancel()
	raw, err := runDomain(ctx, &binds, args, input)
	if err != nil {
		return nil, err
	}
	var headers []helperHeader
	if err = novelty.Decode(raw, &headers); err != nil {
		return nil, err
	}
	return headers, nil
}

// Runtime pinning deliberately does not take an arbitrary toolchain, package
// path or environment from the worker. A separate cache checkout must match
// both the exact repository toolchain and the Mathlib manifest/revision.
type leanRuntime struct {
	toolchain, lake *PinnedDir
	pin             []byte
	libs            []string
}

func loadLeanRuntime(r ToolRuntime) (*leanRuntime, error) {
	repo, runtime, err := r.roots()
	if err != nil {
		return nil, err
	}
	source, err := pinDir(filepath.Join(repo, "verification/lean"), false, true)
	if err != nil {
		return nil, err
	}
	defer source.Close()
	trusted, err := pinDir(filepath.Join(runtime, "verification/lean"), false, true)
	if err != nil {
		return nil, err
	}
	defer trusted.Close()
	pin, err := source.ReadFile("lean-toolchain", 1024)
	if err != nil {
		return nil, err
	}
	cached, err := trusted.ReadFile("lean-toolchain", 1024)
	if err != nil || !bytes.Equal(pin, cached) {
		return nil, ErrUnsafePath
	}
	manifest, err := manifestPin(source)
	if err != nil {
		return nil, err
	}
	m, err := manifestPin(trusted)
	if err != nil || m != manifest {
		return nil, ErrUnsafePath
	}
	lakePath := filepath.Join(trusted.path, ".lake")
	lake, err := PinRuntimeRoot(lakePath, lakePath)
	if err != nil {
		return nil, err
	}
	lr := &leanRuntime{pin: pin, lake: lake}
	if err = lr.libraries(m.rev); err != nil {
		lake.Close()
		return nil, err
	}
	uid := strconv.Itoa(os.Geteuid())
	home, err := ownerHomeDir(uid)
	if err != nil {
		lake.Close()
		return nil, err
	}
	elan := os.Getenv("ELAN_HOME")
	if elan == "" {
		elan = filepath.Join(home, ".elan")
	}
	tc := strings.NewReplacer("/", "--", ":", "---").Replace(strings.TrimSpace(string(pin)))
	tcPath := filepath.Join(elan, "toolchains", tc)
	lr.toolchain, err = PinRuntimeRoot(tcPath, tcPath)
	if err != nil {
		lake.Close()
		return nil, err
	}
	return lr, nil
}
func (lr *leanRuntime) libraries(rev string) error {
	pkgs, err := lr.lake.subdir("packages", false)
	if err != nil {
		return err
	}
	defer pkgs.Close()
	entries, err := pkgs.dir.ReadDir(-1)
	if err != nil {
		return err
	}
	found := false
	for _, e := range entries {
		if e.Type()&os.ModeSymlink != 0 {
			return ErrUnsafePath
		}
		if !e.IsDir() {
			continue
		}
		name := e.Name()
		if !local(name) || strings.ContainsAny(name, ":\r\n") {
			return ErrUnsafePath
		}
		if name == "mathlib" {
			pkg, err := pkgs.subdir(name, false)
			if err != nil {
				return err
			}
			err = checkRevision(pkg, rev)
			pkg.Close()
			if err != nil {
				return err
			}
		}
		lib, err := pkgs.subdir(name+"/"+buildPath, false)
		if errors.Is(err, fs.ErrNotExist) && name != "mathlib" {
			continue
		}
		if err != nil {
			return err
		}
		lib.Close()
		if name == "mathlib" {
			found = true
		}
		lr.libs = append(lr.libs, "/opt/lake/packages/"+name+"/"+buildPath)
	}
	if !found {
		return ErrUnsafePath
	}
	slices.Sort(lr.libs)
	return nil
}
func (lr *leanRuntime) close() { lr.toolchain.Close(); lr.lake.Close() }

// The projection is built in a private, controller-only directory; bind the
// pinned projection RO, never a symlink or the branch's mutable Solution root.
type lakeStage struct {
	parent, project *PinnedDir
	branch          string
	lock            *os.File
	inventory       map[string]frozenArtifact
}
type frozenArtifact struct {
	info   os.FileInfo
	sha256 string
}

// Called only with the permanent branch lock held. Never remove a foreign
// directory, symlink or regular file in place of an abandoned projection.
func clearLakeResidue(parent *PinnedDir, branch string) error {
	for _, path := range []string{branch, branch + ".build"} {
		d, err := parent.subdir(path, false)
		if errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil {
			return err
		}
		if err = errors.Join(d.Verify(), d.Close()); err != nil {
			return err
		}
		if err = parent.root.RemoveAll(path); err != nil {
			return err
		}
	}
	return nil
}

func newLakeStage(root, branch string) (*lakeStage, error) {
	if !branchPattern.MatchString(branch) {
		return nil, ErrUnsafePath
	}
	stage, err := openStage(root, false)
	if err != nil {
		return nil, err
	}
	defer stage.Close()
	parent, err := stage.subdir(".lsp_proj", true)
	if err != nil {
		return nil, err
	}
	lock, err := lockFile(parent, branch+".lock", os.O_CREATE|os.O_RDWR, syscall.LOCK_EX|syscall.LOCK_NB)
	if err != nil {
		parent.Close()
		return nil, err
	}
	if err = clearLakeResidue(parent, branch); err == nil {
		err = parent.root.Mkdir(branch, 0700)
	}
	if err != nil {
		lock.Close()
		parent.Close()
		return nil, err
	}
	project, err := parent.subdir(branch, false)
	if err != nil {
		lock.Close()
		parent.Close()
		return nil, err
	}
	return &lakeStage{parent, project, branch, lock, map[string]frozenArtifact{}}, nil
}
func (s *lakeStage) close() error {
	err := errors.Join(s.project.Verify(), s.parent.checkFile(s.lock, s.branch+".lock"))
	if err == nil {
		err = s.parent.root.RemoveAll(s.branch)
	}
	return errors.Join(err, s.project.Close(), s.lock.Close(), s.parent.Close())
}
func (s *lakeStage) publish(path string, data []byte) error {
	if err := s.project.publish(path, data, 0444, true); err != nil {
		return err
	}
	st, err := s.project.root.Lstat(path)
	if err != nil || !regular(st) || st.Mode() != 0444 {
		return ErrUnsafePath
	}
	s.inventory[path] = frozenArtifact{st, digest(data)}
	return nil
}
func (s *lakeStage) verify() error {
	if err := s.parent.checkFile(s.lock, s.branch+".lock"); err != nil {
		return err
	}
	for path, expected := range s.inventory {
		st, err := s.project.root.Lstat(path)
		if err != nil || !os.SameFile(st, expected.info) || st.Mode() != 0444 {
			return ErrUnsafePath
		}
		raw, err := s.project.ReadFile(path, 128<<20)
		if err != nil || digest(raw) != expected.sha256 {
			return ErrUnsafePath
		}
	}
	return s.project.Verify()
}
func (s *lakeStage) args(lr *leanRuntime, b *domainBinds) ([]string, error) {
	args := domainArgs()
	for _, mount := range []struct {
		dir  *PinnedDir
		dest string
	}{{lr.toolchain, "/opt/lean"}, {lr.lake, "/opt/lake"}, {s.project, "/workspace"}} {
		fd, err := b.directory(mount.dir)
		if err != nil {
			return nil, err
		}
		args = append(args, "--ro-bind-fd", fd, mount.dest)
	}
	path := strings.Join(append([]string{"/workspace/" + buildPath}, lr.libs...), ":")
	args = append(args, "--symlink", "/usr/share/zoneinfo/UTC", "/etc/localtime", "--setenv", "TZ", "UTC", "--setenv", "PATH", "/opt/lean/bin:/usr/bin:/bin", "--setenv", "LEAN_PATH", path+":/opt/lean/lib/lean", "--setenv", "LEAN_SYSROOT", "/opt/lean", "--setenv", "LEAN_NUM_THREADS", "2", "--setenv", "LAKE_NO_CACHE", "true", "--chdir", "/workspace")
	return args, nil
}
func (s *lakeStage) compile(ctx context.Context, lr *leanRuntime, source string) error {
	return s.compileModule(ctx, lr, source, nil)
}

func (s *lakeStage) compileModule(ctx context.Context, lr *leanRuntime, source string, diagnostics *[]LeanDiagnostic) error {
	// Write into a fresh output directory, then freeze just the requested
	// .olean. Not even a later sibling compiler can modify Challenge.olean.
	if err := s.verify(); err != nil {
		return err
	}
	if err := s.parent.root.Mkdir(s.branch+".build", 0700); err != nil {
		return err
	}
	out, err := s.parent.subdir(s.branch+".build", false)
	if err != nil {
		return err
	}
	defer out.Close()
	defer func() {
		if out.Verify() == nil {
			_ = s.parent.root.RemoveAll(s.branch + ".build")
		}
	}()
	var b domainBinds
	defer b.close()
	args, err := s.args(lr, &b)
	if err != nil {
		return err
	}
	fd, err := b.directory(out)
	if err != nil {
		return err
	}
	args = append(args, "--bind-fd", fd, "/out", "--")
	if diagnostics == nil {
		args = append(args, "/opt/lean/bin/lean")
	} else {
		// Merge Lean's two streams *inside* the sandbox. No source bytes
		// or paths are interpolated into the constant shell program.
		args = append(args, "/bin/sh", "-c", `exec "$@" 2>&1`, "lean", "/opt/lean/bin/lake", "env", "lean", "--json")
	}
	args = append(args, "-M", "4096", "-j", "2", "--root=/workspace", "-o", "/out/result.olean", "/workspace/"+source)
	raw, err := runDomain(ctx, &b, args, nil)
	if out.Verify() != nil || s.verify() != nil {
		return ErrUnsafePath
	}
	if diagnostics != nil {
		parsed, parseErr := parseLeanDiagnostics(raw)
		*diagnostics = append(*diagnostics, parsed...)
		var exit *domainExit
		if parseErr != nil || err != nil && (!errors.As(err, &exit) || exit.code != 1) {
			return errors.Join(err, parseErr)
		}
		if slices.ContainsFunc(parsed, func(d LeanDiagnostic) bool { return d.Severity == "error" }) {
			return ErrLeafRejected
		}
	}
	if err != nil {
		return fmt.Errorf("precompile %s: %w", source, err)
	}
	data, err := out.ReadFile("result.olean", 128<<20)
	if err != nil || len(data) == 0 {
		return ErrUnsafePath
	}
	return s.publish(buildPath+"/"+strings.TrimSuffix(source, ".lean")+".olean", data)
}

// Keep the branch/evidence path unchanged. Only the compiler and MCP see
// the layout selected by verifier.buildSolutionEntries.
func stagedSolutionPath(files map[string][]byte, path string) string {
	if path != "Solution/Solution.lean" {
		return path
	}
	for _, data := range files {
		if slices.Contains(verifier.ParseImports(string(data)), "Solution.Solution") {
			return path
		}
	}
	return "Solution.lean"
}

func solutionImports(files map[string][]byte, target string) ([]string, error) {
	deps := map[string][]string{}
	var visit func(string) error
	visit = func(path string) error {
		if _, seen := deps[path]; seen {
			return nil
		}
		data, ok := files[path]
		if !ok {
			return fmt.Errorf("%w: missing module %s", ErrInvalid, path)
		}
		deps[path] = nil
		for _, mod := range verifier.ParseImports(string(data)) {
			if mod == "Solution" {
				mod = "Solution.Solution"
			}
			if !strings.HasPrefix(mod, "Solution.") {
				continue
			}
			child := strings.ReplaceAll(mod, ".", "/") + ".lean"
			if child == path {
				return ErrInvalid
			}
			if err := visit(child); err != nil {
				return err
			}
			deps[path] = append(deps[path], child)
		}
		return nil
	}
	if err := visit(target); err != nil {
		return nil, err
	}
	order, err := verifier.TopoSortModules(deps)
	if err != nil {
		return nil, err
	}
	return order[:len(order)-1], nil
}
func frozenChallenge(root, sha string) ([]byte, error) {
	d, err := PinDir(root)
	if err != nil {
		return nil, err
	}
	defer d.Close()
	raw, err := d.ReadFile("01_intake/Challenge.lean", 32<<20)
	if err != nil || digest(raw) != sha {
		return nil, ErrUnsafePath
	}
	if sorry, forbidden := verifier.ScanStaticForbidden(string(raw)); sorry != 0 || len(forbidden) != 0 {
		return nil, ErrInvalid
	}
	return raw, nil
}

// LeafObligation pins exactly one original sorry. HeaderSource is a standalone
// theorem ending in := by; GoalSHA256 is the helper scanner's statement hash.
// A subgoal can differ from its enclosing theorem (e.g. a local have or let).
type LeafObligation struct {
	BranchID, NodeID                   string
	NodeRevision                       int
	LeafDecl, SourceFile, SourceSHA256 string
	HoleStart, HoleEnd                 int
	HeaderSource, GoalSHA256           string
}

func (o LeafObligation) valid() bool {
	return portfolioBranch(o.BranchID) && nonempty(o.NodeID) && o.NodeRevision > 0 && leanIdentifier.MatchString(o.LeafDecl) &&
		solutionFile(o.SourceFile) && hashes(o.SourceSHA256, o.GoalSHA256) && o.HoleStart >= 0 && o.HoleEnd > o.HoleStart &&
		o.HoleEnd-o.HoleStart == len("sorry") && nonempty(o.HeaderSource) && len(o.HeaderSource) <= 128<<10
}

type LeafVerifyOptions struct {
	Screen                                                          HelperScreenOptions
	Budget                                                          *Budget
	ChallengeSHA256                                                 string
	Obligation                                                      LeafObligation
	CandidateTactic                                                 string
	RunID, CallID, ModelRepo, ModelRevisionSHA, GPU, EffectiveDtype string
	Round, CandidateIndex                                           int
}

type LeanDiagnostic struct {
	File              string
	Line, Column      int
	Severity, Message string
}

type LeafVerifyResult struct {
	Receipt                          LeafAuditReceipt
	AssembledSource                  []byte
	InputSHA256, AssembledFileSHA256 string
	Diagnostics                      []LeanDiagnostic
	AttemptedCompile                 bool
}

var (
	ErrLeafRejected    = errors.New("Lean leaf candidate rejected")
	leanTextDiagnostic = regexp.MustCompile(`^(.+?\.lean):([0-9]+):([0-9]+):\s*(error|warning|info):\s*(.*)$`)
)

// Lean 4.35 --json emits one object per diagnostic with a one-based line
// and zero-based column. Also accept legacy multiline diagnostic output.
func parseLeanDiagnostics(raw []byte) ([]LeanDiagnostic, error) {
	var out []LeanDiagnostic
	plain := false
	for line := range strings.SplitSeq(string(raw), "\n") {
		if strings.TrimSpace(line) == "" {
			continue
		}
		var d LeanDiagnostic
		if strings.HasPrefix(strings.TrimSpace(line), "{") {
			var msg struct {
				FileName, Severity, Data, Kind string
				Pos                            struct{ Line, Column int }
			}
			if json.Unmarshal([]byte(line), &msg) != nil {
				return nil, ErrInvalid
			}
			d = LeanDiagnostic{msg.FileName, msg.Pos.Line, msg.Pos.Column, msg.Severity, msg.Data}
			if msg.Kind == "hasSorry" && !strings.Contains(d.Message, "sorry") {
				return nil, ErrInvalid
			}
			plain = false
		} else if match := leanTextDiagnostic.FindStringSubmatch(line); match != nil {
			row, e1 := strconv.Atoi(match[2])
			col, e2 := strconv.Atoi(match[3])
			if e1 != nil || e2 != nil {
				return nil, ErrInvalid
			}
			d = LeanDiagnostic{match[1], row, col, match[4], match[5]}
			plain = true
		} else if plain {
			out[len(out)-1].Message += "\n" + line
			continue
		} else {
			return nil, fmt.Errorf("%w: malformed Lean diagnostic", ErrInvalid)
		}
		if !nonempty(d.File) || d.Line < 1 || d.Column < 0 || !oneOf(d.Severity, "error", "warning", "info", "information") {
			return nil, ErrInvalid
		}
		d.File = strings.TrimPrefix(d.File, "/workspace/")
		out = append(out, d)
	}
	return out, nil
}

type holeSpan struct{ start, end int }

func originalHoles(src []byte) ([]holeSpan, error) {
	spans, _, err := leafLayout(src)
	return spans, err
}

// Compare the assembled command inventory, not just the isolated candidate.
// Include every column-zero head, even for syntax unknown to this scanner.
func leafLayout(src []byte) ([]holeSpan, []string, error) {
	count, bad := verifier.ScanStaticForbidden(string(src))
	if len(bad) != 0 {
		return nil, nil, ErrLeafRejected
	}
	var spans []holeSpan
	var commands []string
	tokens := scanLeanTokens(string(src))
	for i, t := range tokens {
		if t.kind == leanTokenIdent && t.text == "sorry" {
			spans = append(spans, holeSpan{t.start, t.end})
		}
		if t.start == 0 || src[t.start-1] == '\n' || leafCommand(tokens, i) {
			commands = append(commands, t.text)
		}
	}
	// Reject admits and ambiguous/interpolated forms instead of inferring
	// their identity from a count or compiler warning alone.
	if len(spans) != count {
		return nil, nil, ErrLeafRejected
	}
	return spans, commands, nil
}

func indentLeaf(tactic string, column int) string {
	return strings.ReplaceAll(tactic, "\n", "\n"+strings.Repeat(" ", column))
}

func spliceLeaf(src []byte, o LeafObligation, tactic string) []byte {
	if lines := strings.Count(tactic, "\n"); lines > 0 {
		start := bytes.LastIndexByte(src[:o.HoleStart], '\n') + 1
		column := utf8.RuneCount(src[start:o.HoleStart])
		// Bound layout expansion before allocation, using the snapshot limit.
		if column == 0 || column > (8<<20-len(src)-len(tactic))/lines {
			return nil
		}
		tactic = indentLeaf(tactic, column)
	}
	b := make([]byte, 0, len(src)-(o.HoleEnd-o.HoleStart)+len(tactic))
	b = append(b, src[:o.HoleStart]...)
	b = append(b, tactic...)
	return append(b, src[o.HoleEnd:]...)
}

func checkedSplice(src []byte, o LeafObligation, tactic string) ([]byte, []holeSpan, error) {
	if digest(src) != o.SourceSHA256 || o.HoleEnd > len(src) || o.HoleStart < 0 || o.HoleEnd <= o.HoleStart {
		return nil, nil, ErrUnsafePath
	}
	if !validLeafTactic(tactic) {
		return nil, nil, ErrLeafRejected
	}
	before, commands, err := leafLayout(src)
	if err != nil {
		return nil, nil, err
	}
	k := slices.Index(before, holeSpan{o.HoleStart, o.HoleEnd})
	if k < 0 {
		return nil, nil, ErrInvalid
	}
	assembled := spliceLeaf(src, o, tactic)
	if assembled == nil {
		return nil, nil, ErrLeafRejected
	}
	delta := len(assembled) - len(src)
	for _, edge := range []int{o.HoleStart, o.HoleEnd + delta} {
		if edge > 0 && edge < len(assembled) && oneOf(string(assembled[edge-1:edge+1]), "--", "/-", "-/") {
			return nil, nil, ErrLeafRejected
		}
	}
	after, nextCommands, err := leafLayout(assembled)
	if err != nil || !slices.Equal(commands, nextCommands) || len(after) != len(before)-1 ||
		!bytes.Equal(assembled[:o.HoleStart], src[:o.HoleStart]) || !bytes.Equal(assembled[o.HoleEnd+delta:], src[o.HoleEnd:]) {
		return nil, nil, ErrLeafRejected
	}
	for j, h := range before {
		if j == k {
			continue
		}
		if j < k && after[j] != h || j > k && after[j-1] != (holeSpan{h.start + delta, h.end + delta}) {
			return nil, nil, ErrLeafRejected
		}
	}
	return assembled, after, nil
}

// Warnings point at a declaration name, not at individual holes. Attribute
// them to a declaration containing a preserved span, including the target
// declaration itself if another hole remains there.
func leafDiagnosticsOK(diags []LeanDiagnostic, files map[string][]byte, partial bool) bool {
	for _, diag := range diags {
		if diag.Severity == "error" {
			return false
		}
		if diag.Severity != "warning" || !strings.Contains(diag.Message, "sorry") {
			continue
		}
		if !partial || diag.File == "Challenge.lean" || !oneOf(strings.TrimSpace(diag.Message), "declaration uses `sorry`", "declaration uses 'sorry'") {
			return false
		}
		decls, err := solutionDeclarations(files)
		if err != nil {
			return false
		}
		matched := false
		for _, decl := range decls {
			if stagedSolutionPath(files, decl.File) != diag.File || diag.Line < decl.LineStart || diag.Line > decl.LineEnd {
				continue
			}
			spans, err := originalHoles(files[decl.File])
			if err != nil {
				return false
			}
			for _, h := range spans {
				line := 1 + bytes.Count(files[decl.File][:h.start], []byte{'\n'})
				if line >= decl.LineStart && line <= decl.LineEnd {
					matched = true
					break
				}
			}
		}
		if !matched {
			return false
		}
	}
	return true
}

type leafCheck struct {
	files    map[string][]byte
	expected []byte
	target   string
	partial  bool
}

type leafCompiler func(context.Context, LeafVerifyOptions, []byte, leafCheck) ([]LeanDiagnostic, []string, error)

// Build a separate type-only module, not a type inferred from model output.
// Its parameters include implicit and instance binders. The expected stub is
// compiled from the host header only and its exact source is bound in .olean.
func isolatedLeaf(o LeafVerifyOptions) (leafCheck, error) {
	var check leafCheck
	header, err := maskLeanComments(o.Obligation.HeaderSource)
	if err != nil {
		return check, ErrInvalid
	}
	t := scanLeanTokens(header)
	if len(t) < 6 || t[len(t)-2].text != ":=" || t[len(t)-1].text != "by" {
		return check, ErrInvalid
	}
	kind := slices.IndexFunc(t, func(tok leanScanToken) bool { return oneOf(tok.text, "theorem", "lemma") })
	if kind < 0 || kind+5 >= len(t) || t[kind+1].kind != leanTokenIdent {
		return check, ErrInvalid
	}
	name := t[kind+1].text
	if !leanIdentifier.MatchString(name) || name != o.Obligation.LeafDecl && !strings.HasSuffix(o.Obligation.LeafDecl, "."+name) {
		return check, ErrInvalid
	}
	depth, colon := 0, -1
	for i := kind + 2; i < len(t)-2; i++ {
		if isOpenDelim(t[i].text) {
			depth++
		}
		if isCloseDelim(t[i].text) {
			depth--
		}
		if depth == 0 && t[i].text == ":" {
			colon = i
			break
		}
	}
	if colon < 0 || colon == len(t)-3 {
		return check, ErrInvalid
	}
	imports := header[:t[kind].start]
	telescope := header[t[kind+1].end:t[colon].start]
	goal := header[t[colon].end:t[len(t)-2].start]
	check.expected = []byte(imports + "def V6Expected " + telescope + " : Prop := (" + goal + ")\n")
	isolated := strings.TrimSpace(header) + "\n  " + indentLeaf(o.CandidateTactic, 2) + "\n"
	for _, source := range []string{isolated, string(check.expected)} {
		if n, bad := verifier.ScanStaticForbidden(source); n != 0 || len(bad) != 0 {
			return check, ErrLeafRejected
		}
	}
	check.files = map[string][]byte{"Solution/ARLeaf.lean": []byte(isolated)}
	check.target = name
	return check, nil
}

type leafScreen struct {
	helperGate
	assembled func(context.Context, HelperScreenOptions, map[string][]byte) (ScreenedSolution, error)
}

// VerifyBranchLeaf returns evidence and exact bytes, never a write capability.
// The same Domain-B compiler is used for both independent checks.
func VerifyBranchLeaf(ctx context.Context, o LeafVerifyOptions) (LeafVerifyResult, error) {
	if o.Screen.Falsifier.Budget == nil {
		o.Screen.Falsifier.Budget = o.Budget
	}
	g := leafScreen{newHelperGate(o.Screen), ScreenSnapshotBeforeElaboration}
	return verifyBranchLeaf(ctx, o, g, compileLeafDomain)
}

func verifyBranchLeaf(ctx context.Context, o LeafVerifyOptions, g leafScreen, compile leafCompiler) (LeafVerifyResult, error) {
	var out LeafVerifyResult
	ob := o.Obligation
	if o.RunID == "" {
		o.RunID = filepath.Base(o.Screen.RunRoot)
	}
	if !ob.valid() || o.Screen.BranchID != ob.BranchID || !oneOf(o.Screen.SolutionPath, "", ".branches/"+ob.BranchID+"/Solution") ||
		!validLeaf(o.CallID, ob.BranchID, ob.NodeID, ob.LeafDecl, ob.NodeRevision, o.Round) || o.CandidateIndex < 0 ||
		o.Budget == nil || !hashes(o.ChallengeSHA256) || o.EffectiveDtype == "uninitialized" ||
		colabRate(o.ModelRepo, o.ModelRevisionSHA, o.GPU, o.EffectiveDtype) == 0 {
		return out, ErrInvalid
	}
	if !validLeafTactic(o.CandidateTactic) {
		return out, ErrLeafRejected
	}
	challenge, err := frozenChallenge(o.Screen.RunRoot, o.ChallengeSHA256)
	if err != nil {
		return out, err
	}
	g.opts.ChallengeSHA256 = o.ChallengeSHA256
	snapshot, err := g.screen(ctx, ob.SourceFile)
	if err != nil {
		return out, err
	}
	src := snapshot.Files[ob.SourceFile]
	if ob.HoleEnd > len(src) || digest(src) != ob.SourceSHA256 {
		return out, ErrUnsafePath
	}
	decls, err := solutionDeclarations(snapshot.Files)
	if err != nil {
		return out, err
	}
	line := 1 + bytes.Count(src[:ob.HoleStart], []byte{'\n'})
	bound := false
	for _, decl := range decls {
		if decl.Name == ob.LeafDecl && decl.File == ob.SourceFile && line >= decl.LineStart && line <= decl.LineEnd {
			bound = true
		}
	}
	if !bound {
		return out, ErrInvalid
	}
	isolated, err := isolatedLeaf(o)
	if err != nil {
		return out, err
	}
	const isolatedPath = "Solution/ARLeaf.lean"
	headers, err := g.static(ctx, map[string]string{isolatedPath: string(isolated.files[isolatedPath])})
	if err != nil || len(headers) != 1 || headers[0].Name != isolated.target || digest([]byte(headers[0].Statement)) != ob.GoalSHA256 {
		return out, errors.Join(ErrInvalid, err)
	}
	out.AttemptedCompile = true
	first, axioms, err := compile(ctx, o, challenge, isolated)
	out.Diagnostics = first
	if err != nil {
		return out, err
	}
	if !standardAxioms(axioms) || !leafDiagnosticsOK(first, isolated.files, false) {
		return out, ErrLeafRejected
	}
	assembled, remaining, err := checkedSplice(src, ob, o.CandidateTactic)
	if err != nil {
		return out, err
	}
	files := maps.Clone(snapshot.Files)
	files[ob.SourceFile] = assembled
	// The declaration parser returns stable SolutionKey order. Only proof
	// contents and source positions may change, never declaration identities.
	next, err := solutionDeclarations(files)
	if err != nil || len(next) != len(decls) {
		return out, ErrLeafRejected
	}
	for i, d := range decls {
		if d.File != next[i].File || d.Name != next[i].Name || d.Kind != next[i].Kind || d.Visibility != next[i].Visibility {
			return out, ErrLeafRejected
		}
	}
	screened, err := g.assembled(ctx, g.opts, files)
	if err != nil {
		return out, err
	}
	second := leafCheck{files: screened.Files, target: ob.LeafDecl, partial: len(remaining) > 0}
	diags, more, err := compile(ctx, o, challenge, second)
	out.Diagnostics = append(out.Diagnostics, diags...)
	if err != nil {
		return out, err
	}
	if !leafDiagnosticsOK(diags, screened.Files, second.partial) || !standardAxioms(more) {
		return out, ErrLeafRejected
	}
	axioms = append(slices.Clone(axioms), more...)
	if len(axioms) == 0 {
		axioms = []string{}
	}
	slices.Sort(axioms)
	out.Receipt = LeafAuditReceipt{
		SchemaVersion: LeafAuditReceiptSchema, RunID: o.RunID, CallID: o.CallID, Round: o.Round,
		BranchID: ob.BranchID, NodeID: ob.NodeID, NodeRevision: ob.NodeRevision, LeafDecl: ob.LeafDecl,
		GoalSHA256: ob.GoalSHA256, CandidateIndex: o.CandidateIndex, CandidateSHA256: digest([]byte(o.CandidateTactic)),
		AssembledFile: ob.SourceFile, AssembledFileSHA256: digest(assembled), SorryBefore: len(remaining) + 1, SorryAfter: len(remaining),
		IsolatedPassed: true, AssembledPassed: true, Axioms: slices.Compact(axioms), ModelRepo: o.ModelRepo,
		ModelRevisionSHA: o.ModelRevisionSHA, GPU: o.GPU, EffectiveDtype: o.EffectiveDtype, VerifiedUTC: utcStamp(time.Now()),
	}
	if err := out.Receipt.Validate(); err != nil {
		return LeafVerifyResult{}, err
	}
	out.InputSHA256, out.AssembledSource, out.AssembledFileSHA256 = ob.SourceSHA256, assembled, out.Receipt.AssembledFileSHA256
	return out, nil
}

// Reuse the repository's pure-data auditor (no solution imports in the
// checker itself, no extension initializers) and its exact comparator. Only
// the driver's entry point differs: a partial branch has preserved holes.
const leafAuditDriver = `
end V6Auditor
open V6Auditor

def main (args : List String) : IO UInt32 := do
  let mode :: target :: mods := args | return 1
  let some decl := parseName target | return 1
  Lean.initSearchPath (← Lean.findSysroot)
  let mut imports : Array Import := #[]
  for mod in mods do
    let some name := parseName mod | return 1
    imports := imports.push { module := name }
  let env ← Lean.importModules imports {} (plugins := #[]) (leakEnv := false) (loadExts := false)
  let some (.thmInfo thm) := env.find? decl | return 1
  let some origin := env.getModuleIdxFor? decl | return 1
  let mut localProof := false
  let mut cache : AxiomState := {}
  for m in imports do
    let some idx := env.getModuleIdx? m.module | return 1
    if idx == origin && m.module.toString != "Challenge" then localProof := true
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let some ci := env.find? n | return 1
      if ci.isUnsafe || (ci.isPartial && !isBenignCompilerUnsafeRec env idx n) then return 1
      if Lean.isExtern env n || (Lean.Compiler.getImplementedBy? env n).isSome then return 1
      if let .axiomInfo _ := ci then return 1
      let (axs, next) := collectAxiomsFor env cache n
      cache := next
      for ax in axs do
        if mode == "holes" && m.module.toString != "Challenge" && ax.toString == "sorryAx" then continue
        unless ["propext", "Classical.choice", "Quot.sound"].contains ax.toString do return 1
  unless localProof do return 1
  if mode == "isolated" then
    let some expected ← helperGoal "/workspace/.lake/build/lib/lean/V6Expected.lean" | return 1
    let findLocal := fun n => if env.getModuleIdxFor? n == some origin then env.find? n else none
    let some actual := inlineLocalAuxProofs decl findLocal thm.type | return 1
    unless thm.levelParams == expected.levelParams && exprAlphaEq actual expected.unfolded do return 1
  let (axs, _) := collectAxiomsFor env cache decl
  let names := (axs.toList.map Name.toString).filter (· != "sorryAx")
  IO.println ("AR_LEAF_OK|" ++ String.intercalate "," names)
  return 0
`

func leafAuditor(rt ToolRuntime) ([]byte, error) {
	repo, _, err := rt.roots()
	if err != nil {
		return nil, err
	}
	d, err := pinDir(repo, false, true)
	if err != nil {
		return nil, err
	}
	defer d.Close()
	raw, err := d.ReadFile("internal/v6/verifier/auditor.lean", toolLimit)
	if err != nil || digest(raw) != "3e6ecb0b0c60418530f2a5ea8c8ca5e8de3900cdf6e3fabcadf2358112a2ab25" {
		return nil, ErrUnsafePath
	}
	prefix, _, ok := bytes.Cut(raw, []byte("def runAudit (cli : CliArgs)"))
	if !ok {
		return nil, ErrInvalid
	}
	return append(bytes.Clone(prefix), leafAuditDriver...), nil
}

func leafOrder(files map[string][]byte) ([]string, error) {
	deps := map[string][]string{}
	for path, raw := range files {
		staged := stagedSolutionPath(files, path)
		if _, found := deps[staged]; found {
			return nil, ErrInvalid
		}
		deps[staged] = nil
		for _, mod := range verifier.ParseImports(string(raw)) {
			if mod == "Solution" || strings.HasPrefix(mod, "Solution.") {
				child := strings.ReplaceAll(mod, ".", "/") + ".lean"
				if child == staged {
					return nil, ErrInvalid
				}
				deps[staged] = append(deps[staged], child)
			}
		}
	}
	for _, children := range deps {
		for _, child := range children {
			if _, ok := deps[child]; !ok {
				return nil, ErrInvalid
			}
		}
	}
	return verifier.TopoSortModules(deps)
}

func (s *lakeStage) leafTool(ctx context.Context, lr *leanRuntime, argv ...string) ([]byte, error) {
	if err := s.verify(); err != nil {
		return nil, err
	}
	var b domainBinds
	defer b.close()
	args, err := s.args(lr, &b)
	if err != nil {
		return nil, err
	}
	args = append(args, "--")
	raw, err := runDomain(ctx, &b, append(args, argv...), nil)
	if check := s.verify(); check != nil {
		return nil, check
	}
	return raw, err
}

func compileLeafDomain(ctx context.Context, o LeafVerifyOptions, challenge []byte, check leafCheck) (diags []LeanDiagnostic, axioms []string, err error) {
	rt := o.Screen.Falsifier.Runtime
	lr, err := loadLeanRuntime(rt)
	if err != nil {
		return nil, nil, err
	}
	defer lr.close()
	audit, err := leafAuditor(rt)
	if err != nil {
		return nil, nil, err
	}
	order, err := leafOrder(check.files)
	if err != nil {
		return nil, nil, err
	}
	s, err := newLakeStage(o.Screen.RunRoot, o.Screen.BranchID)
	if err != nil {
		return nil, nil, err
	}
	defer func() { err = errors.Join(err, s.close()) }()
	const manifest = `{"version":"1.2.0","name":"proofBranch","packages":[],"packagesDir":".lake/packages","lakeDir":".lake","fixedToolchain":true}`
	for name, data := range map[string][]byte{"lean-toolchain": lr.pin, "lakefile.toml": []byte(lakeProject), "lake-manifest.json": []byte(manifest), "Challenge.lean": challenge, "LeafAudit.lean": audit} {
		if err = s.publish(name, data); err != nil {
			return nil, nil, err
		}
	}
	for path, data := range check.files {
		if err = s.publish(stagedSolutionPath(check.files, path), data); err != nil {
			return nil, nil, err
		}
	}
	lease, err := o.Budget.AcquireBatch(ctx)
	if err != nil {
		return nil, nil, err
	}
	defer func() { err = errors.Join(err, lease.Close()) }()
	ctx, cancel := context.WithTimeout(ctx, 180*time.Second)
	defer cancel()
	if err = s.compileModule(ctx, lr, "Challenge.lean", &diags); err != nil {
		return diags, nil, err
	}
	mode := "complete"
	if check.expected != nil {
		mode = "isolated"
		stub := string(check.expected)
		if err = s.publish(buildPath+"/V6Expected.lean", check.expected); err != nil {
			return diags, nil, err
		}
		if err = s.publish("V6Expected.lean", []byte(stub+"\ndef V6ExpectedSource : String := "+strconv.Quote(stub)+"\n")); err != nil {
			return diags, nil, err
		}
		if err = s.compileModule(ctx, lr, "V6Expected.lean", &diags); err != nil {
			return diags, nil, err
		}
	} else if check.partial {
		mode = "holes"
	}
	modules := []string{"Challenge"}
	for _, path := range order {
		if err = s.compileModule(ctx, lr, path, &diags); err != nil {
			return diags, nil, err
		}
		modules = append(modules, strings.ReplaceAll(strings.TrimSuffix(path, ".lean"), "/", "."))
	}
	if !leafDiagnosticsOK(diags, check.files, check.partial) {
		return diags, nil, ErrLeafRejected
	}
	argv := []string{"/opt/lean/bin/lean", "-M", "4096", "-j", "2", "--run", "/workspace/LeafAudit.lean", mode, check.target}
	raw, err := s.leafTool(ctx, lr, append(argv, modules...)...)
	if err != nil {
		var exit *domainExit
		if errors.As(err, &exit) && exit.code == 1 && len(raw) == 0 {
			return diags, nil, ErrLeafRejected
		}
		return diags, nil, fmt.Errorf("leaf auditor: %w", err)
	}
	list, ok := strings.CutPrefix(strings.TrimSpace(string(raw)), "AR_LEAF_OK|")
	if !ok {
		return diags, nil, ErrLeafRejected
	}
	if list != "" {
		axioms = strings.Split(list, ",")
	}
	if !standardAxioms(axioms) {
		return diags, nil, ErrLeafRejected
	}
	if !check.partial {
		if _, err = s.leafTool(ctx, lr, append([]string{"/opt/lean/bin/leanchecker"}, modules...)...); err != nil {
			return diags, nil, fmt.Errorf("leaf leanchecker: %w", err)
		}
	}
	return diags, axioms, nil
}

// BranchRepairOptions selects one controller-owned branch and a relative
// Solution/... target. The worker cannot choose an output path or executable.
type BranchRepairOptions struct {
	Screen                  HelperScreenOptions
	Budget                  *Budget
	ChallengeSHA256, Target string
}

type BranchRepairResult struct {
	Source          []byte            `json:"-"`
	InputSHA256     string            `json:"-"`
	SorryBefore     int               `json:"sorry_before"`
	SorryAfter      int               `json:"sorry_after"`
	CompiledOK      bool              `json:"compiled_ok"`
	PartialProgress bool              `json:"partial_progress"`
	SandboxEnforced bool              `json:"sandbox_enforced"`
	Replacements    map[string]string `json:"replacements"`
	FailedModule    string            `json:"failed_module"`
}

// RepairBranchFile is the batch entry point for the checkpoint. It never
// reopens a worker file after screening or writes into a live branch. The
// controller can promote Source only against the returned input digest.
func RepairBranchFile(ctx context.Context, o BranchRepairOptions) (BranchRepairResult, error) {
	var result BranchRepairResult
	if o.Budget == nil || !solutionFile(o.Target) || !hashes(o.ChallengeSHA256) {
		return result, ErrInvalid
	}
	snapshot, err := ScreenFileHelpersBeforeElaboration(ctx, o.Screen)
	if err != nil {
		return result, err
	}
	if _, ok := snapshot.Files[o.Target]; !ok {
		return result, ErrUnsafePath
	}
	challenge, err := frozenChallenge(o.Screen.RunRoot, o.ChallengeSHA256)
	if err != nil {
		return result, err
	}
	dir, err := os.MkdirTemp("", "ar-batch-")
	if err != nil {
		return result, err
	}
	defer os.RemoveAll(dir)
	stage, err := PinDir(dir)
	if err != nil {
		return result, err
	}
	defer stage.Close()
	if err = stage.publish("Challenge.lean", challenge, 0444, true); err != nil {
		return result, err
	}
	for path, raw := range snapshot.Files {
		if err = stage.publish(path, raw, 0444, true); err != nil {
			return result, err
		}
	}
	lease, err := o.Budget.AcquireBatch(ctx)
	if err != nil {
		return result, err
	}
	defer lease.Close()
	bounded, cancel := context.WithTimeout(ctx, 90*time.Second)
	defer cancel()
	result, err = o.runApollo(bounded, stage)
	if err != nil {
		return BranchRepairResult{}, err
	}
	result.InputSHA256 = digest(snapshot.Files[o.Target])
	return result, nil
}

// Enclose the entire cascade (including its per-invocation bwrap monitors)
// in one PID namespace. Even setsid children of a timed-out inner monitor
// must be gone when the outer bwrap reaps PID 1 and runDomain returns.
func apolloArgs(b *domainBinds, repo string, lr *leanRuntime, stage *PinnedDir, target string) ([]string, error) {
	args := domainArgs()
	for _, mount := range []struct {
		dir        *PinnedDir
		mode, dest string
	}{
		{lr.toolchain, "--ro-bind-fd", "/opt/elan/toolchains/" + filepath.Base(lr.toolchain.path)},
		{lr.lake, "--ro-bind-fd", "/opt/verification/lean/.lake"},
		{stage, "--bind-fd", "/workspace"},
	} {
		fd, err := b.directory(mount.dir)
		if err != nil {
			return nil, err
		}
		args = append(args, mount.mode, fd, mount.dest)
	}
	for _, group := range []struct {
		dir   string
		names []string
	}{
		{"engine/v6", []string{"apollo_cascade.py", "lean_lsp.py", "path_guard.py", "sandbox.py"}},
		{"verification/lean", []string{"lean-toolchain", "lakefile.toml"}},
	} {
		d, err := pinDir(filepath.Join(repo, group.dir), false, true)
		if err != nil {
			return nil, err
		}
		b.owned = append(b.owned, d)
		for _, name := range group.names {
			fd, err := b.file(d, name)
			if err != nil {
				return nil, err
			}
			args = append(args, "--ro-bind-fd", fd, "/opt/"+group.dir+"/"+name)
		}
	}
	return append(args, "--setenv", "ELAN_HOME", "/opt/elan", "--setenv", "LAKE_NO_CACHE", "true", "--chdir", "/opt",
		"--", "/usr/bin/python3", "-B", "-s", "-S", "-m", "engine.v6.apollo_cascade",
		"--file=/workspace/"+target, "--out=/workspace/Repaired.lean", "--challenge=/workspace/Challenge.lean",
		"--solution-root=/workspace/Solution", "--lean-root=/opt/verification/lean", "--timeout=90"), nil
}

func (o BranchRepairOptions) runApollo(ctx context.Context, stage *PinnedDir) (BranchRepairResult, error) {
	var result BranchRepairResult
	r := o.Screen.Falsifier.Runtime
	repo, _, err := r.roots()
	if err != nil {
		return result, err
	}
	lr, err := loadLeanRuntime(r)
	if err != nil {
		return result, err
	}
	defer lr.close()
	var binds domainBinds
	defer binds.close()
	args, err := apolloArgs(&binds, repo, lr, stage, o.Target)
	if err != nil {
		return result, err
	}
	raw, runErr := runDomain(ctx, &binds, args, nil)
	if err = errors.Join(ctx.Err(), lr.toolchain.Verify(), lr.lake.Verify(), stage.Verify()); err != nil {
		return result, err
	}
	if json.Unmarshal(raw, &result) != nil || !result.SandboxEnforced || result.FailedModule != "" {
		return result, errors.Join(errors.New("APOLLO sandbox or compile failure"), runErr)
	}
	// The legacy CLI also exits 1 for a successful compile with no gains.
	var exit *domainExit
	if runErr != nil && (!errors.As(runErr, &exit) || exit.code != 1 || result.PartialProgress || result.CompiledOK) {
		return result, runErr
	}
	if result.SorryAfter < 0 || result.SorryBefore < result.SorryAfter || result.CompiledOK != (result.SorryAfter == 0) || result.PartialProgress != (result.SorryAfter > 0 && result.SorryAfter < result.SorryBefore) {
		return result, ErrInvalid
	}
	result.Source, err = stage.ReadFile("Repaired.lean", 32<<20)
	return result, err
}

func (s *lakeStage) prepare(ctx context.Context, lr *leanRuntime, o ToolProxyOptions, frozen ScreenedSolution, target string) error {
	challenge, err := frozenChallenge(o.Screen.RunRoot, o.ChallengeSHA256)
	if err != nil {
		return err
	}
	imports, err := solutionImports(frozen.Files, target)
	if err != nil {
		return err
	}
	// A missing manifest makes Lake try to update the read-only workspace
	// and silently fall back to a server without moreServerArgs.
	const manifest = `{"version":"1.2.0","name":"proofBranch","packages":[],"packagesDir":".lake/packages","lakeDir":".lake","fixedToolchain":true}`
	for path, raw := range map[string][]byte{"lean-toolchain": lr.pin, "lakefile.toml": []byte(lakeProject), "lake-manifest.json": []byte(manifest), "Challenge.lean": challenge} {
		if err = s.publish(path, raw); err != nil {
			return err
		}
	}
	lease, err := o.Budget.AcquireBatch(ctx)
	if err != nil {
		return err
	}
	defer lease.Close()
	if err = s.compile(ctx, lr, "Challenge.lean"); err != nil {
		return err
	}
	for _, path := range slices.Sorted(maps.Keys(frozen.Files)) {
		if !solutionFile(path) {
			return ErrUnsafePath
		}
		if err = s.publish(stagedSolutionPath(frozen.Files, path), frozen.Files[path]); err != nil {
			return err
		}
	}
	for _, path := range imports {
		if err = s.compile(ctx, lr, stagedSolutionPath(frozen.Files, path)); err != nil {
			return err
		}
	}
	return s.verify()
}

func serverEnv(role string) []string {
	disabled := disabledTools
	if role == "simplify-finder" {
		disabled += ",lean_completions"
	}
	return []string{"--setenv", "PYTHONPATH", "/opt/venv-site", "--setenv", "LEAN_LSP_MAX_OPEN_FILES", "1", "--setenv", "LEAN_MCP_SCRATCH_SLOTS", "0", "--setenv", "LEAN_REPL", "false", "--setenv", "LEAN_MCP_DISABLED_TOOLS", disabled, "--setenv", "LEAN_PROJECT_PATH", "/workspace", "--setenv", "LEAN_LOG_LEVEL", "ERROR"}
}
func (s *lakeStage) serverArgs(lr *leanRuntime, r ToolRuntime, role string, b *domainBinds) ([]string, error) {
	if !validRole(role) {
		return nil, ErrToolNotAllowed
	}
	args, err := s.args(lr, b)
	if err != nil {
		return nil, err
	}
	_, runtime, err := r.roots()
	if err != nil {
		return nil, err
	}
	site, err := pinSite(runtime)
	if err != nil {
		return nil, err
	}
	b.owned = append(b.owned, site)
	fd, err := b.directory(site)
	if err != nil {
		return nil, err
	}
	scripts, err := r.scripts(b)
	if err != nil {
		return nil, err
	}
	args = append(args, scripts...)
	args = append(args, "--ro-bind-fd", fd, "/opt/venv-site")
	args = append(args, serverEnv(role)...)
	return append(args, "--", "/usr/bin/python3", "-B", "-s", launcherPath, "--serve", role), nil
}

// Every thread may fork. Following only the group leader's children misses
// workers created by asyncio's executor threads; process groups miss setsid.
func countLeanProcs(root int) (int, error) {
	if root <= 1 {
		return 0, ErrInvalid
	}
	queue := []int{root}
	seen := map[int]bool{}
	count := 0
	for len(queue) > 0 {
		pid := queue[0]
		queue = queue[1:]
		if seen[pid] {
			continue
		}
		seen[pid] = true
		if len(seen) > 512 {
			return count, ErrLeanProcessLimit
		}
		base := "/proc/" + strconv.Itoa(pid)
		comm, err := os.ReadFile(base + "/comm")
		if pid != root && errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil {
			return count, err
		}
		exe, _ := os.Readlink(base + "/exe")
		if filepath.Base(exe) == "lean" || strings.TrimSpace(string(comm)) == "lean" {
			count++
			if count > 2 {
				return count, nil
			}
		}
		tasks, err := os.ReadDir(base + "/task")
		if pid != root && errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil {
			return count, err
		}
		for _, task := range tasks {
			raw, err := os.ReadFile(base + "/task/" + task.Name() + "/children")
			if errors.Is(err, fs.ErrNotExist) {
				continue
			}
			if err != nil {
				return count, err
			}
			for _, field := range strings.Fields(string(raw)) {
				child, err := strconv.Atoi(field)
				if err != nil || child <= 1 {
					return count, ErrInvalid
				}
				queue = append(queue, child)
			}
		}
	}
	return count, nil
}

type lspSession struct {
	stage  *lakeStage
	lean   *leanRuntime
	binds  domainBinds
	lease  *Permit
	proc   *domainProcess
	cancel context.CancelFunc
	in     io.WriteCloser
	out    *bufio.Reader
	seq    int
}

func launchLSP(ctx context.Context, o ToolProxyOptions, frozen ScreenedSolution, target string) (mcpSession, error) {
	ctx, cancel := context.WithTimeout(ctx, 90*time.Second)
	defer cancel()
	s := &lspSession{}
	if err := s.start(ctx, o, frozen, target); err != nil {
		return nil, errors.Join(err, s.close())
	}
	return s, nil
}
func (s *lspSession) start(ctx context.Context, o ToolProxyOptions, frozen ScreenedSolution, target string) error {
	r := o.Screen.Falsifier.Runtime
	var err error
	s.lean, err = loadLeanRuntime(r)
	if err != nil {
		return err
	}
	s.stage, err = newLakeStage(o.Screen.RunRoot, o.Screen.BranchID)
	if err != nil {
		return err
	}
	if err = s.stage.prepare(ctx, s.lean, o, frozen, target); err != nil {
		return err
	}
	args, err := s.stage.serverArgs(s.lean, r, o.Role, &s.binds)
	if err != nil {
		return err
	}
	s.lease, err = o.Budget.AcquireInteractive(ctx)
	if err != nil {
		return err
	}
	if err = s.stage.verify(); err != nil {
		return err
	}
	// Lifetime spans requests. Request cancellation kills the namespace; the
	// serialized proxy then waits for it before it can dispatch again.
	lifetime, cancel := context.WithCancel(context.WithoutCancel(ctx))
	s.cancel = cancel
	cmd := exec.CommandContext(lifetime, "/usr/bin/bwrap", args...)
	s.in, err = cmd.StdinPipe()
	if err != nil {
		return err
	}
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		return err
	}
	s.out = bufio.NewReaderSize(stdout, toolLimit)
	s.proc, err = startDomain(cmd, &s.binds)
	if err != nil {
		return err
	}
	return s.initialize(ctx, o.Role)
}
func (s *lspSession) count() (int, error) {
	if s.proc.child.Load() == nil {
		return 0, errors.New("no bwrap namespace init")
	}
	return countLeanProcs(s.proc.cmd.Process.Pid)
}
func (s *lspSession) close() error {
	var err error
	if s.cancel != nil {
		s.cancel()
	}
	if s.in != nil {
		s.in.Close()
	}
	if s.proc != nil {
		// SIGKILL of namespace init is the ordinary shutdown path. wait always
		// joins the status reader, including the startup-error path.
		_ = s.proc.wait()
		if s.proc.cmd.ProcessState == nil {
			return errors.New("bwrap not reaped; lease retained")
		}
		err = s.binds.verify()
	}
	if s.lease != nil {
		err = errors.Join(err, s.lease.Close())
	}
	s.binds.close()
	if s.stage != nil {
		err = errors.Join(err, s.stage.close())
	}
	if s.lean != nil {
		s.lean.close()
	}
	return err
}
func (s *lspSession) initialize(ctx context.Context, role string) error {
	params := map[string]any{"protocolVersion": "2025-11-25", "capabilities": map[string]any{}, "clientInfo": map[string]string{"name": "autoresearcher", "version": "1"}}
	if _, err := s.rpc(ctx, "initialize", params); err != nil {
		return err
	}
	if _, err := io.WriteString(s.in, "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}\n"); err != nil {
		return err
	}
	result, err := s.rpc(ctx, "tools/list", nil)
	if err != nil {
		return err
	}
	var catalog struct {
		Tools []struct {
			Name string `json:"name"`
		} `json:"tools"`
		Next string `json:"nextCursor"`
	}
	if json.Unmarshal(result, &catalog) != nil || catalog.Next != "" {
		return ErrToolNotAllowed
	}
	seen := map[string]bool{}
	for _, tool := range catalog.Tools {
		if seen[tool.Name] || !LeanToolAllowed(role, tool.Name) {
			return ErrToolNotAllowed
		}
		seen[tool.Name] = true
	}
	want := 6
	if role == "simplify-finder" {
		want = 5
	}
	if len(seen) != want || s.proc.child.Load() == nil {
		return ErrToolNotAllowed
	}
	return nil
}
func (s *lspSession) rpc(ctx context.Context, method string, params map[string]any) (json.RawMessage, error) {
	stop := context.AfterFunc(ctx, s.cancel)
	defer stop()
	s.seq++
	req := map[string]any{"jsonrpc": "2.0", "id": s.seq, "method": method}
	if params != nil {
		req["params"] = params
	}
	if err := json.NewEncoder(s.in).Encode(req); err != nil {
		return nil, err
	}
	for range 64 {
		line, err := s.out.ReadSlice('\n')
		if err != nil {
			return nil, fmt.Errorf("MCP %s: %w", method, err)
		}
		var msg struct {
			JSONRPC string          `json:"jsonrpc"`
			ID      *int            `json:"id"`
			Method  string          `json:"method"`
			Error   json.RawMessage `json:"error"`
			Result  json.RawMessage `json:"result"`
		}
		if json.Unmarshal(line, &msg) != nil || msg.JSONRPC != "2.0" {
			return nil, ErrInvalid
		}
		if msg.ID == nil && strings.HasPrefix(msg.Method, "notifications/") {
			continue
		}
		if msg.ID == nil || *msg.ID != s.seq || len(msg.Error) > 0 || len(msg.Result) == 0 {
			return nil, fmt.Errorf("MCP %s: invalid response", method)
		}
		return bytes.Clone(msg.Result), ctx.Err()
	}
	return nil, ErrInvalid
}
func (s *lspSession) call(ctx context.Context, tool string, args map[string]any) (json.RawMessage, error) {
	if err := errors.Join(s.binds.verify(), s.stage.verify()); err != nil {
		return nil, err
	}
	ctx, cancel := context.WithTimeout(ctx, 90*time.Second)
	defer cancel()
	// Also catch excess workers while waiting for a long elaboration, not just
	// at the two request boundaries enforced by ToolProxy.guard.
	done := make(chan error, 1)
	go func() {
		tick := time.NewTicker(50 * time.Millisecond)
		defer tick.Stop()
		for {
			select {
			case <-ctx.Done():
				done <- nil
				return
			case <-tick.C:
				n, err := s.count()
				if err != nil || n > 2 {
					s.cancel()
					done <- errors.Join(ErrLeanProcessLimit, err)
					return
				}
			}
		}
	}()
	if _, root := s.stage.inventory["Solution.lean"]; root && args["file_path"] == "/workspace/Solution/Solution.lean" {
		args["file_path"] = "/workspace/Solution.lean"
	}
	result, err := s.rpc(ctx, "tools/call", map[string]any{"name": tool, "arguments": args})
	cancel()
	if err = errors.Join(err, <-done, s.stage.verify()); err != nil {
		return nil, err
	}
	return result, nil
}
