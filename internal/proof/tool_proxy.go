package proof

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"maps"
	"net"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
	"syscall"
	"time"
	"unicode/utf8"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
)

var (
	slugModule          = regexp.MustCompile(`^[a-zA-Z_][a-zA-Z0-9_']*$`)
	ErrHelperFalsified  = errors.New("helper_falsified")
	ErrToolNotAllowed   = errors.New("tool_not_allowed")
	ErrLeanProcessLimit = errors.New("lean_process_limit")
)

// HelperScreenOptions comes only from the controller. Planned maps qualified
// Lean declaration names to blueprint identities. The default source tree is
// the branch; the two other roots are for the post-proof finder and editor.
type HelperScreenOptions struct {
	RunRoot, BranchID string
	// Required for a detached assembled snapshot (no live branch mount).
	ChallengeSHA256 string
	// Exemption requires both the trusted target name and its exact type.
	TargetDecl, TargetStatementSHA256 string
	SolutionPath                      string
	Planned                           map[string]StatementRef
	Falsifier                         Falsifier
}

func (o HelperScreenOptions) solution() (string, error) {
	if !branchPattern.MatchString(o.BranchID) {
		return "", ErrUnsafePath
	}
	branch := ".branches/" + o.BranchID + "/Solution"
	if o.SolutionPath == "" {
		return branch, nil
	}
	if !oneOf(o.SolutionPath, branch, "Solution", ".simplify_work/Solution") {
		return "", ErrUnsafePath
	}
	return o.SolutionPath, nil
}

// ScreenedSolution contains only the bytes that were statically checked and
// whose helper records have been fsynced. Never bind the live worker directory.
type ScreenedSolution struct {
	Files   map[string][]byte
	Records []SubLemmaScreenRecord
}

type helperHeader struct {
	File      string `json:"file"`
	Name      string `json:"name"`
	Statement string `json:"lean_statement"`
}

type helperGate struct {
	opts         HelperScreenOptions
	static       func(context.Context, map[string]string) ([]helperHeader, error)
	check        func(context.Context, string, SubLemmaCheckSpec) (FalsifyDiagnostics, error)
	beforeSearch func() error
}

func newHelperGate(o HelperScreenOptions) helperGate {
	return helperGate{opts: o, static: o.Falsifier.Runtime.screen, check: o.Falsifier.CheckDiagnostics}
}

// ScreenFileHelpersBeforeElaboration is shared by the interactive proxy and
// the checkpoint immediately before APOLLO / HarvestVault (including turns
// that made no tool calls). A refutation also blocks all subsequent retries.
func ScreenFileHelpersBeforeElaboration(ctx context.Context, o HelperScreenOptions) (ScreenedSolution, error) {
	return newHelperGate(o).screen(ctx, "")
}

// Retain each file and each ancestor descriptor until the post-screen harvest.
// Re-reading through the descriptor and comparing the inventory catches both
// in-place edits and replacements with byte-identical files.
type solutionPins struct {
	files  generationFiles
	dirs   []*PinnedDir
	opened []*os.File
	checks []func() error
	total  int
}

func (s *solutionPins) close() {
	for _, f := range s.opened {
		f.Close()
	}
	for _, d := range s.dirs {
		d.Close()
	}
}
func (s *solutionPins) collect(d *PinnedDir, prefix string) error {
	s.dirs = append(s.dirs, d)
	if len(s.dirs) > 256 {
		return ErrUnsafePath
	}
	if err := s.remember(d.dir); err != nil {
		return err
	}
	entries, err := d.dir.ReadDir(513)
	if err != nil && !errors.Is(err, io.EOF) {
		return err
	}
	if len(entries) > 512 {
		return ErrUnsafePath
	}
	for _, ent := range entries {
		name := ent.Name()
		path := prefix + name
		if ent.IsDir() {
			if !slugModule.MatchString(name) {
				return ErrUnsafePath
			}
			child, err := d.subdir(name, false)
			if err != nil {
				return err
			}
			if err = s.collect(child, path+"/"); err != nil {
				return err
			}
			continue
		}
		if !solutionFile(path) || !slugModule.MatchString(strings.TrimSuffix(name, ".lean")) || strings.EqualFold(name, "Challenge.lean") || len(s.files) >= 256 {
			return ErrUnsafePath
		}
		f, err := d.openRegular(name, os.O_RDONLY, 0)
		if err != nil {
			return err
		}
		s.opened = append(s.opened, f)
		if err = s.remember(f); err != nil {
			return err
		}
		raw, err := d.readOpen(f, name, int64((8<<20)-s.total))
		if err != nil {
			return err
		}
		if !utf8.Valid(raw) || bytes.IndexByte(raw, 0) >= 0 {
			return ErrInvalid
		}
		s.total += len(raw)
		s.files[path] = raw
		s.checks = append(s.checks, func() error { return d.checkFile(f, name) })
	}
	return d.Verify()
}

// The directory change time also binds inventory changes (new files that
// were not open when the scan began). Do not read unbounded new worker data.
func (s *solutionPins) remember(f *os.File) error {
	st, err := f.Stat()
	if err != nil {
		return err
	}
	ctime := st.Sys().(*syscall.Stat_t).Ctim
	s.checks = append(s.checks, func() error {
		current, err := f.Stat()
		if err != nil || current.Sys().(*syscall.Stat_t).Ctim != ctime {
			return ErrUnsafePath
		}
		return nil
	})
	return nil
}
func (s *solutionPins) verify() error {
	for _, d := range s.dirs {
		if err := d.Verify(); err != nil {
			return err
		}
	}
	for _, check := range s.checks {
		if err := check(); err != nil {
			return err
		}
	}
	return nil
}

func (g helperGate) screen(ctx context.Context, target string) (ScreenedSolution, error) {
	var out ScreenedSolution
	rel, err := g.opts.solution()
	if err != nil {
		return out, err
	}
	stage, err := openStage(g.opts.RunRoot, false)
	if err != nil {
		return out, err
	}
	defer stage.Close()
	root, err := stage.subdir(rel, false)
	if err != nil {
		return out, err
	}
	pins := solutionPins{files: generationFiles{}}
	defer pins.close()
	if err = pins.collect(root, "Solution/"); err != nil {
		return out, err
	}
	if _, ok := pins.files[target]; target != "" && !ok {
		return out, ErrUnsafePath
	}
	return g.screenInventory(ctx, stage, pins.files, pins.verify)
}

// ScreenSnapshotBeforeElaboration never publishes the candidate into the
// branch. Freeze the caller's bytes and use exactly the live helper gate.
func ScreenSnapshotBeforeElaboration(ctx context.Context, o HelperScreenOptions, assembledFiles map[string][]byte) (ScreenedSolution, error) {
	return newHelperGate(o).snapshot(ctx, assembledFiles)
}

func (g helperGate) snapshot(ctx context.Context, assembledFiles map[string][]byte) (ScreenedSolution, error) {
	var out ScreenedSolution
	if _, err := g.opts.solution(); err != nil || !hashes(g.opts.ChallengeSHA256) || len(assembledFiles) == 0 || len(assembledFiles) > 256 {
		return out, ErrInvalid
	}
	verify := func() error {
		_, err := frozenChallenge(g.opts.RunRoot, g.opts.ChallengeSHA256)
		return err
	}
	if err := verify(); err != nil {
		return out, err
	}
	files := make(map[string][]byte, len(assembledFiles))
	remaining := 8 << 20
	dirs := map[string]bool{}
	for path, data := range assembledFiles {
		if !solutionFile(path) || !local(path) || strings.EqualFold(filepath.Base(path), "Challenge.lean") || len(data) > remaining || !utf8.Valid(data) || bytes.IndexByte(data, 0) >= 0 {
			return out, ErrUnsafePath
		}
		for _, part := range strings.Split(strings.TrimSuffix(path, ".lean"), "/") {
			if !slugModule.MatchString(part) {
				return out, ErrUnsafePath
			}
		}
		for dir := filepath.Dir(path); dir != "."; dir = filepath.Dir(dir) {
			dirs[dir] = true
			if len(dirs) > 256 {
				return out, ErrUnsafePath
			}
		}
		remaining -= len(data)
		files[path] = bytes.Clone(data)
	}
	stage, err := openStage(g.opts.RunRoot, false)
	if err != nil {
		return out, err
	}
	defer stage.Close()
	return g.screenInventory(ctx, stage, files, verify)
}

func (g helperGate) screenInventory(ctx context.Context, stage *PinnedDir, files map[string][]byte, verify func() error) (ScreenedSolution, error) {
	var out ScreenedSolution
	// Screen the entire mounted inventory, a strict superset of the target's
	// transitive imports (including private, public and escaped module forms).
	texts := make(map[string]string, len(files))
	for path, data := range files {
		text := string(data)
		if _, bad := verifier.ScanStaticForbidden(text); len(bad) > 0 {
			return out, fmt.Errorf("static_forbidden: %s", bad[0])
		}
		texts[path] = text
	}
	if len(texts) == 0 {
		out.Files = files
		return out, verify()
	}
	headers, err := g.static(ctx, texts)
	if err != nil {
		return out, fmt.Errorf("static_forbidden: %w", err)
	}
	if err = verify(); err != nil {
		return out, err
	}
	out.Records, err = g.screenHeaders(ctx, stage, texts, headers)
	if err != nil {
		return out, err
	}
	if err = errors.Join(ctx.Err(), verify(), stage.Verify()); err != nil {
		return out, err
	}
	out.Files = files
	return out, nil
}

func readEvidence[T interface{ Validate() error }](d *PinnedDir, name string) ([]T, error) {
	f, err := lockFile(d, name, os.O_RDONLY, syscall.LOCK_SH)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	raw, err := d.readOpen(f, name, maxArtifact)
	if err != nil {
		return nil, err
	}
	var entries []T
	for len(raw) > 0 {
		line, rest, ok := bytes.Cut(raw, []byte{'\n'})
		var entry T
		if !ok || novelty.Decode(line, &entry) != nil || entry.Validate() != nil {
			return nil, fmt.Errorf("%w: malformed %s", ErrInvalid, name)
		}
		entries = append(entries, entry)
		raw = rest
	}
	return entries, nil
}

// Keep the read/decide/append sequence serialized even when a checkpoint
// overlaps the last interactive request. The logs themselves remain append-only.
type screenHistory struct {
	latest       map[string]SubLemmaScreenRecord
	obstructions map[StatementRef]bool
}

func loadScreens(d *PinnedDir, branch string) (screenHistory, error) {
	h := screenHistory{map[string]SubLemmaScreenRecord{}, map[StatementRef]bool{}}
	log, err := readEvidence[SubLemmaScreenRecord](d, falsifyName)
	if err != nil {
		return h, err
	}
	for _, r := range log {
		if r.BranchID != branch {
			continue
		}
		prev := h.latest[r.NodeID]
		if prev.NodeRevision >= r.NodeRevision {
			return h, fmt.Errorf("%w: conflicting screen revision", ErrInvalid)
		}
		h.latest[r.NodeID] = r
	}
	events, err := readEvidence[ObstructionEvent](d, obstructionsName)
	if err != nil {
		return h, err
	}
	for _, e := range events {
		if e.BranchID == branch && e.Reason == "falsified" {
			h.obstructions[e.StatementRef] = true
		}
	}
	return h, nil
}
func (g helperGate) binding(header helperHeader, h screenHistory) (StatementRef, error) {
	ref, planned := g.opts.Planned[header.Name]
	if planned && !ref.valid() {
		return StatementRef{}, ErrInvalid
	}
	if !planned {
		ref = StatementRef{NodeID: g.opts.BranchID + ":" + header.File + "#" + header.Name, NodeRevision: 1}
	}
	if prev := h.latest[ref.NodeID]; prev.NodeRevision >= ref.NodeRevision {
		ref = prev.StatementRef
	}
	hash := digest([]byte(header.Statement))
	prev := h.latest[ref.NodeID]
	if ref.LeanStatementSHA256 != "" && hash != ref.LeanStatementSHA256 || prev.NodeRevision == ref.NodeRevision && prev.Verdict == "falsified" && prev.SchemaVersion == SubLemmaScreenSchemaV1 {
		ref.NodeRevision++
	}
	ref.LeanStatementSHA256 = hash
	return ref, nil
}
func (g helperGate) screenOne(ctx context.Context, d *PinnedDir, h screenHistory, s SubLemmaCheckSpec) (SubLemmaScreenRecord, error) {
	r, seen := h.latest[s.NodeID]
	if !seen || r.StatementRef != s.StatementRef {
		if r.NodeRevision >= s.NodeRevision {
			return r, ErrInvalid
		}
		// Recheck under the lock even after the optimistic manifest test in Dispatch.
		if g.beforeSearch != nil {
			if err := g.beforeSearch(); err != nil {
				return r, err
			}
		}
		result, err := g.check(ctx, g.opts.BranchID, s)
		r = result.Screen
		if err != nil {
			return r, err
		}
		if r.SchemaVersion != SubLemmaScreenSchema || r.StatementRef != s.StatementRef || r.BranchID != g.opts.BranchID || r.Validate() != nil || (result.Replay != nil) != (r.Verdict == "falsified") {
			return r, ErrInvalid
		}
		if result.Replay != nil {
			if err = publishReplay(d, g.opts.Falsifier.Authority, *result.Replay, r); err != nil {
				return r, err
			}
		}
		for _, w := range result.Warnings {
			if w.StatementRef != r.StatementRef || w.BranchID != r.BranchID || w.IRSHA256 != r.IRSHA256 || r.Verdict == "falsified" {
				return r, ErrInvalid
			}
		}
		if err = appendWarnings(d, result.Warnings); err != nil {
			return r, err
		}
		if err = appendLine(d, falsifyName, func([]byte) (any, error) { return r, nil }); err != nil {
			return r, err
		}
		h.latest[s.NodeID] = r
	}
	if r.Verdict == "falsified" {
		if err := verifyReplay(d, g.opts.Falsifier.Authority.Policy, r); err != nil {
			return r, err
		}
	}
	if r.Verdict == "falsified" && !h.obstructions[r.StatementRef] {
		id := fmt.Sprintf("%s:%s:%d:%s", r.BranchID, r.NodeID, r.NodeRevision, r.LeanStatementSHA256)
		e := ObstructionEvent{SchemaVersion: ObstructionSchema, StatementRef: r.StatementRef, BranchID: r.BranchID, ObstructionID: "refuted-" + digest([]byte(id)), Reason: "falsified", Detail: "replayed " + r.SolverBackend + " counterexample", TimestampUTC: time.Now().UTC().Format(time.RFC3339Nano)}
		if err := appendLine(d, obstructionsName, func([]byte) (any, error) { return e, e.Validate() }); err != nil {
			return r, err
		}
		h.obstructions[r.StatementRef] = true
	}
	return r, nil
}

// RecoverRefutation can only re-enter screenOne on an exact existing record.
// It needs no signing key and cannot start a search or allocate a revision.
func RecoverRefutation(root string, policy novelty.Policy, s SubLemmaScreenRecord) error {
	d, err := openStage(root, false)
	if err != nil {
		return err
	}
	defer d.Close()
	lock, err := lockFile(d, ".helper_screen.lock", os.O_RDWR|os.O_CREATE, syscall.LOCK_EX)
	if err != nil {
		return err
	}
	defer lock.Close()
	h, err := loadScreens(d, s.BranchID)
	if err != nil {
		return err
	}
	prev := h.latest[s.NodeID]
	if prev.StatementRef != s.StatementRef || prev.Verdict != "falsified" || prev.KernelReplaySHA256 != s.KernelReplaySHA256 {
		return ErrInvalid
	}
	g := newHelperGate(HelperScreenOptions{RunRoot: root, BranchID: s.BranchID, Falsifier: Falsifier{Authority: Authority{Policy: policy}}})
	_, err = g.screenOne(context.Background(), d, h, SubLemmaCheckSpec{StatementRef: s.StatementRef})
	return errors.Join(err, d.checkFile(lock, ".helper_screen.lock"))
}

func (g helperGate) screenHeaders(ctx context.Context, d *PinnedDir, texts map[string]string, headers []helperHeader) ([]SubLemmaScreenRecord, error) {
	// Stage 4.5 has a signed baseline: neither the finder nor an unsuccessful
	// edit may invalidate its log digests. Keep those trial screens in the
	// controller's approved scratch tree, never in the worker's Solution tree.
	if oneOf(g.opts.SolutionPath, "Solution", ".simplify_work/Solution") {
		work, err := d.subdir(".simplify_work", true)
		if err != nil {
			return nil, err
		}
		defer work.Close()
		for _, name := range []string{falsifyName, warningsName, obstructionsName} {
			f, err := work.openRegular(name, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0600)
			if err != nil {
				return nil, err
			}
			if err = f.Close(); err != nil {
				return nil, err
			}
		}
		d = work
	}
	lock, err := lockFile(d, ".helper_screen.lock", os.O_RDWR|os.O_CREATE, syscall.LOCK_EX)
	if err != nil {
		return nil, err
	}
	defer lock.Close()
	h, err := loadScreens(d, g.opts.BranchID)
	if err != nil {
		return nil, err
	}
	var records []SubLemmaScreenRecord
	var blocked error
	seen := map[string]bool{}
	for _, header := range headers {
		if _, ok := texts[header.File]; !ok || !nonempty(header.Name) || !nonempty(header.Statement) {
			return records, ErrInvalid
		}
		if header.Name == g.opts.TargetDecl && digest([]byte(header.Statement)) == g.opts.TargetStatementSHA256 {
			continue
		}
		ref, err := g.binding(header, h)
		if err != nil || seen[ref.NodeID] {
			return records, ErrInvalid
		}
		seen[ref.NodeID] = true
		s := SubLemmaCheckSpec{SchemaVersion: SubLemmaCheckSchema, StatementRef: ref, LeanStatement: header.Statement, Kind: "auto"}
		r, err := g.screenOne(ctx, d, h, s)
		if err != nil {
			return records, err
		}
		records = append(records, r)
		if r.Verdict == "falsified" {
			blocked = ErrHelperFalsified
		}
	}
	boundary := time.Now()
	for _, r := range records {
		when, err := time.Parse(time.RFC3339Nano, r.TimestampUTC)
		if err != nil || !when.Before(boundary) {
			return records, fmt.Errorf("%w: non-preceding screen", ErrInvalid)
		}
	}
	return records, errors.Join(blocked, d.checkFile(lock, ".helper_screen.lock"))
}

// ScreenSubLemma records a planned or recursively split node before dispatch.
// The scheduler owns critical-node pruning and graph publication.
func (f Falsifier) ScreenSubLemma(ctx context.Context, root, branch string, s SubLemmaCheckSpec) (SubLemmaScreenRecord, error) {
	var r SubLemmaScreenRecord
	if s.Validate() != nil || !branchPattern.MatchString(branch) {
		return r, ErrInvalid
	}
	d, err := openStage(root, false)
	if err != nil {
		return r, err
	}
	defer d.Close()
	lock, err := lockFile(d, ".helper_screen.lock", os.O_RDWR|os.O_CREATE, syscall.LOCK_EX)
	if err != nil {
		return r, err
	}
	defer lock.Close()
	h, err := loadScreens(d, branch)
	if err != nil {
		return r, err
	}
	gate := newHelperGate(HelperScreenOptions{RunRoot: root, BranchID: branch, Falsifier: f})
	r, err = gate.screenOne(ctx, d, h, s)
	return r, errors.Join(err, d.checkFile(lock, ".helper_screen.lock"))
}

// ToolRequest is the entire worker-side protocol. Roles, branch, trust roots,
// MCP method and server process are controller capabilities, not JSON fields.
type ToolRequest struct {
	Tool      string         `json:"tool"`
	Arguments map[string]any `json:"arguments"`
}

func validRole(role string) bool {
	return oneOf(role, "formalizer", "simplify-editor", "simplify-finder")
}
func LeanToolAllowed(role, tool string) bool {
	if !validRole(role) {
		return false
	}
	switch tool {
	case "lean_goal", "lean_term_goal", "lean_diagnostic_messages", "lean_hover_info", "lean_file_outline":
		return true
	case "lean_completions":
		return role != "simplify-finder"
	default:
		return false
	}
}
func integerArg(v any, min, max int) (int, bool) {
	switch x := v.(type) {
	case int:
		return x, x >= min && x <= max
	case float64:
		return int(x), x >= float64(min) && x <= float64(max) && x == float64(int(x))
	default:
		return 0, false
	}
}
func leanArguments(req ToolRequest) (string, map[string]any, error) {
	path, ok := req.Arguments["file_path"].(string)
	if !ok || !solutionFile(path) {
		return "", nil, ErrUnsafePath
	}
	allowed := map[string][]string{
		"lean_goal": {"line", "column", "format"}, "lean_term_goal": {"line", "column"},
		"lean_diagnostic_messages": {"start_line", "end_line", "declaration_name"},
		"lean_hover_info":          {"line", "column"}, "lean_file_outline": {"max_declarations"},
		"lean_completions": {"line", "column", "max_completions", "resolve_details"},
	}[req.Tool]
	args := map[string]any{"file_path": "/workspace/" + path}
	for k, v := range req.Arguments {
		if k == "file_path" {
			continue
		}
		if !slices.Contains(allowed, k) {
			return "", nil, ErrToolNotAllowed
		}
		switch k {
		case "format":
			if v != "text" && v != "structured" {
				return "", nil, ErrInvalid
			}
		case "declaration_name":
			name, ok := v.(string)
			if !ok || !vaultDecl.MatchString(name) {
				return "", nil, ErrInvalid
			}
		default:
			min, max := 1, 1000000
			if k == "resolve_details" {
				min, max = 0, 256
			} else if strings.HasPrefix(k, "max_") {
				max = 256
			}
			if _, ok := integerArg(v, min, max); !ok {
				return "", nil, ErrInvalid
			}
		}
		args[k] = v
	}
	if slices.Contains(allowed, "line") && args["line"] == nil || oneOf(req.Tool, "lean_hover_info", "lean_completions") && args["column"] == nil {
		return "", nil, ErrInvalid
	}
	return path, args, nil
}

type ToolProxyOptions struct {
	Role, TrustDir, ChallengeSHA256 string
	Screen                          HelperScreenOptions
	Budget                          *Budget
}

type mcpSession interface {
	count() (int, error)
	call(context.Context, string, map[string]any) (json.RawMessage, error)
	close() error
}
type ToolProxy struct {
	mu       sync.Mutex
	opts     ToolProxyOptions
	gate     helperGate
	branch   *PinnedDir
	launch   func(context.Context, ToolProxyOptions, ScreenedSolution, string) (mcpSession, error)
	session  mcpSession
	manifest map[string]string
	target   string
	peak     int
	closed   bool
}

func NewToolProxy(o ToolProxyOptions) (*ToolProxy, error) {
	if !validRole(o.Role) || !hashes(o.ChallengeSHA256) || o.Budget == nil {
		return nil, ErrInvalid
	}
	rel, err := o.Screen.solution()
	if err != nil {
		return nil, err
	}
	stage, err := openStage(o.Screen.RunRoot, false)
	if err != nil {
		return nil, err
	}
	defer stage.Close()
	branch, err := stage.subdir(rel, false)
	if err != nil {
		return nil, err
	}
	o.Screen.Planned = maps.Clone(o.Screen.Planned)
	if o.Screen.Falsifier.Budget == nil {
		o.Screen.Falsifier.Budget = o.Budget
	}
	if o.Screen.Falsifier.Authority.TrustDir == "" && o.TrustDir != "" && o.Screen.SolutionPath == ".simplify_work/Solution" {
		policy, err := novelty.LoadPolicy(filepath.Join(o.TrustDir, "clearance-policy.json"))
		if err != nil {
			branch.Close()
			return nil, err
		}
		o.Screen.Falsifier.Authority = Authority{o.TrustDir, policy}
	}
	return &ToolProxy{opts: o, gate: newHelperGate(o.Screen), branch: branch, launch: launchLSP}, nil
}
func (p *ToolProxy) stop() error {
	if p.session == nil {
		return nil
	}
	s := p.session
	p.session = nil
	p.manifest = nil
	return s.close()
}
func (p *ToolProxy) Close() error {
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.closed {
		return nil
	}
	p.closed = true
	return errors.Join(p.stop(), p.branch.Close())
}
func (p *ToolProxy) PeakLeanProcesses() int { p.mu.Lock(); defer p.mu.Unlock(); return p.peak }
func (p *ToolProxy) guard() error {
	n, err := p.session.count()
	p.peak = max(p.peak, n)
	if err != nil || n > 2 || n < 0 {
		return errors.Join(ErrLeanProcessLimit, err, p.stop())
	}
	return nil
}
func (p *ToolProxy) loogle(ctx context.Context, args map[string]any) (json.RawMessage, error) {
	pattern, ok := args["pattern"].(string)
	if !ok || !nonempty(pattern) {
		return nil, ErrInvalid
	}
	limit := 10
	if v, present := args["limit"]; present {
		limit, ok = integerArg(v, 1, 100)
		if !ok {
			return nil, ErrInvalid
		}
	}
	for k := range args {
		if !oneOf(k, "pattern", "limit") {
			return nil, ErrInvalid
		}
	}
	_, runtime, err := p.opts.Screen.Falsifier.Runtime.roots()
	if err != nil {
		return nil, err
	}
	hits, err := LoogleLocal(ctx, p.opts.TrustDir, filepath.Join(runtime, "verification/lean"), pattern, limit)
	if err != nil {
		return nil, err
	}
	return novelty.Canonical(hits)
}

func (p *ToolProxy) mathlibSemantic(ctx context.Context, args map[string]any) (json.RawMessage, error) {
	query, ok := args["query"].(string)
	if !ok || !nonempty(strings.TrimSpace(query)) || len(query) > semanticQueryMaxBytes {
		return nil, ErrInvalid
	}
	limit := semanticDefaultLimit
	if v, present := args["limit"]; present {
		limit, ok = integerArg(v, 1, 50)
		if !ok {
			return nil, ErrInvalid
		}
	}
	hybrid := true
	if v, present := args["hybrid"]; present {
		hybrid, ok = v.(bool)
		if !ok {
			return nil, ErrInvalid
		}
	}
	for k := range args {
		if !oneOf(k, "query", "limit", "hybrid") {
			return nil, ErrInvalid
		}
	}
	runtime := p.opts.Screen.Falsifier.Runtime
	_, runtimeRoot, err := runtime.roots()
	if err != nil {
		return nil, err
	}
	hits, err := QuerySemanticMathlib(ctx, runtime, p.opts.TrustDir, filepath.Join(runtimeRoot, "verification/lean"), query, limit, hybrid)
	if err != nil {
		return nil, err
	}
	if err = validateSemanticHits(hits); err != nil {
		return nil, err
	}
	return novelty.Canonical(hits)
}

// A live session is reusable only for the entire unchanged frozen inventory.
func (g helperGate) needsScreen(target string, manifest map[string]string) bool {
	rel, err := g.opts.solution()
	if err != nil {
		return true
	}
	stage, err := openStage(g.opts.RunRoot, false)
	if err != nil {
		return true
	}
	defer stage.Close()
	root, err := stage.subdir(rel, false)
	if err != nil {
		return true
	}
	pins := solutionPins{files: generationFiles{}}
	defer pins.close()
	return pins.collect(root, "Solution/") != nil || pins.files[target] == nil || !maps.Equal(manifest, pins.files.manifest()) || pins.verify() != nil
}

// Dispatch holds the session mutex through screening, switching and the entire
// RPC. No second file can be opened while a prior request holds a refcount.
func (p *ToolProxy) Dispatch(ctx context.Context, req ToolRequest) (json.RawMessage, error) {
	if !LeanToolAllowed(p.opts.Role, req.Tool) && !(validRole(p.opts.Role) && oneOf(req.Tool, "loogle-local", "mathlib-semantic")) {
		return nil, ErrToolNotAllowed
	}
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.closed {
		return nil, net.ErrClosed
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if req.Tool == "loogle-local" {
		return p.loogle(ctx, req.Arguments)
	}
	if req.Tool == "mathlib-semantic" {
		return p.mathlibSemantic(ctx, req.Arguments)
	}
	target, args, err := leanArguments(req)
	if err != nil {
		return nil, err
	}
	if err = p.branch.Verify(); err != nil {
		return nil, errors.Join(err, p.stop())
	}
	if p.session != nil && p.gate.needsScreen(target, p.manifest) {
		if err = p.stop(); err != nil {
			return nil, err
		}
	}
	gate := p.gate
	gate.beforeSearch = p.stop
	frozen, err := gate.screen(ctx, target)
	if err = errors.Join(err, p.branch.Verify()); err != nil {
		return nil, errors.Join(err, p.stop())
	}
	manifest := generationFiles(frozen.Files).manifest()
	// didClose acknowledgement is not a waitpid barrier. Even with a single
	// open file the old Lean worker can still be exiting while the next one
	// starts. Reap the old namespace on a file switch or snapshot change.
	if p.target != target || !maps.Equal(manifest, p.manifest) {
		if err = p.stop(); err != nil {
			return nil, err
		}
		p.session, err = p.launch(ctx, p.opts, frozen, target)
		if err != nil {
			return nil, err
		}
		p.manifest, p.target = manifest, target
	}
	if err = p.guard(); err != nil {
		return nil, err
	}
	response, err := p.session.call(ctx, req.Tool, args)
	if guard := p.guard(); guard != nil {
		return nil, guard
	}
	if err = errors.Join(err, p.branch.Verify()); err != nil {
		return nil, errors.Join(err, p.stop())
	}
	return response, nil
}

// Listen pins the controller-private socket parent through bind and harvest.
// One newline-delimited ToolRequest per connection; raw MCP is never exposed.
type ToolSocket struct {
	proxy    *ToolProxy
	dir      *PinnedDir
	listener *net.UnixListener
	info     os.FileInfo
}

const socketName = "ar-tools.sock"

func (p *ToolProxy) Listen(parent string) (*ToolSocket, error) {
	d, err := PinDir(parent)
	if err != nil {
		return nil, err
	}
	st, err := d.dir.Stat()
	if err != nil || st.Mode().Perm()&0077 != 0 {
		d.Close()
		return nil, ErrUnsafePath
	}
	path := fmt.Sprintf("/proc/self/fd/%d/%s", d.dir.Fd(), socketName)
	ln, err := net.ListenUnix("unix", &net.UnixAddr{Name: path, Net: "unix"})
	if err != nil {
		d.Close()
		return nil, err
	}
	ln.SetUnlinkOnClose(false)
	s := &ToolSocket{proxy: p, dir: d, listener: ln}
	s.info, err = d.root.Lstat(socketName)
	if err != nil || s.verify() != nil || d.root.Chmod(socketName, 0600) != nil {
		ln.Close()
		d.Close()
		return nil, ErrUnsafePath
	}
	return s, nil
}
func (s *ToolSocket) Path() string { return filepath.Join(s.dir.path, socketName) }
func (s *ToolSocket) verify() error {
	if err := s.dir.Verify(); err != nil {
		return err
	}
	st, err := s.dir.root.Lstat(socketName)
	if err != nil || !owned(st) || st.Mode()&os.ModeSocket == 0 || st.Sys().(*syscall.Stat_t).Nlink != 1 || !os.SameFile(st, s.info) {
		return ErrUnsafePath
	}
	return nil
}
func (s *ToolSocket) Close() error {
	s.listener.Close()
	err := s.verify()
	if err == nil {
		err = s.dir.root.Remove(socketName)
	}
	return errors.Join(err, s.proxy.Close(), s.dir.Close())
}
func (s *ToolSocket) handle(ctx context.Context, c *net.UnixConn) {
	defer c.Close()
	stop := context.AfterFunc(ctx, func() { c.Close() })
	defer stop()
	c.SetReadDeadline(time.Now().Add(5 * time.Second))
	line, err := bufio.NewReaderSize(c, 64<<10).ReadSlice('\n')
	var req ToolRequest
	var result json.RawMessage
	code := "invalid_tool_request"
	if err == nil && novelty.Decode(line, &req) == nil && s.verify() == nil {
		result, err = s.proxy.Dispatch(ctx, req)
		switch {
		case err == nil:
			code = ""
		case errors.Is(err, ErrToolNotAllowed):
			code = ErrToolNotAllowed.Error()
		case errors.Is(err, ErrHelperFalsified):
			code = ErrHelperFalsified.Error()
		case errors.Is(err, ErrLeanProcessLimit):
			code = ErrLeanProcessLimit.Error()
		default:
			code = "tool_rejected"
		}
	}
	c.SetWriteDeadline(time.Now().Add(5 * time.Second))
	_ = json.NewEncoder(c).Encode(struct {
		Result json.RawMessage `json:"result"`
		Error  string          `json:"error"`
	}{result, code})
}
func (s *ToolSocket) Serve(ctx context.Context) error {
	stop := context.AfterFunc(ctx, func() { s.listener.Close() })
	defer stop()
	for {
		c, err := s.listener.AcceptUnix()
		if err != nil {
			if ctx.Err() != nil {
				return ctx.Err()
			}
			return err
		}
		s.handle(ctx, c)
	}
}
