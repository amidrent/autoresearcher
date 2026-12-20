package proof

import (
	"bytes"
	"context"
	"encoding/json"
	"encoding/json/jsontext"
	"errors"
	"fmt"
	"io"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/tracks"
	"autoresearcher/internal/v6/verifier"
)

const (
	maxSolverTime = 30 * time.Second
	toolLimit     = 1 << 20
)

// ToolRuntime is provisioned by the controller, never part of a worker request.
// A worktree may use the pinned dependencies of a separate trusted checkout.
// RunnerDir, when set, is the trust-init installation of the LSP launcher.
type ToolRuntime struct {
	RepoRoot    string
	RuntimeRoot string
	RunnerDir   string
}

func (r ToolRuntime) roots() (repo, runtime string, err error) {
	repo, err = tracks.FindRepoRoot(r.RepoRoot)
	if err != nil {
		return "", "", err
	}
	if r.RuntimeRoot == "" {
		return repo, repo, nil
	}
	runtime, err = tracks.FindRepoRoot(r.RuntimeRoot)
	if err != nil || runtime != r.RuntimeRoot {
		return "", "", ErrUnsafePath
	}
	return repo, runtime, nil
}

func pinSite(runtime string) (*PinnedDir, error) {
	lib, err := pinDir(filepath.Join(runtime, ".venv/lib"), false, true)
	if err != nil {
		return nil, err
	}
	defer lib.Close()
	entries, err := lib.dir.ReadDir(-1)
	if err != nil {
		return nil, err
	}
	var site string
	for _, entry := range entries {
		path := filepath.Join(lib.path, entry.Name(), "site-packages")
		if !runtimePrefix.MatchString(path) {
			continue
		}
		if site != "" || !entry.IsDir() {
			return nil, ErrUnsafePath
		}
		site = path
	}
	if site == "" || lib.Verify() != nil {
		return nil, errors.New("expected one trusted .venv site-packages")
	}
	return PinRuntimeRoot(site, site)
}

// File descriptors 0..2 are stdio and 3 is bubblewrap's private status pipe.
// Bind descriptors, not worker-controlled names, across the exec boundary.
type domainBinds struct {
	files  []*os.File
	checks []func() error
	owned  []*PinnedDir
}

func (b *domainBinds) add(f *os.File, check func() error) string {
	b.files = append(b.files, f)
	b.checks = append(b.checks, check)
	return strconv.Itoa(3 + len(b.files))
}
func (b *domainBinds) directory(d *PinnedDir) (string, error) {
	f, err := d.BindFile()
	if err != nil {
		return "", err
	}
	return b.add(f, d.Verify), nil
}
func (b *domainBinds) file(d *PinnedDir, name string) (string, error) {
	f, err := d.openRegular(name, os.O_RDONLY, 0)
	if err != nil {
		return "", err
	}
	st, err := f.Stat()
	if err != nil {
		f.Close()
		return "", err
	}
	ctime := st.Sys().(*syscall.Stat_t).Ctim
	return b.add(f, func() error {
		now, err := f.Stat()
		if err != nil || now.Sys().(*syscall.Stat_t).Ctim != ctime {
			return ErrUnsafePath
		}
		return d.checkFile(f, name)
	}), nil
}
func (b *domainBinds) verify() error {
	for _, check := range b.checks {
		if err := check(); err != nil {
			return err
		}
	}
	return nil
}
func (b *domainBinds) close() {
	for _, f := range b.files {
		f.Close()
	}
	for _, d := range b.owned {
		d.Close()
	}
}

func domainArgs() []string {
	args := []string{"--unshare-net", "--unshare-pid", "--die-with-parent", "--unshare-ipc", "--unshare-uts", "--new-session", "--json-status-fd", "3", "--tmpfs", "/", "--ro-bind", "/usr", "/usr"}
	for _, path := range []string{"/bin", "/lib", "/lib64"} {
		if dest, err := os.Readlink(path); err == nil {
			args = append(args, "--symlink", dest, path)
		} else if st, err := os.Stat(path); err == nil && st.IsDir() {
			args = append(args, "--ro-bind", path, path)
		}
	}
	return append(args, "--ro-bind-try", "/etc/ld.so.cache", "/etc/ld.so.cache", "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--clearenv", "--setenv", "LANG", "C.UTF-8", "--setenv", "HOME", "/tmp", "--setenv", "PATH", "/usr/bin:/bin")
}

// Kill the PID-namespace init, not just the outer monitor: the monitor must
// waitpid init (including setsid descendants) before a Lean lease is returned.
type domainProcess struct {
	cmd        *exec.Cmd
	child      atomic.Pointer[os.Process]
	ready      chan struct{}
	statusDone chan error
	confirmed  bool // published by closing ready, even if the child already exited
	exitCode   *int
}

func (p *domainProcess) kill() error {
	// Do not race the initial PID receipt: killing the monitor between fork
	// and publication of child-pid would lose the namespace waitpid barrier.
	<-p.ready
	if child := p.child.Load(); child != nil {
		if err := child.Kill(); err == nil || errors.Is(err, os.ErrProcessDone) {
			return nil
		}
	}
	if p.confirmed {
		// A short-lived namespace may have already exited.
		return os.ErrProcessDone
	}
	return p.cmd.Process.Kill()
}
func (p *domainProcess) readStatus(r *os.File) error {
	defer r.Close()
	decoder := json.NewDecoder(io.LimitReader(r, 4096))
	var start struct {
		PID   int    `json:"child-pid"`
		PIDNS uint64 `json:"pid-namespace"`
		NetNS uint64 `json:"net-namespace"`
	}
	if decoder.Decode(&start) != nil || start.PID <= 1 || start.PIDNS == 0 || start.NetNS == 0 {
		close(p.ready)
		return errors.New("missing bwrap PID/network namespace receipt")
	}
	// Linux os.FindProcess retains a pidfd. Check parentage before publishing
	// the kill handle; a short-lived child may already have been reaped.
	child, err := os.FindProcess(start.PID)
	if err == nil {
		status, readErr := os.ReadFile(fmt.Sprintf("/proc/%d/status", start.PID))
		if readErr == nil && bytes.Contains(status, fmt.Appendf(nil, "\nPPid:\t%d\n", p.cmd.Process.Pid)) {
			p.child.Store(child)
		} else {
			child.Release()
		}
	}
	p.confirmed = true
	close(p.ready)
	var exit struct {
		Code *int `json:"exit-code"`
	}
	if decoder.Decode(&exit) != nil || exit.Code == nil {
		return errors.New("missing bwrap exit receipt")
	}
	p.exitCode = exit.Code
	return nil
}
func startDomain(cmd *exec.Cmd, b *domainBinds) (*domainProcess, error) {
	if err := b.verify(); err != nil {
		return nil, err
	}
	r, w, err := os.Pipe()
	if err != nil {
		return nil, err
	}
	defer w.Close()
	p := &domainProcess{cmd: cmd, ready: make(chan struct{}), statusDone: make(chan error, 1)}
	cmd.Env = []string{"PATH=/usr/bin:/bin", "LANG=C.UTF-8"}
	cmd.ExtraFiles = append([]*os.File{w}, b.files...)
	cmd.SysProcAttr = &syscall.SysProcAttr{Pdeathsig: syscall.SIGKILL}
	cmd.Cancel = p.kill
	// No WaitDelay fallback SIGKILL of the monitor: it must reap PID 1.
	if err = cmd.Start(); err != nil {
		r.Close()
		return nil, err
	}
	go func() { p.statusDone <- p.readStatus(r) }()
	return p, nil
}
func (p *domainProcess) wait() error {
	err := p.cmd.Wait()
	status := <-p.statusDone
	if child := p.child.Load(); child != nil {
		child.Release()
	}
	return errors.Join(err, status)
}

// Both streams share one quota. Never feed truncated JSON to the controller.
type toolOutput struct {
	mu        sync.Mutex
	remaining int
	cancel    context.CancelFunc
	stdout    bytes.Buffer
	overflow  bool
}
type outputStream struct {
	out    *toolOutput
	stdout bool
}

func (w outputStream) Write(data []byte) (int, error) {
	o := w.out
	o.mu.Lock()
	defer o.mu.Unlock()
	if len(data) > o.remaining {
		o.overflow = true
		o.cancel()
		return len(data), nil
	}
	o.remaining -= len(data)
	if w.stdout {
		return o.stdout.Write(data)
	}
	return len(data), nil
}

// Only a confirmed namespace can produce a domainExit. A nonzero exit must
// match the monitor's receipt, never just an error string or a launch failure.
type domainExit struct {
	code  int
	cause error
}

func (e *domainExit) Error() string { return "Domain B execution: " + e.cause.Error() }
func (e *domainExit) Unwrap() error { return e.cause }

func (e *domainExit) resourceLimit() bool {
	switch syscall.Signal(e.code - 128) {
	case syscall.SIGXCPU, syscall.SIGABRT, syscall.SIGKILL:
		return true
	}
	return false
}

func (p *domainProcess) outcome(ctx context.Context, waitErr error) error {
	if ctx.Err() != nil {
		if p.confirmed && errors.Is(ctx.Err(), context.DeadlineExceeded) {
			return &domainExit{-1, ctx.Err()}
		}
		return ctx.Err()
	}
	if waitErr != nil {
		var exit *exec.ExitError
		if p.confirmed && p.exitCode != nil && errors.As(waitErr, &exit) && exit.ExitCode() == *p.exitCode {
			return &domainExit{*p.exitCode, waitErr}
		}
		return fmt.Errorf("Domain B execution: %w", waitErr)
	}
	return nil
}

func runDomain(ctx context.Context, b *domainBinds, args []string, input []byte) ([]byte, error) {
	run, cancel := context.WithCancel(ctx)
	defer cancel()
	out := &toolOutput{remaining: toolLimit, cancel: cancel}
	cmd := exec.CommandContext(run, "/usr/bin/bwrap", args...)
	cmd.Stdin = bytes.NewReader(input)
	cmd.Stdout = outputStream{out, true}
	cmd.Stderr = outputStream{out, false}
	proc, err := startDomain(cmd, b)
	if err != nil {
		return nil, err
	}
	err = proc.wait()
	if verifyErr := b.verify(); verifyErr != nil {
		return nil, verifyErr
	}
	if out.overflow {
		return nil, errors.New("Domain B output exceeds 1 MiB")
	}
	return out.stdout.Bytes(), proc.outcome(ctx, err)
}

// Falsifier has no unsandboxed fallback or caller-controlled executable.
type Falsifier struct {
	Runtime   ToolRuntime
	Timeout   time.Duration
	Budget    *Budget
	Authority Authority
}

func solverArgs(site, translator, checker string) []string {
	return append(domainArgs(), "--ro-bind-fd", site, "/opt/venv-site", "--ro-bind-fd", translator, "/opt/lean_to_falsify.py", "--ro-bind-fd", checker, "/opt/sublemma_falsifier.py",
		"--setenv", "PYTHONPATH", "/opt/venv-site", "--setenv", "OPENBLAS_NUM_THREADS", "1", "--setenv", "OMP_NUM_THREADS", "1", "--chdir", "/opt", "--", "/usr/bin/prlimit", "--cpu=6:6", "--as=2147483648:2147483648", "--", "/usr/bin/python3", "-B", "-s", "/opt/sublemma_falsifier.py")
}
func (f Falsifier) invoke(ctx context.Context, input []byte) ([]byte, error) {
	return f.python(ctx, input, "")
}
func (f Falsifier) python(ctx context.Context, input []byte, numericIR string) ([]byte, error) {
	repo, runtime, err := f.Runtime.roots()
	if err != nil {
		return nil, err
	}
	d, err := pinDir(filepath.Join(repo, "engine/v6"), false, true)
	if err != nil {
		return nil, err
	}
	defer d.Close()
	site, err := pinSite(runtime)
	if err != nil {
		return nil, err
	}
	defer site.Close()
	var binds domainBinds
	defer binds.close()
	s, err := binds.directory(site)
	if err != nil {
		return nil, err
	}
	t, err := binds.file(d, "lean_to_falsify.py")
	if err != nil {
		return nil, err
	}
	c, err := binds.file(d, "sublemma_falsifier.py")
	if err != nil {
		return nil, err
	}
	args := solverArgs(s, t, c)
	if numericIR != "" {
		scripts, err := pinDir(filepath.Join(repo, "scripts"), false, true)
		if err != nil {
			return nil, err
		}
		defer scripts.Close()
		fd, err := binds.file(scripts, "ar-falsify-num.py")
		if err != nil {
			return nil, err
		}
		i := len(domainArgs())
		args = append(append(args[:i:i], "--ro-bind-fd", fd, "/opt/ar-falsify-num.py"), args[i:]...)
		args[len(args)-1] = "/opt/ar-falsify-num.py"
		args = append(args, numericIR)
	}
	return runDomain(ctx, &binds, args, input)
}

type solverResult struct {
	notExecuted             bool
	Infeasible              bool               `json:"infeasible_hypotheses,omitzero"`
	Diagnostic              *numericDiagnostic `json:"diagnostic,omitzero"`
	Verdict                 string             `json:"verdict"`
	SolverBackend           string             `json:"solver_backend"`
	IRSHA256                string             `json:"ir_sha256"`
	Witness                 map[string]string  `json:"witness"`
	WitnessReplayed         bool               `json:"witness_replayed"`
	EvaluatedFeasiblePoints int                `json:"evaluated_feasible_points"`
}

type numericDiagnostic struct {
	DefectClass string            `json:"defect_class"`
	Margin      float64           `json:"normalized_margin"`
	Residual    float64           `json:"normalized_hypothesis_residual"`
	Scale       float64           `json:"point_scale"`
	Point       map[string]string `json:"candidate_point"`
}

type FalsifyDiagnostics struct {
	Screen   SubLemmaScreenRecord `json:"screen"`
	Warnings []FalsifyWarning     `json:"warnings"`
	Replay   *KernelReplayReceipt `json:"kernel_replay_receipt,omitzero"`
}

func parsePlausible(out string, runErr error, ir SubLemmaIR) solverResult {
	r := solverResult{Verdict: "inconclusive_error", SolverBackend: "plausible", IRSHA256: ir.SHA256()}
	if _, body, ok := strings.Cut(out, "Found a counter-example!"); ok {
		lines, _, end := strings.Cut(body, "-------------------")
		if !end {
			return r
		}
		w := map[string]string{}
		for line := range strings.SplitSeq(lines, "\n") {
			k, v, ok := strings.Cut(line, ":=")
			if ok {
				w[strings.TrimSpace(k)] = strings.TrimSpace(v)
			}
		}
		r.Verdict = "inconclusive_unreplayed"
		if witnessTypedV2(ir, w) {
			r.Verdict = "falsified"
			r.Witness = w
			r.WitnessReplayed = true
		}
	} else if runErr == nil || strings.Contains(out, "Unable to find a counter-example") {
		r.Verdict = "inconclusive_unknown"
	}
	return r
}
func (f Falsifier) plausible(ctx context.Context, s SubLemmaCheckSpec, ir SubLemmaIR) (solverResult, error) {
	bad := solverResult{notExecuted: true, Verdict: "inconclusive_error", SolverBackend: "plausible", IRSHA256: ir.SHA256()}
	if sorry, forbidden := verifier.ScanStaticForbidden(s.LeanStatement); !ir.IsDiscrete() || sorry != 0 || len(forbidden) != 0 {
		return bad, nil
	}
	if f.Budget != nil {
		lease, err := f.Budget.AcquireBatch(ctx)
		if err != nil {
			return bad, err
		}
		defer lease.Close()
	}
	lr, err := loadLeanRuntime(f.Runtime)
	if err != nil {
		return bad, nil
	}
	defer lr.close()
	if data, err := lr.lake.ReadFile("packages/plausible/"+buildPath+"/Plausible.olean", maxArtifact); err != nil || len(data) == 0 {
		return bad, nil
	}
	dir, err := os.MkdirTemp("", "ar-plausible-")
	if err != nil {
		return bad, err
	}
	defer os.RemoveAll(dir)
	d, err := PinDir(dir)
	if err != nil {
		return bad, err
	}
	defer d.Close()
	source := "import Plausible\nimport Mathlib.Data.Nat.Notation\nimport Mathlib.Data.Int.Notation\n\nexample : " + s.LeanStatement + " := by\n  plausible\n"
	if err = d.WriteAtomic("Search.lean", []byte(source)); err != nil {
		return bad, err
	}
	var b domainBinds
	defer b.close()
	args, err := (&lakeStage{project: d}).args(lr, &b)
	if err != nil {
		return bad, err
	}
	// Limit mimalloc's virtual arena reservation; the default is 1 GiB per worker.
	args = append(args, "--setenv", "LEAN_IMPORT_WORKERS", "1", "--setenv", "LEAN_MAIN_USE_THREAD", "0", "--setenv", "MIMALLOC_ARENA_RESERVE", "65536", "--setenv", "MIMALLOC_ARENA_EAGER_COMMIT", "0", "--", "/usr/bin/prlimit", "--cpu=6:6", "--as=4294967296:4294967296", "--", "/opt/lean/bin/lean", "-M", "3072", "-j", "1", "Search.lean")
	out, err := runDomain(ctx, &b, args, nil)
	var exit *domainExit
	if err != nil && (!errors.As(err, &exit) || exit.resourceLimit()) {
		return bad, err
	}
	return parsePlausible(string(out), err, ir), nil
}

// A Python 'falsified' result only means that the Fraction pre-filter passed.
// It cannot set any authority bit on the public screen.
func decodeCandidate(raw []byte, backend string, ir SubLemmaIR) (solverResult, error) {
	var r solverResult
	canonical := jsontext.Value(raw)
	if len(raw) > toolLimit || canonical.Canonicalize() != nil || novelty.Decode(canonical, &r) != nil {
		return r, ErrInvalid
	}
	if r.IRSHA256 != ir.SHA256() || r.Verdict == "inconclusive_translation_mismatch" {
		return solverResult{Verdict: "inconclusive_translation_mismatch"}, nil
	}
	if r.SolverBackend != backend || r.EvaluatedFeasiblePoints < 0 || r.Verdict != "falsified" && (r.WitnessReplayed || len(r.Witness) != 0) {
		return r, ErrInvalid
	}
	empty := r.Verdict == "inconclusive_empty_domain"
	if r.Infeasible != (empty && oneOf(backend, "z3", "sympy")) || (r.Diagnostic != nil) != (backend == "numeric" && oneOf(r.Verdict, "falsified", "inconclusive_unreplayed", "inconclusive_empty_domain")) || r.Diagnostic != nil && (empty != (r.Diagnostic.DefectClass == "infeasible_hypotheses") || empty != (r.EvaluatedFeasiblePoints == 0)) {
		return r, ErrInvalid
	}
	if backend == "finite_grid" && r.EvaluatedFeasiblePoints == 0 && oneOf(r.Verdict, "falsified", "survived") {
		r.Verdict = "inconclusive_empty_domain"
	}
	if r.Verdict == "falsified" && (!r.WitnessReplayed || !witnessTypedV2(ir, r.Witness)) {
		r.Verdict = "inconclusive_unreplayed"
	}
	return r, nil
}
func (r solverResult) warnings(s SubLemmaScreenRecord) ([]FalsifyWarning, error) {
	if s.Verdict == "falsified" || !r.Infeasible && r.Diagnostic == nil {
		return nil, nil
	}
	w := FalsifyWarning{SchemaVersion: FalsifyWarningSchema, StatementRef: s.StatementRef, BranchID: s.BranchID, SolverBackend: s.SolverBackend, IRSHA256: s.IRSHA256, TimestampUTC: s.TimestampUTC, PointScale: 1, DefectClass: "infeasible_hypotheses", EvidenceKind: "exact_unsat", Detail: "hypotheses unsatisfiable"}
	if d := r.Diagnostic; d != nil {
		w.DefectClass, w.NormalizedMargin, w.NormalizedHypothesisResidual, w.PointScale, w.CandidatePoint = d.DefectClass, d.Margin, d.Residual, d.Scale, d.Point
		w.EvidenceKind = "numerical_violation"
		if d.DefectClass == "infeasible_hypotheses" {
			w.EvidenceKind = "numerical_phase1"
		}
		w.Detail = "numerical evidence only; not a kernel refutation"
	}
	w.WarningID = w.id()
	return []FalsifyWarning{w}, w.Validate()
}

type cascade struct {
	now    func() time.Time
	search func(context.Context, string, SubLemmaCheckSpec, SubLemmaIR, []byte) (solverResult, error)
	replay func(context.Context, SubLemmaCheckSpec, SubLemmaIR, map[string]string) (*KernelReplayReceipt, error)
}

func stages(kind string, ir SubLemmaIR) []string {
	if kind == "auto" {
		if ir.IsDiscrete() {
			return []string{"plausible", "z3", "numeric"}
		}
		return []string{"z3", "numeric"}
	}
	if kind == "smt2_structured" {
		kind = "z3"
	}
	return []string{kind}
}
func (f Falsifier) Check(ctx context.Context, branch string, s SubLemmaCheckSpec) (SubLemmaScreenRecord, error) {
	d, err := f.CheckDiagnostics(ctx, branch, s)
	return d.Screen, err
}
func (f Falsifier) CheckDiagnostics(ctx context.Context, branch string, s SubLemmaCheckSpec) (FalsifyDiagnostics, error) {
	return f.run(ctx, branch, s, cascade{time.Now, f.search, f.replay})
}
func (f Falsifier) search(ctx context.Context, b string, s SubLemmaCheckSpec, ir SubLemmaIR, input []byte) (solverResult, error) {
	if b == "plausible" {
		return f.plausible(ctx, s, ir)
	}
	hash := ""
	if b == "numeric" {
		hash = ir.SHA256()
	}
	raw, err := f.python(ctx, input, hash)
	if err != nil {
		return solverResult{}, err
	}
	return decodeCandidate(raw, b, ir)
}

// The scalar override parser cannot express dimensions. For a v2 grid only,
// bind each axis directly to the ordered IR variable (no formula overrides).
func translateScreen(s SubLemmaCheckSpec) (SubLemmaIR, error) {
	ir, err := TranslateSubLemma(s)
	if ir.SchemaVersion == SubLemmaIRSchemaV2 && s.Kind == "finite_grid" && len(s.Variables) == len(ir.Variables) && len(s.Assumptions) == 0 && s.Conclusion == "" && s.SMT2Conclusion == "" {
		for i, v := range ir.Variables {
			if s.Variables[i].Name != v.Name || s.Variables[i].Sort != v.Sort {
				return ir, ErrTranslationMismatch
			}
		}
		return ir, nil
	}
	return ir, err
}
func (f Falsifier) run(ctx context.Context, branch string, s SubLemmaCheckSpec, c cascade) (FalsifyDiagnostics, error) {
	var d FalsifyDiagnostics
	start := c.now()
	if f.Timeout == 0 {
		f.Timeout = maxSolverTime
	}
	if f.Timeout < 0 || f.Timeout > maxSolverTime || !branchPattern.MatchString(branch) || s.Validate() != nil {
		return d, ErrInvalid
	}
	deadline := start.Add(f.Timeout)
	searchEnd := start.Add(min(15*time.Second, f.Timeout/2))
	bounded, cancel := context.WithDeadline(ctx, deadline)
	defer cancel()
	input, err := novelty.Canonical(s)
	if err != nil || len(input) > toolLimit {
		return d, ErrInvalid
	}
	ir, translation := translateScreen(s)
	record := SubLemmaScreenRecord{SchemaVersion: SubLemmaScreenSchema, StatementRef: s.StatementRef, BranchID: branch, Verdict: "inconclusive_unsupported"}
	if !errors.Is(translation, ErrUnsupportedStatement) {
		record.IRSHA256 = ir.SHA256()
	}
	var last solverResult
	switch {
	case errors.Is(translation, ErrUnsupportedStatement), s.Kind == "plausible" && translation == nil && !ir.IsDiscrete():
	case translation != nil:
		record.Verdict = "inconclusive_translation_mismatch"
	default:
		last, d.Replay, err = c.route(bounded, searchEnd, deadline, s, ir, input, &record)
	}
	if ctx.Err() != nil {
		return FalsifyDiagnostics{}, ctx.Err()
	}
	if err != nil {
		return FalsifyDiagnostics{}, err
	}
	now := c.now()
	record.TimestampUTC = now.UTC().Format(time.RFC3339Nano)
	record.ElapsedMS = now.Sub(start).Milliseconds()
	if !now.Before(deadline) {
		record.Verdict = "inconclusive_timeout"
		d.Replay = nil
	}
	if d.Replay != nil {
		record.Witness = last.Witness
		record.WitnessReplayed = true
		record.KernelReplaySHA256 = d.Replay.SHA256()
	}
	if err := record.Validate(); err != nil {
		return FalsifyDiagnostics{}, err
	}
	d.Screen = record
	d.Warnings, err = last.warnings(record)
	return d, err
}
func (c cascade) route(ctx context.Context, searchEnd, deadline time.Time, s SubLemmaCheckSpec, ir SubLemmaIR, input []byte, record *SubLemmaScreenRecord) (solverResult, *KernelReplayReceipt, error) {
	var last solverResult
	record.Verdict = "inconclusive_timeout"
	sawCandidate := false
	for _, backend := range stages(s.Kind, ir) {
		now := c.now()
		if !now.Before(searchEnd) || ctx.Err() != nil {
			break
		}
		stageEnd := minTime(now.Add(5*time.Second), searchEnd)
		stage, stop := context.WithDeadline(ctx, stageEnd)
		r, err := c.search(stage, backend, s, ir, input)
		expired := stage.Err() != nil || c.now().After(stageEnd)
		stop()
		var exit *domainExit
		record.SolverBackend = backend
		record.SandboxEnforced = err == nil && !r.notExecuted || errors.As(err, &exit)
		switch {
		case expired || errors.Is(err, context.DeadlineExceeded) || exit != nil && exit.resourceLimit():
			r = solverResult{Verdict: "inconclusive_timeout"}
		case err != nil && exit != nil:
			r = solverResult{Verdict: "inconclusive_error"}
		case err != nil:
			return r, nil, err
		}
		last = r
		record.EvaluatedFeasiblePoints = r.EvaluatedFeasiblePoints
		record.Verdict = r.Verdict
		if ctx.Err() != nil || !c.now().Before(deadline) {
			record.Verdict = "inconclusive_timeout"
			break
		}
		switch r.Verdict {
		case "inconclusive_translation_mismatch", "inconclusive_unsupported":
			record.SolverBackend = ""
			return r, nil, nil
		case "survived", "inconclusive_empty_domain":
			return r, nil, nil
		case "falsified":
			record.Verdict = "inconclusive_unreplayed"
			sawCandidate = ir.IsHardPrunable()
			if sawCandidate && r.WitnessReplayed && r.Witness != nil && witnessTypedV2(ir, r.Witness) {
				receipt, replayErr := c.replay(ctx, s, ir, r.Witness)
				if ctx.Err() != nil || !c.now().Before(deadline) || errors.Is(replayErr, context.DeadlineExceeded) {
					record.Verdict = "inconclusive_timeout"
					return r, nil, nil
				}
				if replayErr == nil && receipt != nil && receipt.Validate() == nil && receipt.StatementRef == s.StatementRef && maps.Equal(receipt.Witness, r.Witness) {
					record.Verdict = "falsified"
					return r, receipt, nil
				}
			}
		case "inconclusive_unreplayed":
			sawCandidate = ir.IsHardPrunable()
		case "inconclusive_timeout", "inconclusive_unknown", "inconclusive_error":
			if sawCandidate && backend == "numeric" {
				record.Verdict = "inconclusive_unreplayed"
			}
		default:
			return r, nil, ErrInvalid
		}
	}
	return last, nil, nil
}
func minTime(a, b time.Time) time.Time {
	if a.Before(b) {
		return a
	}
	return b
}
