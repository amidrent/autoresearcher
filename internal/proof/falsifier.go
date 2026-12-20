package proof

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/tracks"
)

const (
	maxSolverTime = 15 * time.Second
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
	Runtime ToolRuntime
	Timeout time.Duration
}

func solverArgs(site, translator, checker string) []string {
	return append(domainArgs(), "--ro-bind-fd", site, "/opt/venv-site", "--ro-bind-fd", translator, "/opt/lean_to_falsify.py", "--ro-bind-fd", checker, "/opt/sublemma_falsifier.py",
		"--setenv", "PYTHONPATH", "/opt/venv-site", "--chdir", "/opt", "--", "/usr/bin/prlimit", "--cpu=15:15", "--as=2147483648:2147483648", "--", "/usr/bin/python3", "-B", "-s", "/opt/sublemma_falsifier.py")
}
func (f Falsifier) invoke(ctx context.Context, input []byte) ([]byte, error) {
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
	return runDomain(ctx, &binds, solverArgs(s, t, c), input)
}

type solverResult struct {
	Verdict                 string            `json:"verdict"`
	SolverBackend           string            `json:"solver_backend"`
	IRSHA256                string            `json:"ir_sha256"`
	Witness                 map[string]string `json:"witness"`
	WitnessReplayed         bool              `json:"witness_replayed"`
	EvaluatedFeasiblePoints int               `json:"evaluated_feasible_points"`
}

var rationalValue = regexp.MustCompile(`^-?[0-9]{1,256}(/[1-9][0-9]{0,255}|\.[0-9]{1,256})?$`)

func witnessTyped(ir SubLemmaIR, w map[string]string) bool {
	if len(w) != len(ir.Variables) {
		return false
	}
	for _, v := range ir.Variables {
		raw := w[v.Name]
		if !rationalValue.MatchString(raw) {
			return false
		}
		x, ok := new(big.Rat).SetString(raw)
		if !ok || v.Sort != "Real" && !x.IsInt() || v.Sort == "Nat" && x.Sign() < 0 {
			return false
		}
	}
	return true
}

// Only the trusted Fraction/interval replay in the pinned checker may assert
// WitnessReplayed. No caller-controlled identity, timestamp or sandbox flag is
// accepted from the child. A translator disagreement can never prune a branch.
func (r *solverResult) reconcile(s SubLemmaCheckSpec, ir SubLemmaIR, translation error) error {
	if errors.Is(translation, ErrUnsupportedStatement) {
		*r = solverResult{Verdict: "inconclusive_unsupported"}
		return nil
	}
	if translation != nil || r.IRSHA256 != ir.SHA256() || r.Verdict == "inconclusive_translation_mismatch" {
		*r = solverResult{Verdict: "inconclusive_translation_mismatch", IRSHA256: ir.SHA256()}
		return nil
	}
	expected := map[string]string{"auto": "z3", "smt2_structured": "z3", "sympy": "sympy", "finite_grid": "finite_grid"}[s.Kind]
	if r.SolverBackend != expected || r.EvaluatedFeasiblePoints < 0 || r.Verdict != "falsified" && (r.WitnessReplayed || len(r.Witness) != 0) {
		return ErrInvalid
	}
	if expected == "finite_grid" && r.EvaluatedFeasiblePoints == 0 && oneOf(r.Verdict, "falsified", "survived") {
		r.Verdict = "inconclusive_empty_domain"
		r.Witness = nil
		r.WitnessReplayed = false
	}
	if r.Verdict == "falsified" && (!r.WitnessReplayed || !witnessTyped(ir, r.Witness)) {
		r.Verdict = "inconclusive_unreplayed"
		r.Witness = nil
		r.WitnessReplayed = false
	}
	return nil
}

// Check is side-effect free with respect to the run. The caller logs the result
// before formalization; the standalone CLI writes it only to stdout.
func (f Falsifier) Check(ctx context.Context, branchID string, s SubLemmaCheckSpec) (SubLemmaScreenRecord, error) {
	return f.check(ctx, branchID, s, f.invoke)
}
func (f Falsifier) check(ctx context.Context, branchID string, s SubLemmaCheckSpec, invoke func(context.Context, []byte) ([]byte, error)) (SubLemmaScreenRecord, error) {
	start := time.Now()
	var record SubLemmaScreenRecord
	if f.Timeout == 0 {
		f.Timeout = maxSolverTime
	}
	if f.Timeout < 0 || f.Timeout > maxSolverTime || !branchPattern.MatchString(branchID) || s.Validate() != nil {
		return record, ErrInvalid
	}
	bounded, cancel := context.WithTimeout(ctx, f.Timeout)
	defer cancel()
	input, err := novelty.Canonical(s)
	if err != nil || len(input) > toolLimit {
		return record, ErrInvalid
	}
	ir, translation := TranslateSubLemma(s)
	// W1-R1-12: no legacy solver can authorize v2 before kernel replay.
	if ir.SchemaVersion == SubLemmaIRSchemaV2 {
		record = SubLemmaScreenRecord{SchemaVersion: SubLemmaScreenSchema, StatementRef: s.StatementRef,
			BranchID: branchID, Verdict: "inconclusive_unsupported", IRSHA256: ir.SHA256(),
			ElapsedMS: time.Since(start).Milliseconds(), TimestampUTC: time.Now().UTC().Format(time.RFC3339Nano)}
		return record, record.Validate()
	}
	raw, err := invoke(bounded, input)
	var exit *domainExit
	enforced := err == nil || errors.As(err, &exit)
	if ctx.Err() != nil && !(enforced && errors.Is(ctx.Err(), context.DeadlineExceeded)) {
		return record, ctx.Err()
	}
	var result solverResult
	switch {
	case exit != nil && exit.resourceLimit():
		result.Verdict = "inconclusive_timeout"
	case err != nil && !errors.Is(err, context.DeadlineExceeded):
		return record, err
	case errors.Is(err, context.DeadlineExceeded) || bounded.Err() != nil:
		result.Verdict = "inconclusive_timeout"
	case len(raw) > toolLimit || novelty.Decode(raw, &result) != nil:
		return record, ErrInvalid
	default:
		if err = result.reconcile(s, ir, translation); err != nil {
			return record, err
		}
	}
	record = SubLemmaScreenRecord{SchemaVersion: SubLemmaScreenSchema, StatementRef: s.StatementRef, BranchID: branchID, Verdict: result.Verdict,
		SolverBackend: result.SolverBackend, SandboxEnforced: enforced, IRSHA256: result.IRSHA256, Witness: result.Witness, WitnessReplayed: result.WitnessReplayed,
		EvaluatedFeasiblePoints: result.EvaluatedFeasiblePoints, ElapsedMS: time.Since(start).Milliseconds(), TimestampUTC: time.Now().UTC().Format(time.RFC3339Nano)}
	if err = record.Validate(); err != nil {
		return SubLemmaScreenRecord{}, err
	}
	return record, nil
}
