package verifier

import (
	"autoresearcher/internal/novelty"
	"bytes"
	"context"
	"crypto/sha256"
	_ "embed"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync/atomic"
	"syscall"
	"time"
)

//go:embed auditor.lean
var auditorSource string

const (
	sandboxBackendBwrap = "bwrap-unshare-net"
	maxLeanSourceBytes  = 32 << 20
	maxOleanBytes       = 128 << 20
	maxToolOutputBytes  = 2 << 20
)

var (
	validTargetDeclRe  = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$`)
	validLeanThreadsRe = regexp.MustCompile(`^[1-9][0-9]{0,2}$`)
	atomicTmpCounter   atomic.Uint64
)

// Options configures a Zero-Drift Mathlib Lean 4 verification run.
type Options struct {
	Clearance        novelty.Config
	Track, ProblemID string
	Snapshot         *novelty.TargetSnapshot
	ChallengePath    string
	SolutionPath     string
	TargetDecl       string
	ChallengeDecl    string
	ReceiptPath      string
	LeanRoot         string
	BwrapPath        string
	Timeout          time.Duration
}

// HelperOptions binds one frozen Vault module to an independently supplied Lean
// stub defining `V6Expected : Prop` (possibly with parameters). Options carries
// the original admitted Challenge and target, NOT the helper as a new target.
// The caller owns publication; no worker path or receipt path is used.
type HelperOptions struct {
	Options              Options
	Slug, Decl           string
	Source, ExpectedType []byte
}

const RefutationChallenge = "-- ar-refutation-challenge\n"

// RefutationOptions never accepts a challenge, clearance, or executable override.
type RefutationOptions struct {
	LeanRoot                    string
	Timeout                     time.Duration
	Slug, Decl, StatementSHA256 string
	ExpectedType, Source        []byte
	MaxCPUSeconds               int
	MaxASBytes                  int64
}

type replayLimits struct {
	cpu int
	as  int64
}
type replayLimitsKey struct{}

var helperSlug = regexp.MustCompile(`^[a-z][a-z0-9_]{0,31}(_[a-f0-9]{8})?$`)

// FileDigest records path, SHA-256 hash, and line count of a Solution Lean file.
type FileDigest struct {
	Path   string `json:"path"`
	SHA256 string `json:"sha256"`
	LOC    int    `json:"loc"`
}

// Receipt is emitted as audit-receipt.json for both verified and rejected runs.
type Receipt struct {
	SchemaVersion      string       `json:"schema_version"`
	Outcome            string       `json:"outcome,omitempty"`
	Status             string       `json:"status"`
	FailureCode        string       `json:"failure_code"`
	FailureDetail      string       `json:"failure_detail,omitempty"`
	ChallengePath      string       `json:"challenge_path"`
	ChallengeSHA256    string       `json:"challenge_sha256"`
	ExpectedTypeSHA256 string       `json:"expected_type_sha256,omitempty"`
	SolutionFiles      []FileDigest `json:"solution_files"`
	LeanVersion        string       `json:"lean_version"`
	TargetDecl         string       `json:"target_decl"`
	ChallengeDecl      string       `json:"challenge_decl,omitempty"`
	ResolvedProofDecl  string       `json:"resolved_proof_decl,omitempty"`
	ResolvedGoalDecl   string       `json:"resolved_goal_decl,omitempty"`
	Axioms             []string     `json:"axioms"`
	SorryCount         int          `json:"sorry_count"`
	ComparatorPass     bool         `json:"comparator_pass"`
	LeancheckerPass    bool         `json:"leanchecker_pass"`
	SandboxEnforced    bool         `json:"sandbox_enforced"`
	SandboxBackend     string       `json:"sandbox_backend,omitempty"`
	ElapsedMS          int64        `json:"elapsed_ms"`
	TimestampUTC       string       `json:"timestamp_utc"`
}

type solutionEntry struct {
	absPath    string
	relPath    string
	moduleName string
	stageRel   string
	content    string
	sha256     string
	loc        int
	info       os.FileInfo
}

type sandboxSpec struct {
	WorkRoot string
	WorkDir  string
	TmpDir   string
	LeanPath string
	Sysroot  string
	ROBind   []string
	RWBind   []string
	StatusFD int
	limits   replayLimits
}

type sandboxFailureError struct {
	detail string
	cause  error
}

func (e *sandboxFailureError) Error() string {
	if e.detail != "" {
		return fmt.Sprintf("bwrap sandbox error: %s", e.detail)
	}
	if e.cause != nil {
		return fmt.Sprintf("bwrap sandbox error: %v", e.cause)
	}
	return "bwrap sandbox error"
}

func (e *sandboxFailureError) Unwrap() error { return e.cause }

func isSandboxError(err error) bool {
	var se *sandboxFailureError
	return errors.As(err, &se)
}

type outputLimitError struct {
	cause error
}

func (e *outputLimitError) Error() string { return "output_limit_exceeded" }
func (e *outputLimitError) Unwrap() error { return e.cause }

func isOutputLimitError(err error) bool {
	var oe *outputLimitError
	return errors.As(err, &oe)
}

type bwrapStatusDoc struct {
	ChildPID *int `json:"child-pid"`
	ExitCode *int `json:"exit-code"`
}

func parseBwrapStatusFD(raw []byte) (hasChildPID bool, hasExitCode bool) {
	dec := json.NewDecoder(bytes.NewReader(raw))
	for {
		var doc bwrapStatusDoc
		if err := dec.Decode(&doc); err != nil {
			break
		}
		if doc.ChildPID != nil && *doc.ChildPID > 0 {
			hasChildPID = true
		}
		if doc.ExitCode != nil {
			hasExitCode = true
		}
	}
	return hasChildPID, hasExitCode
}

func sha256Hex(data []byte) string {
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:])
}

func countLOC(s string) int {
	if s == "" {
		return 0
	}
	return len(strings.Split(strings.TrimRight(s, "\n"), "\n"))
}

func uniqueSorted(items []string) []string {
	seen := make(map[string]bool, len(items))
	var out []string
	for _, it := range items {
		if !seen[it] {
			seen[it] = true
			out = append(out, it)
		}
	}
	sort.Strings(out)
	return out
}

func dedupNonEmpty(items []string) []string {
	seen := make(map[string]bool, len(items))
	var out []string
	for _, it := range items {
		if it == "" {
			continue
		}
		cleaned := filepath.Clean(it)
		if !seen[cleaned] {
			seen[cleaned] = true
			out = append(out, cleaned)
		}
	}
	return out
}

func sanitizeLeanNumThreads(v string) (string, bool) {
	if validLeanThreadsRe.MatchString(v) {
		return v, true
	}
	return "", false
}

// FindLeanRoot locates verification/lean containing lakefile.toml.
func FindLeanRoot(hint string) (string, error) {
	candidates := []string{}
	if hint != "" {
		candidates = append(candidates, hint)
	}
	if wd, err := os.Getwd(); err == nil {
		dir := wd
		for {
			candidates = append(candidates, filepath.Join(dir, "verification", "lean"))
			parent := filepath.Dir(dir)
			if parent == dir {
				break
			}
			dir = parent
		}
	}
	for _, c := range candidates {
		abs, err := filepath.Abs(c)
		if err != nil {
			continue
		}
		if _, err := os.Stat(filepath.Join(abs, "lakefile.toml")); err == nil {
			return abs, nil
		}
	}
	return "", errors.New("could not locate verification/lean/lakefile.toml")
}

func isForbiddenHostBind(p string) bool {
	if p == "" {
		return true
	}
	cleaned := filepath.Clean(p)
	if cleaned == "/" || cleaned == "/home" || cleaned == "/etc" || cleaned == "/root" {
		return true
	}
	if home, err := os.UserHomeDir(); err == nil && home != "" {
		cleanHome := filepath.Clean(home)
		if cleaned == cleanHome {
			return true
		}
		if elan := filepath.Join(cleanHome, ".elan"); cleaned == elan {
			return true
		}
	}
	if elanEnv := os.Getenv("ELAN_HOME"); elanEnv != "" && cleaned == filepath.Clean(elanEnv) {
		return true
	}
	return false
}

func resolveToolchainDirForBin(leanBin string) (string, error) {
	realLean, err := filepath.EvalSymlinks(leanBin)
	if err != nil {
		realLean = leanBin
	}
	realLean, err = filepath.Abs(realLean)
	if err != nil {
		return "", err
	}
	// Typical layout: <toolchainDir>/bin/lean with <toolchainDir>/lib/lean.
	binDir := filepath.Dir(realLean)
	tcDir := filepath.Clean(filepath.Dir(binDir))
	if tcDir == "/usr" || tcDir == "/" {
		return "", nil
	}
	if isForbiddenHostBind(tcDir) {
		return "", fmt.Errorf("refusing to bind broad host directory %q for lean toolchain", tcDir)
	}
	if st, serr := os.Stat(filepath.Join(tcDir, "lib", "lean")); serr == nil && st.IsDir() {
		return tcDir, nil
	}
	return "", fmt.Errorf("resolved lean binary %q is not inside a standalone toolchain subtree (missing %s/lib/lean)", realLean, tcDir)
}

func resolveToolchainBins(leanRoot string) (leanBin, checkerBin, toolchainDir string, err error) {
	elanHome := os.Getenv("ELAN_HOME")
	if elanHome == "" {
		if home, herr := os.UserHomeDir(); herr == nil {
			elanHome = filepath.Join(home, ".elan")
		}
	}
	if tcRaw, terr := os.ReadFile(filepath.Join(leanRoot, "lean-toolchain")); terr == nil {
		tc := strings.TrimSpace(string(tcRaw))
		// leanprover/lean4:v4.35.0-rc2 -> leanprover--lean4---v4.35.0-rc2
		dirName := strings.ReplaceAll(strings.ReplaceAll(tc, "/", "--"), ":", "---")
		tcBinDir := filepath.Join(elanHome, "toolchains", dirName, "bin")
		lCand := filepath.Join(tcBinDir, "lean")
		cCand := filepath.Join(tcBinDir, "leanchecker")
		if _, err1 := os.Stat(lCand); err1 == nil {
			if _, err2 := os.Stat(cCand); err2 == nil {
				return finalizeToolchainBins(lCand, cCand)
			}
		}
	}
	if elanHome != "" {
		lCand := filepath.Join(elanHome, "bin", "lean")
		cCand := filepath.Join(elanHome, "bin", "leanchecker")
		if _, err1 := os.Stat(lCand); err1 == nil {
			if _, err2 := os.Stat(cCand); err2 == nil {
				return finalizeToolchainBins(lCand, cCand)
			}
		}
	}
	lPath, err := exec.LookPath("lean")
	if err != nil {
		return "", "", "", fmt.Errorf("lean binary not found: %w", err)
	}
	cPath, err := exec.LookPath("leanchecker")
	if err != nil {
		return "", "", "", fmt.Errorf("leanchecker binary not found: %w", err)
	}
	return finalizeToolchainBins(lPath, cPath)
}

func finalizeToolchainBins(lCand, cCand string) (leanBin, checkerBin, toolchainDir string, err error) {
	realLean, err := filepath.EvalSymlinks(lCand)
	if err != nil {
		return "", "", "", fmt.Errorf("resolve lean binary %s: %w", lCand, err)
	}
	realChecker, err := filepath.EvalSymlinks(cCand)
	if err != nil {
		return "", "", "", fmt.Errorf("resolve leanchecker binary %s: %w", cCand, err)
	}
	tcDir, err := resolveToolchainDirForBin(realLean)
	if err != nil {
		return "", "", "", err
	}
	return realLean, realChecker, tcDir, nil
}

func resolveBwrapBin(override string) (string, error) {
	if override != "" {
		st, err := os.Stat(override)
		if err != nil {
			return "", fmt.Errorf("bwrap sandbox binary unavailable at %s: %w", override, err)
		}
		if st.IsDir() || st.Mode()&0o111 == 0 {
			return "", fmt.Errorf("bwrap sandbox binary not executable: %s", override)
		}
		return override, nil
	}
	if st, err := os.Stat("/usr/bin/bwrap"); err == nil && !st.IsDir() && st.Mode()&0o111 != 0 {
		return "/usr/bin/bwrap", nil
	}
	p, err := exec.LookPath("bwrap")
	if err != nil {
		return "", fmt.Errorf("mandatory Linux kernel sandbox bwrap not found in PATH: %w", err)
	}
	return p, nil
}

func appendHostRootLayoutArgs(args []string) []string {
	args = append(args, "--ro-bind", "/usr", "/usr")
	for _, p := range []string{"/bin", "/lib", "/lib64"} {
		st, err := os.Lstat(p)
		if err != nil {
			continue
		}
		if st.Mode()&os.ModeSymlink != 0 {
			if target, rerr := os.Readlink(p); rerr == nil && target != "" {
				args = append(args, "--symlink", target, p)
			}
			continue
		}
		if st.IsDir() {
			args = append(args, "--ro-bind", p, p)
		}
	}
	args = append(args,
		"--ro-bind-try", "/etc/ld.so.cache", "/etc/ld.so.cache",
		"--ro-bind-try", "/etc/ld.so.conf", "/etc/ld.so.conf",
	)
	return args
}

// buildBwrapArgs constructs the minimal-root bubblewrap command-line enforcing mount,
// network, IPC, UTS, PID, session, and scrubbed-env isolation without exposing host
// directories such as /home, $HOME, /etc, or the repository checkout.
func buildBwrapArgs(spec sandboxSpec, bin string, toolArgs ...string) []string {
	args := []string{
		"--unshare-net",
		"--unshare-ipc",
		"--unshare-uts",
		"--unshare-pid",
		"--die-with-parent",
		"--new-session",
		"--tmpfs", "/",
	}
	args = appendHostRootLayoutArgs(args)
	args = append(args,
		"--dev", "/dev",
		"--proc", "/proc",
		"--tmpfs", "/tmp",
		"--tmpfs", "/var/tmp",
	)
	if spec.StatusFD > 0 {
		args = append(args, "--json-status-fd", strconv.Itoa(spec.StatusFD))
	}
	for _, p := range dedupNonEmpty(spec.ROBind) {
		if !isForbiddenHostBind(p) {
			args = append(args, "--ro-bind", p, p)
		}
	}
	for _, p := range dedupNonEmpty(spec.RWBind) {
		if !isForbiddenHostBind(p) {
			args = append(args, "--bind", p, p)
		}
	}
	args = append(args, "--clearenv")
	pathVal := "/usr/bin:/bin"
	if binDir := filepath.Dir(bin); binDir != "" && binDir != "." && binDir != "/usr/bin" && binDir != "/bin" {
		pathVal = binDir + ":" + pathVal
	}
	args = append(args,
		"--setenv", "PATH", pathVal,
		"--setenv", "LANG", "C.UTF-8",
		"--setenv", "LC_ALL", "C.UTF-8",
		"--setenv", "LAKE_NO_CACHE", "true",
	)
	if spec.TmpDir != "" {
		args = append(args,
			"--setenv", "HOME", spec.TmpDir,
			"--setenv", "TMPDIR", spec.TmpDir,
		)
	}
	if spec.LeanPath != "" {
		args = append(args, "--setenv", "LEAN_PATH", spec.LeanPath)
	}
	if spec.Sysroot != "" {
		args = append(args, "--setenv", "LEAN_SYSROOT", spec.Sysroot)
	}
	if v, ok := sanitizeLeanNumThreads(os.Getenv("LEAN_NUM_THREADS")); ok {
		args = append(args, "--setenv", "LEAN_NUM_THREADS", v)
	}
	if spec.WorkDir != "" {
		args = append(args, "--chdir", spec.WorkDir)
	}
	if l := spec.limits; l.cpu > 0 {
		args = append(args, "--setenv", "LEAN_NUM_THREADS", "1", "--setenv", "LEAN_IMPORT_WORKERS", "1", "--setenv", "MIMALLOC_ARENA_RESERVE", "65536", "--", "/usr/bin/prlimit", fmt.Sprintf("--cpu=%d:%d", l.cpu, l.cpu), fmt.Sprintf("--as=%d:%d", l.as, l.as))
	}
	args = append(args, "--", bin)
	args = append(args, toolArgs...)
	return args
}

type cappedOutputBuffer struct {
	limit      int
	b          bytes.Buffer
	overflow   atomic.Bool
	onOverflow func()
}

func (w *cappedOutputBuffer) Write(p []byte) (int, error) {
	if w.overflow.Load() {
		return len(p), nil
	}
	rem := w.limit - w.b.Len()
	if len(p) > rem {
		if rem > 0 {
			_, _ = w.b.Write(p[:rem])
		}
		if w.overflow.CompareAndSwap(false, true) && w.onOverflow != nil {
			w.onOverflow()
		}
		return len(p), nil
	}
	return w.b.Write(p)
}

func (w *cappedOutputBuffer) String() string { return w.b.String() }
func (w *cappedOutputBuffer) Overflow() bool { return w.overflow.Load() }

type toolRunOutcome struct {
	combined    string
	stderrStr   string
	statusBytes []byte
	overflow    bool
	waitErr     error
}

func combineToolOutput(stdoutStr, stderrStr string) string {
	if stderrStr == "" {
		return stdoutStr
	}
	if stdoutStr != "" && !strings.HasSuffix(stdoutStr, "\n") {
		return stdoutStr + "\n" + stderrStr
	}
	return stdoutStr + stderrStr
}

func sandboxFailureDetail(stderrStr, combined string, waitErr error) string {
	if d := strings.TrimSpace(stderrStr); d != "" {
		return d
	}
	if d := strings.TrimSpace(combined); d != "" {
		return d
	}
	return waitErr.Error()
}

func classifyToolOutcome(ctx context.Context, res toolRunOutcome) error {
	hasChildPID, hasExitCode := parseBwrapStatusFD(res.statusBytes)
	if res.overflow && hasChildPID {
		return &outputLimitError{cause: res.waitErr}
	}
	if res.waitErr != nil {
		var exitErr *exec.ExitError
		if !errors.As(res.waitErr, &exitErr) && ctx.Err() == nil {
			return &sandboxFailureError{
				detail: fmt.Sprintf("bwrap runtime failure: %v", res.waitErr),
				cause:  res.waitErr,
			}
		}
		if (!hasChildPID || !hasExitCode) && ctx.Err() == nil {
			detail := sandboxFailureDetail(res.stderrStr, res.combined, res.waitErr)
			return &sandboxFailureError{
				detail: fmt.Sprintf("bwrap failed before sandboxed process exit: %s", detail),
				cause:  res.waitErr,
			}
		}
		return res.waitErr
	}
	if !hasChildPID || !hasExitCode {
		return &sandboxFailureError{
			detail: "bwrap exited 0 without reporting container lifecycle status on --json-status-fd",
		}
	}
	return nil
}

func runSandboxedTool(ctx context.Context, bwrapBin string, spec sandboxSpec, bin string, toolArgs ...string) (string, error) {
	statusR, statusW, perr := os.Pipe()
	if perr != nil {
		return "", &sandboxFailureError{detail: "create bwrap status pipe", cause: perr}
	}
	cmdCtx, cmdCancel := context.WithCancel(ctx)
	defer cmdCancel()

	spec.StatusFD = 3
	// Propagate the same ceilings to every subprocess, including prefix/version probes.
	spec.limits, _ = ctx.Value(replayLimitsKey{}).(replayLimits)
	bwrapArgs := buildBwrapArgs(spec, bin, toolArgs...)
	cmd := exec.CommandContext(cmdCtx, bwrapBin, bwrapArgs...)
	// Scrub the parent process environment passed to bwrap itself as defense-in-depth.
	cmd.Env = []string{"PATH=/usr/bin:/bin", "LANG=C.UTF-8"}
	cmd.ExtraFiles = []*os.File{statusW}

	var init *os.Process
	ready := make(chan struct{})
	if spec.limits.cpu > 0 {
		// Kill namespace PID 1 via the Linux pidfd retained by FindProcess. Leave
		// the bwrap monitor alive to reap its namespace before returning the lease.
		cmd.SysProcAttr = &syscall.SysProcAttr{Pdeathsig: syscall.SIGKILL}
		cmd.Cancel = func() error {
			<-ready
			if init != nil {
				return init.Kill()
			}
			return cmd.Process.Kill()
		}
	} else {
		novelty.ProcessGroup(cmd)
	}
	stdoutBuf := cappedOutputBuffer{limit: maxToolOutputBytes, onOverflow: cmdCancel}
	stderrBuf := cappedOutputBuffer{limit: maxToolOutputBytes, onOverflow: cmdCancel}
	cmd.Stdout = &stdoutBuf
	cmd.Stderr = &stderrBuf

	if serr := cmd.Start(); serr != nil {
		_ = statusW.Close()
		_ = statusR.Close()
		if ctx.Err() != nil {
			return "", serr
		}
		return "", &sandboxFailureError{
			detail: fmt.Sprintf("start %s: %v", bwrapBin, serr),
			cause:  serr,
		}
	}
	_ = statusW.Close()

	var statusBytes []byte
	statusDone := make(chan struct{})
	go func() {
		defer close(statusDone)
		var raw bytes.Buffer
		stream := io.TeeReader(io.LimitReader(statusR, 2<<20), &raw)
		if spec.limits.cpu > 0 {
			var doc struct {
				PID   int    `json:"child-pid"`
				PIDNS uint64 `json:"pid-namespace"`
				NetNS uint64 `json:"net-namespace"`
			}
			if json.NewDecoder(stream).Decode(&doc) == nil && doc.PID > 1 && doc.PIDNS != 0 && doc.NetNS != 0 {
				if proc, err := os.FindProcess(doc.PID); err == nil {
					st, _ := os.ReadFile(fmt.Sprintf("/proc/%d/status", doc.PID))
					if bytes.Contains(st, fmt.Appendf(nil, "\nPPid:\t%d\n", cmd.Process.Pid)) {
						init = proc
					} else {
						proc.Release()
					}
				}
			} else {
				raw.Reset()
			}
			close(ready)
		}
		_, _ = io.Copy(io.Discard, stream)
		statusBytes = raw.Bytes()
		_ = statusR.Close()
	}()

	waitErr := cmd.Wait()
	<-statusDone
	if init != nil {
		init.Release()
	}

	combined := combineToolOutput(stdoutBuf.String(), stderrBuf.String())
	err := classifyToolOutcome(ctx, toolRunOutcome{
		combined:    combined,
		stderrStr:   stderrBuf.String(),
		statusBytes: statusBytes,
		overflow:    stdoutBuf.Overflow() || stderrBuf.Overflow(),
		waitErr:     waitErr,
	})
	return combined, err
}

func collectMathlibOleanDirs(leanRoot string) []string {
	var dirs []string
	localBuild := filepath.Join(leanRoot, ".lake", "build", "lib", "lean")
	if resolved, err := filepath.EvalSymlinks(localBuild); err == nil {
		if st, serr := os.Stat(resolved); serr == nil && st.IsDir() && !isForbiddenHostBind(resolved) {
			dirs = append(dirs, resolved)
		}
	}
	pkgsLink := filepath.Join(leanRoot, ".lake", "packages")
	pkgsDir, err := filepath.EvalSymlinks(pkgsLink)
	if err != nil {
		return dirs
	}
	entries, rerr := os.ReadDir(pkgsDir)
	if rerr != nil {
		return dirs
	}
	var names []string
	for _, ent := range entries {
		if ent.IsDir() {
			names = append(names, ent.Name())
		}
	}
	sort.Strings(names)
	for _, name := range names {
		lib := filepath.Join(pkgsDir, name, ".lake", "build", "lib", "lean")
		if resolved, eerr := filepath.EvalSymlinks(lib); eerr == nil {
			if st, serr := os.Stat(resolved); serr == nil && st.IsDir() && !isForbiddenHostBind(resolved) {
				dirs = append(dirs, resolved)
			}
		}
	}
	return dedupNonEmpty(dirs)
}

func buildLeanPath(ctx context.Context, bwrapBin, leanBin, toolchainDir, leanRoot, workRoot string, prefixDirs []string, tmpDir string) (leanPath, sysroot string, oleanDirs []string, err error) {
	mathlibDirs := collectMathlibOleanDirs(leanRoot)
	parts := make([]string, 0, len(prefixDirs)+len(mathlibDirs)+1)
	parts = append(parts, prefixDirs...)
	parts = append(parts, mathlibDirs...)

	var roBinds []string
	if toolchainDir != "" {
		roBinds = append(roBinds, toolchainDir)
	}
	out, rerr := runSandboxedTool(ctx, bwrapBin, sandboxSpec{
		WorkRoot: workRoot,
		WorkDir:  tmpDir,
		TmpDir:   tmpDir,
		ROBind:   roBinds,
		RWBind:   []string{tmpDir},
	}, leanBin, "--print-prefix")
	if rerr != nil {
		return "", "", nil, fmt.Errorf("sandboxed lean --print-prefix failed: %w (%s)", rerr, strings.TrimSpace(out))
	}
	sysroot = strings.TrimSpace(out)
	parts = append(parts, filepath.Join(sysroot, "lib", "lean"))
	return strings.Join(parts, string(os.PathListSeparator)), sysroot, mathlibDirs, nil
}

func checkSymlinkSegments(start string, parts []string, allowMissing bool, label string) (string, error) {
	cur := start
	for _, seg := range parts {
		if seg == "" || seg == "." {
			continue
		}
		cur = filepath.Join(cur, seg)
		lst, err := os.Lstat(cur)
		if err == nil {
			if lst.Mode()&os.ModeSymlink != 0 {
				return cur, fmt.Errorf("symlink forbidden in %s path chain: %s", label, cur)
			}
			continue
		}
		if allowMissing && errors.Is(err, os.ErrNotExist) {
			continue
		}
		return cur, fmt.Errorf("lstat %s (%s): %w", label, cur, err)
	}
	return cur, nil
}

// rejectSymlinkChain walks EVERY path component from root down to the leaf (including
// existing ancestors when the leaf does not yet exist) and rejects any symlink component.
func rejectSymlinkChain(p, label string) error {
	if p == "" {
		return fmt.Errorf("%s path is empty", label)
	}
	sep := string(filepath.Separator)
	if filepath.IsAbs(p) {
		_, err := checkSymlinkSegments(sep, strings.Split(strings.TrimPrefix(p, sep), sep), true, label)
		return err
	}
	wd, err := os.Getwd()
	if err != nil {
		return fmt.Errorf("getwd for %s: %w", label, err)
	}
	cur, err := checkSymlinkSegments(sep, strings.Split(strings.TrimPrefix(wd, sep), sep), false, label)
	if err != nil {
		return err
	}
	_, err = checkSymlinkSegments(cur, strings.Split(p, sep), true, label)
	return err
}

func openRegularNoFollowStat(path, label string) (os.FileInfo, error) {
	if err := rejectSymlinkChain(path, label); err != nil {
		return nil, err
	}
	abs, err := filepath.Abs(path)
	if err != nil {
		return nil, err
	}
	root, err := os.OpenRoot(filepath.Dir(abs))
	if err != nil {
		return nil, err
	}
	defer root.Close()
	f, err := root.OpenFile(filepath.Base(abs), os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		if errors.Is(err, syscall.ELOOP) {
			return nil, fmt.Errorf("symlink forbidden at %s (%s)", label, path)
		}
		return nil, err
	}
	defer f.Close()
	st, err := f.Stat()
	if err != nil {
		return nil, err
	}
	return st, nil
}

func readRegularFileNoFollow(path string, maxBytes int64, label string) ([]byte, os.FileInfo, error) {
	if err := rejectSymlinkChain(path, label); err != nil {
		return nil, nil, err
	}
	abs, err := filepath.Abs(path)
	if err != nil {
		return nil, nil, err
	}
	root, err := os.OpenRoot(filepath.Dir(abs))
	if err != nil {
		return nil, nil, err
	}
	defer root.Close()
	return readFileFromRootNoFollow(root, filepath.Base(abs), maxBytes, label)
}

func readFileFromRootNoFollow(root *os.Root, rel string, maxBytes int64, label string) ([]byte, os.FileInfo, error) {
	f, err := root.OpenFile(rel, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		if errors.Is(err, syscall.ELOOP) {
			return nil, nil, fmt.Errorf("symlink forbidden at %s (%s)", label, rel)
		}
		return nil, nil, err
	}
	defer f.Close()
	st, err := f.Stat()
	if err != nil {
		return nil, nil, err
	}
	if !st.Mode().IsRegular() {
		return nil, nil, fmt.Errorf("non-regular file forbidden at %s (%s)", label, rel)
	}
	data, err := io.ReadAll(io.LimitReader(f, maxBytes+1))
	if err != nil {
		return nil, nil, err
	}
	if int64(len(data)) > maxBytes {
		return nil, nil, fmt.Errorf("%s exceeds max allowed size (%d bytes)", label, maxBytes)
	}
	return data, st, nil
}

func openParentRootForWrite(absPath, label string) (*os.Root, string, error) {
	if err := rejectSymlinkChain(absPath, label); err != nil {
		return nil, "", err
	}
	dir := filepath.Dir(absPath)
	base := filepath.Base(absPath)

	var missing []string
	cur := dir
	for {
		st, err := os.Lstat(cur)
		if err == nil {
			if st.Mode()&os.ModeSymlink != 0 {
				return nil, "", fmt.Errorf("symlink forbidden in %s ancestor: %s", label, cur)
			}
			if !st.IsDir() {
				return nil, "", fmt.Errorf("%s ancestor is not a directory: %s", label, cur)
			}
			break
		}
		if !errors.Is(err, os.ErrNotExist) {
			return nil, "", err
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return nil, "", fmt.Errorf("no existing ancestor directory for %s", absPath)
		}
		missing = append(missing, filepath.Base(cur))
		cur = parent
	}

	root, err := os.OpenRoot(cur)
	if err != nil {
		return nil, "", err
	}
	for i := len(missing) - 1; i >= 0; i-- {
		seg := missing[i]
		if merr := root.Mkdir(seg, 0o755); merr != nil && !errors.Is(merr, os.ErrExist) {
			_ = root.Close()
			return nil, "", merr
		}
		st, lerr := root.Lstat(seg)
		if lerr != nil {
			_ = root.Close()
			return nil, "", lerr
		}
		if st.Mode()&os.ModeSymlink != 0 || !st.IsDir() {
			_ = root.Close()
			return nil, "", fmt.Errorf("symlink or non-directory encountered creating %s parent: %s", label, seg)
		}
		next, oerr := root.OpenRoot(seg)
		_ = root.Close()
		if oerr != nil {
			return nil, "", oerr
		}
		root = next
	}
	return root, base, nil
}

func writeFileAtomicRoot(path string, data []byte, perm os.FileMode, label string) error {
	abs, err := filepath.Abs(path)
	if err != nil {
		return err
	}
	root, base, err := openParentRootForWrite(abs, label)
	if err != nil {
		return err
	}
	defer root.Close()

	if st, lerr := root.Lstat(base); lerr == nil {
		if st.Mode()&os.ModeSymlink != 0 {
			return fmt.Errorf("symlink forbidden at %s (%s)", label, path)
		}
		if !st.Mode().IsRegular() {
			return fmt.Errorf("refusing to overwrite non-regular %s (%s)", label, path)
		}
	} else if !errors.Is(lerr, os.ErrNotExist) {
		return lerr
	}

	seq := atomicTmpCounter.Add(1)
	tmpName := fmt.Sprintf(".%s.tmp.%d.%d.%d", base, os.Getpid(), time.Now().UnixNano(), seq)
	f, err := root.OpenFile(tmpName, os.O_WRONLY|os.O_CREATE|os.O_EXCL|syscall.O_NOFOLLOW, perm)
	if err != nil {
		return err
	}
	if _, werr := f.Write(data); werr != nil {
		_ = f.Close()
		_ = root.Remove(tmpName)
		return werr
	}
	if cerr := f.Close(); cerr != nil {
		_ = root.Remove(tmpName)
		return cerr
	}
	if rerr := root.Rename(tmpName, base); rerr != nil {
		_ = root.Remove(tmpName)
		return rerr
	}
	return nil
}

func resolveCanonicalPath(p string) (string, error) {
	abs, err := filepath.Abs(p)
	if err != nil {
		return "", err
	}
	abs = filepath.Clean(abs)
	if resolved, err := filepath.EvalSymlinks(abs); err == nil {
		return filepath.Clean(resolved), nil
	}
	var tail []string
	cur := abs
	for {
		parent := filepath.Dir(cur)
		if parent == cur {
			return abs, nil
		}
		tail = append(tail, filepath.Base(cur))
		cur = parent
		if resolved, err := filepath.EvalSymlinks(cur); err == nil {
			parts := make([]string, 0, len(tail)+1)
			parts = append(parts, resolved)
			for i := len(tail) - 1; i >= 0; i-- {
				parts = append(parts, tail[i])
			}
			return filepath.Clean(filepath.Join(parts...)), nil
		}
	}
}

func pathContains(parent, child string) bool {
	rel, err := filepath.Rel(parent, child)
	if err != nil {
		return false
	}
	return rel == "." || (rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator)))
}

func ensurePathsDisjoint(receiptPath, inputPath, inputLabel string, checkWalkSameFile bool) error {
	if receiptPath == "" || inputPath == "" {
		return nil
	}
	outAbs, err := filepath.Abs(receiptPath)
	if err != nil {
		return err
	}
	inAbs, err := filepath.Abs(inputPath)
	if err != nil {
		return err
	}
	if pathContains(inAbs, outAbs) || pathContains(outAbs, inAbs) {
		return fmt.Errorf("receipt path %q overlaps %s %q", receiptPath, inputLabel, inputPath)
	}
	outCanon, cerr := resolveCanonicalPath(outAbs)
	inCanon, ierr := resolveCanonicalPath(inAbs)
	if cerr == nil && ierr == nil {
		if pathContains(inCanon, outCanon) || pathContains(outCanon, inCanon) {
			return fmt.Errorf("receipt path %q overlaps %s %q", receiptPath, inputLabel, inputPath)
		}
	}
	outInfo, oerr := os.Lstat(outAbs)
	if oerr != nil {
		return nil
	}
	if inInfo, serr := os.Lstat(inAbs); serr == nil && os.SameFile(outInfo, inInfo) {
		return fmt.Errorf("receipt path %q is hardlinked to %s %q", receiptPath, inputLabel, inputPath)
	}
	if !checkWalkSameFile {
		return nil
	}
	inInfo, serr := os.Lstat(inAbs)
	if serr != nil || !inInfo.IsDir() {
		return nil
	}
	var linkErr error
	_ = filepath.WalkDir(inAbs, func(p string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return nil
		}
		if d.Type()&os.ModeSymlink != 0 {
			return nil
		}
		if info, ierr := os.Lstat(p); ierr == nil && os.SameFile(outInfo, info) {
			linkErr = fmt.Errorf("receipt path %q is hardlinked to %s file %q", receiptPath, inputLabel, p)
			return filepath.SkipAll
		}
		return nil
	})
	return linkErr
}

func checkReceiptAgainstSolutionEntries(receiptPath string, entries []solutionEntry) error {
	if receiptPath == "" {
		return nil
	}
	outAbs, err := filepath.Abs(receiptPath)
	if err != nil {
		return err
	}
	outInfo, oerr := os.Lstat(outAbs)
	for _, ent := range entries {
		if filepath.Clean(outAbs) == filepath.Clean(ent.absPath) {
			return fmt.Errorf("receipt path %q overlaps solution file %q", receiptPath, ent.absPath)
		}
		if oerr == nil && ent.info != nil && os.SameFile(outInfo, ent.info) {
			return fmt.Errorf("receipt path %q is hardlinked to solution file %q", receiptPath, ent.absPath)
		}
	}
	return nil
}

func validateReceiptDisjoint(opts Options) error {
	if opts.ReceiptPath == "" {
		return nil
	}
	if err := rejectSymlinkChain(opts.ReceiptPath, "receipt"); err != nil {
		return err
	}
	if err := ensurePathsDisjoint(opts.ReceiptPath, opts.ChallengePath, "Challenge.lean", false); err != nil {
		return err
	}
	if err := ensurePathsDisjoint(opts.ReceiptPath, opts.SolutionPath, "Solution", true); err != nil {
		return err
	}
	if opts.LeanRoot != "" {
		if err := ensurePathsDisjoint(opts.ReceiptPath, opts.LeanRoot, "LeanRoot", false); err != nil {
			return err
		}
	}
	if leanRoot, err := FindLeanRoot(opts.LeanRoot); err == nil {
		if err := ensurePathsDisjoint(opts.ReceiptPath, leanRoot, "LeanRoot", false); err != nil {
			return err
		}
	}
	return nil
}

func collectSingleSolutionFile(challengeAbs string, chalInfo os.FileInfo, solutionAbs string, lst os.FileInfo) ([]solutionEntry, error) {
	if !lst.Mode().IsRegular() {
		return nil, fmt.Errorf("solution must be a regular file or directory: %s", solutionAbs)
	}
	if filepath.Clean(solutionAbs) == filepath.Clean(challengeAbs) || strings.EqualFold(filepath.Base(solutionAbs), "Challenge.lean") {
		return nil, errors.New("solution file shadows Challenge.lean")
	}
	raw, st, rerr := readRegularFileNoFollow(solutionAbs, maxLeanSourceBytes, "solution")
	if rerr != nil {
		return nil, rerr
	}
	if chalInfo != nil && os.SameFile(st, chalInfo) {
		return nil, errors.New("solution file shadows Challenge.lean")
	}
	return []solutionEntry{{
		absPath:    solutionAbs,
		relPath:    filepath.Base(solutionAbs),
		moduleName: "Solution",
		stageRel:   "Solution.lean",
		content:    string(raw),
		sha256:     sha256Hex(raw),
		loc:        countLOC(string(raw)),
		info:       st,
	}}, nil
}

type solutionWalkState struct {
	solRoot      *os.Root
	solutionAbs  string
	challengeAbs string
	chalInfo     os.FileInfo
	relFiles     []string
	contents     map[string][]byte
	infos        map[string]os.FileInfo
}

func (w *solutionWalkState) checkNotChallenge(rel string) error {
	fullPath := filepath.Join(w.solutionAbs, filepath.FromSlash(rel))
	if filepath.Clean(fullPath) == filepath.Clean(w.challengeAbs) {
		return errors.New("solution directory contains Challenge.lean")
	}
	if strings.EqualFold(filepath.Base(rel), "Challenge.lean") {
		return errors.New("solution directory shadows Challenge.lean")
	}
	return nil
}

func (w *solutionWalkState) visitEntry(rel string, d fs.DirEntry, walkErr error) error {
	if walkErr != nil || rel == "." {
		return walkErr
	}
	if d.Type()&os.ModeSymlink != 0 {
		return fmt.Errorf("symlink forbidden inside solution directory: %s", rel)
	}
	entryInfo, lerr := w.solRoot.Lstat(rel)
	if lerr != nil {
		return lerr
	}
	if entryInfo.Mode()&os.ModeSymlink != 0 {
		return fmt.Errorf("symlink forbidden inside solution directory: %s", rel)
	}
	if d.IsDir() {
		if strings.HasPrefix(d.Name(), ".") {
			return fs.SkipDir
		}
		return nil
	}
	if !strings.HasSuffix(d.Name(), ".lean") {
		return nil
	}
	return w.recordLeanFile(rel, entryInfo)
}

func (w *solutionWalkState) recordLeanFile(rel string, entryInfo os.FileInfo) error {
	if !entryInfo.Mode().IsRegular() {
		return fmt.Errorf("non-regular lean file forbidden in solution: %s", rel)
	}
	if err := w.checkNotChallenge(rel); err != nil {
		return err
	}
	raw, st, rerr := readFileFromRootNoFollow(w.solRoot, rel, maxLeanSourceBytes, rel)
	if rerr != nil {
		return rerr
	}
	if w.chalInfo != nil && os.SameFile(st, w.chalInfo) {
		return errors.New("solution directory contains hardlink to Challenge.lean")
	}
	slashRel := filepath.ToSlash(rel)
	w.relFiles = append(w.relFiles, slashRel)
	w.contents[slashRel] = raw
	w.infos[slashRel] = st
	return nil
}

func hasSolutionSubmoduleImport(w *solutionWalkState) bool {
	for _, rel := range w.relFiles {
		for _, imp := range ParseImports(string(w.contents[rel])) {
			if imp == "Solution.Solution" {
				return true
			}
		}
	}
	return false
}

func buildSolutionEntries(w *solutionWalkState) []solutionEntry {
	importsSolSol := hasSolutionSubmoduleImport(w)
	entries := make([]solutionEntry, 0, len(w.relFiles))
	for _, rel := range w.relFiles {
		raw := w.contents[rel]
		noExt := strings.TrimSuffix(rel, ".lean")
		modName := "Solution." + strings.ReplaceAll(noExt, "/", ".")
		stageRel := filepath.Join("Solution", filepath.FromSlash(rel))
		if rel == "Solution.lean" && !importsSolSol {
			modName = "Solution"
			stageRel = "Solution.lean"
		}
		entries = append(entries, solutionEntry{
			absPath:    filepath.Join(w.solutionAbs, filepath.FromSlash(rel)),
			relPath:    "Solution/" + rel,
			moduleName: modName,
			stageRel:   stageRel,
			content:    string(raw),
			sha256:     sha256Hex(raw),
			loc:        countLOC(string(raw)),
			info:       w.infos[rel],
		})
	}
	return entries
}

func collectSolutionFiles(challengeAbs string, chalInfo os.FileInfo, solutionAbs string) ([]solutionEntry, error) {
	if err := rejectSymlinkChain(solutionAbs, "Solution"); err != nil {
		return nil, err
	}
	lst, err := os.Lstat(solutionAbs)
	if err != nil {
		return nil, fmt.Errorf("lstat solution: %w", err)
	}
	if lst.Mode()&os.ModeSymlink != 0 {
		return nil, fmt.Errorf("symlink forbidden at solution (%s)", solutionAbs)
	}
	if !lst.IsDir() {
		return collectSingleSolutionFile(challengeAbs, chalInfo, solutionAbs, lst)
	}
	solRoot, err := os.OpenRoot(solutionAbs)
	if err != nil {
		return nil, fmt.Errorf("open solution root: %w", err)
	}
	defer solRoot.Close()

	w := &solutionWalkState{
		solRoot:      solRoot,
		solutionAbs:  solutionAbs,
		challengeAbs: challengeAbs,
		chalInfo:     chalInfo,
		contents:     make(map[string][]byte),
		infos:        make(map[string]os.FileInfo),
	}
	if err := fs.WalkDir(solRoot.FS(), ".", w.visitEntry); err != nil {
		return nil, err
	}
	if len(w.relFiles) == 0 {
		return nil, errors.New("no .lean files found in solution directory")
	}
	sort.Strings(w.relFiles)
	return buildSolutionEntries(w), nil
}

func writeReceipt(path string, r Receipt) error {
	if path == "" {
		return nil
	}
	raw, err := json.MarshalIndent(r, "", "  ")
	if err != nil {
		return err
	}
	return writeFileAtomicRoot(path, append(raw, '\n'), 0o644, "receipt")
}

func displayRelPath(p string) string {
	if wd, err := os.Getwd(); err == nil {
		if abs, aerr := filepath.Abs(p); aerr == nil {
			if rel, rerr := filepath.Rel(wd, abs); rerr == nil && !strings.HasPrefix(rel, "..") {
				return filepath.ToSlash(rel)
			}
		}
	}
	return filepath.Base(p)
}

func copyFileStrict(src, dst string, perm os.FileMode) error {
	data, _, err := readRegularFileNoFollow(src, maxOleanBytes, "artifact_src")
	if err != nil {
		return err
	}
	return writeFileAtomicRoot(dst, data, perm, "artifact_dst")
}

func classifyStaticForbidden(forb []string, scope string) (code, detail string) {
	uniq := uniqueSorted(forb)
	if len(uniq) == 1 && uniq[0] == "axiom" {
		return "UNAPPROVED_AXIOM", fmt.Sprintf("unapproved axiom declaration detected in %s before compilation", scope)
	}
	return "FORBIDDEN_CONSTRUCT", fmt.Sprintf("forbidden constructs detected in %s before compilation: %s", scope, strings.Join(uniq, ", "))
}

func classifySandboxedFailure(stage string, out string, err error) (code, detail string) {
	if isOutputLimitError(err) {
		return "COMPILE_ERROR", "output_limit_exceeded"
	}
	if isSandboxError(err) {
		return "SANDBOX_ERROR", fmt.Sprintf("%s sandbox failure: %s", stage, strings.TrimSpace(out))
	}
	return "COMPILE_ERROR", fmt.Sprintf("%s failed: %s", stage, strings.TrimSpace(out))
}

// Preflight is shared by both CLI front doors and the verifier. The second
// check revalidates policy and freshness without reopening the challenge.
func (o *Options) Preflight(ctx context.Context) (novelty.Authorized, error) {
	params := map[string]any{}
	if o.ChallengeDecl != "" {
		params["challenge_decl"] = o.ChallengeDecl
	}
	a, err := novelty.RequireClearance(ctx, novelty.Request{Config: o.Clearance, Track: o.Track, ProblemID: o.ProblemID, Path: o.ChallengePath, Kind: novelty.Lean, TargetDecl: o.TargetDecl, Snapshot: o.Snapshot, Params: params, VerifyOnly: true})
	if err == nil {
		o.Snapshot = a.Snapshot()
	}
	return a, err
}

type verifyStageDirs struct {
	challengeSrc   string
	challengeOlean string
	challengeTmp   string
	solSrc         string
	solChallengeRO string
	solOlean       string
	solTmp         string
	auditSrc       string
	auditOlean     string
	auditTmp       string
}

type verifyReject struct {
	code         string
	detail       string
	err          error
	skipFinalize bool
}

type verifyPipeline struct {
	ctx                       context.Context
	opts                      Options
	helper                    *HelperOptions
	refutation                bool
	start                     time.Time
	receipt                   Receipt
	receiptWritable           bool
	challengeAbs              string
	solutionAbs               string
	chalInfo                  os.FileInfo
	authorized                novelty.Authorized
	challengeBytes            []byte
	solEntries                []solutionEntry
	byMod                     map[string]solutionEntry
	order                     []string
	bwrapBin                  string
	leanRoot                  string
	leanBin                   string
	checkerBin                string
	toolchainDir              string
	toolchainRO               []string
	workRoot                  string
	dirs                      verifyStageDirs
	trustedChallengeOlean     []byte
	trustedChallengeOleanHash string
}

func newVerifyPipeline(ctx context.Context, opts Options, start time.Time) *verifyPipeline {
	return &verifyPipeline{
		ctx:   ctx,
		opts:  opts,
		start: start,
		receipt: Receipt{
			SchemaVersion: "ar-v6.audit.v1",
			Status:        "rejected",
			ChallengePath: displayRelPath(opts.ChallengePath),
			TargetDecl:    opts.TargetDecl,
			ChallengeDecl: opts.ChallengeDecl,
			Axioms:        []string{},
			SolutionFiles: []FileDigest{},
			TimestampUTC:  time.Now().UTC().Format(time.RFC3339),
		},
	}
}

func (p *verifyPipeline) finalize(code, detail string, err error) (Receipt, error) {
	p.receipt.ElapsedMS = time.Since(p.start).Milliseconds()
	if code != "" {
		p.receipt.Status = "rejected"
		p.receipt.FailureCode = code
		p.receipt.FailureDetail = detail
		if code == "SANDBOX_ERROR" {
			p.receipt.SandboxEnforced = false
		}
	}
	if p.receiptWritable {
		_ = writeReceipt(p.opts.ReceiptPath, p.receipt)
	}
	if err == nil && p.receipt.Status != "verified" {
		err = fmt.Errorf("verification rejected (%s): %s", code, detail)
	}
	return p.receipt, err
}

func (p *verifyPipeline) finishReject(rej *verifyReject) (Receipt, error) {
	if rej.skipFinalize {
		p.receipt.FailureCode = rej.code
		return p.receipt, rej.err
	}
	return p.finalize(rej.code, rej.detail, rej.err)
}

func (p *verifyPipeline) cleanupWorkspace() {
	if p.workRoot == "" {
		return
	}
	_ = os.Chmod(p.dirs.solChallengeRO, 0o700)
	_ = os.RemoveAll(p.workRoot)
}

func (p *verifyPipeline) validateOptionsAndSymlinks() *verifyReject {
	// P1-5: Validate ReceiptPath symlink chain & input/LeanRoot overlap BEFORE ANY WRITE.
	if p.opts.ReceiptPath != "" {
		if err := validateReceiptDisjoint(p.opts); err != nil {
			return &verifyReject{code: "FORBIDDEN_CONSTRUCT", detail: err.Error(), err: err}
		}
		p.receiptWritable = true
	}
	if p.opts.ChallengePath == "" {
		return &verifyReject{code: novelty.ErrMissingTarget.Error(), err: novelty.ErrMissingTarget, skipFinalize: true}
	}
	if p.opts.SolutionPath == "" || p.opts.TargetDecl == "" {
		return &verifyReject{code: "COMPILE_ERROR", detail: "challenge, solution, and target are required"}
	}
	if !validTargetDeclRe.MatchString(p.opts.TargetDecl) {
		return &verifyReject{code: "STATEMENT_DRIFT", detail: fmt.Sprintf("invalid target declaration name: %q", p.opts.TargetDecl)}
	}
	if p.opts.ChallengeDecl != "" && !validTargetDeclRe.MatchString(p.opts.ChallengeDecl) {
		return &verifyReject{code: "STATEMENT_DRIFT", detail: fmt.Sprintf("invalid challenge declaration name: %q", p.opts.ChallengeDecl)}
	}
	// Reject any symlink anywhere in the ancestor chain BEFORE resolving paths.
	if err := rejectSymlinkChain(p.opts.ChallengePath, "Challenge.lean"); err != nil {
		return &verifyReject{code: "FORBIDDEN_CONSTRUCT", detail: err.Error(), err: err}
	}
	if err := rejectSymlinkChain(p.opts.SolutionPath, "Solution"); err != nil {
		return &verifyReject{code: "FORBIDDEN_CONSTRUCT", detail: err.Error(), err: err}
	}
	return nil
}

func (p *verifyPipeline) statChallengeInput() *verifyReject {
	var err error
	p.challengeAbs, err = filepath.Abs(p.opts.ChallengePath)
	if err != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
	}
	p.solutionAbs, err = filepath.Abs(p.opts.SolutionPath)
	if err != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
	}
	chalInfo, err := openRegularNoFollowStat(p.challengeAbs, "Challenge.lean")
	if errors.Is(err, os.ErrNotExist) {
		return &verifyReject{code: novelty.ErrMissingTarget.Error(), err: novelty.ErrMissingTarget, skipFinalize: true}
	}
	if err != nil {
		code := "COMPILE_ERROR"
		if strings.Contains(err.Error(), "symlink forbidden") {
			code = "FORBIDDEN_CONSTRUCT"
		}
		return &verifyReject{code: code, detail: err.Error(), err: err}
	}
	if !chalInfo.Mode().IsRegular() {
		return &verifyReject{code: "FORBIDDEN_CONSTRUCT", detail: "Challenge.lean must be a regular file"}
	}
	p.chalInfo = chalInfo
	return nil
}

func (p *verifyPipeline) authorizeAndCollect() *verifyReject {
	authorized, err := p.opts.Preflight(p.ctx)
	if err != nil {
		code := "BLOCKED_CLEARANCE"
		if errors.Is(err, novelty.ErrMissingTarget) {
			code = err.Error()
		}
		return &verifyReject{code: code, err: err, skipFinalize: true}
	}
	p.authorized = authorized
	if authorized.Archive() {
		p.receipt.Outcome = "archive_replay"
	}
	p.challengeBytes = authorized.Bytes()
	p.receipt.ChallengeSHA256 = authorized.Snapshot().Digest()

	solEntries, err := collectSolutionFiles(p.challengeAbs, p.chalInfo, p.solutionAbs)
	if err != nil {
		return &verifyReject{code: "FORBIDDEN_CONSTRUCT", detail: err.Error(), err: err}
	}
	if err := checkReceiptAgainstSolutionEntries(p.opts.ReceiptPath, solEntries); err != nil {
		p.receiptWritable = false
		return &verifyReject{code: "FORBIDDEN_CONSTRUCT", detail: err.Error(), err: err}
	}
	p.solEntries = solEntries
	return nil
}

func (p *verifyPipeline) prepareHelper() *verifyReject {
	h := p.helper
	module := "Solution.Vault." + h.Slug
	if !helperSlug.MatchString(h.Slug) || !validTargetDeclRe.MatchString(h.Decl) || !strings.HasPrefix(h.Decl, module+".") {
		return &verifyReject{code: "STATEMENT_DRIFT", detail: "invalid helper declaration or namespace"}
	}
	if len(h.Source) == 0 || len(h.Source) > maxLeanSourceBytes || len(h.ExpectedType) == 0 || len(h.ExpectedType) > maxLeanSourceBytes {
		return &verifyReject{code: "COMPILE_ERROR", detail: "missing or oversized helper or expected obligation"}
	}
	// Snapshot once before static screening. No later stage consults the
	// caller's mutable buffers or the original worker directory.
	source := string(h.Source)
	h.ExpectedType = bytes.Clone(h.ExpectedType)
	for _, text := range []string{source, string(h.ExpectedType)} {
		for _, mod := range ParseImports(text) {
			if mod == "Solution" || strings.HasPrefix(mod, "Solution.") {
				return &verifyReject{code: "FORBIDDEN_CONSTRUCT", detail: "non-self-contained helper"}
			}
		}
	}
	if sorry, forb := ScanStaticForbidden(string(h.ExpectedType)); sorry != 0 || len(forb) != 0 {
		return &verifyReject{code: "FORBIDDEN_CONSTRUCT", detail: "unsafe expected obligation"}
	}
	if p.refutation {
		p.challengeBytes = []byte(RefutationChallenge)
		p.receipt.ChallengeSHA256 = sha256Hex(p.challengeBytes)
		p.receipt.ExpectedTypeSHA256 = sha256Hex(h.ExpectedType)
	} else {
		if err := rejectSymlinkChain(p.opts.ChallengePath, "Challenge.lean"); err != nil {
			return &verifyReject{code: "FORBIDDEN_CONSTRUCT", detail: err.Error(), err: err}
		}
		a, err := p.opts.Preflight(p.ctx)
		if err != nil || a.Archive() {
			return &verifyReject{code: "BLOCKED_CLEARANCE", detail: "live challenge clearance required", err: err}
		}
		p.authorized, p.challengeBytes = a, a.Bytes()
		p.receipt.ChallengeSHA256 = a.Snapshot().Digest()
	}
	path := "Solution/Vault/" + h.Slug + ".lean"
	p.solEntries = []solutionEntry{{relPath: path, stageRel: path, moduleName: module,
		content: source, sha256: sha256Hex([]byte(source)), loc: countLOC(source)}}
	return nil
}

func (p *verifyPipeline) screenStaticAndOrder() *verifyReject {
	// AW-01 / SEC-02: Unconditionally scan Challenge.lean BEFORE any Lean invocation.
	chalSorry, chalForbidden := ScanStaticForbidden(string(p.challengeBytes))
	if chalSorry > 0 {
		p.receipt.SorryCount = chalSorry
		return &verifyReject{code: "SORRY_DETECTED", detail: "sorry/admit token detected in Challenge.lean before compilation"}
	}
	if len(chalForbidden) > 0 {
		code, detail := classifyStaticForbidden(chalForbidden, "Challenge.lean")
		return &verifyReject{code: code, detail: detail}
	}
	return p.screenSolutionsAndOrder()
}

func (p *verifyPipeline) screenSolutionsAndOrder() *verifyReject {
	staticSorryTotal := 0
	var staticForbidden []string
	p.byMod = make(map[string]solutionEntry, len(p.solEntries))
	depGraph := make(map[string][]string, len(p.solEntries))
	for _, ent := range p.solEntries {
		p.receipt.SolutionFiles = append(p.receipt.SolutionFiles, FileDigest{
			Path:   ent.relPath,
			SHA256: ent.sha256,
			LOC:    ent.loc,
		})
		sc, forb := ScanStaticForbidden(ent.content)
		staticSorryTotal += sc
		staticForbidden = append(staticForbidden, forb...)
		p.byMod[ent.moduleName] = ent
		depGraph[ent.moduleName] = ParseImports(ent.content)
	}
	p.receipt.SorryCount = staticSorryTotal
	if staticSorryTotal > 0 {
		return &verifyReject{code: "SORRY_DETECTED", detail: "sorry/admit token detected in solution files before compilation"}
	}
	if len(staticForbidden) > 0 {
		code, detail := classifyStaticForbidden(staticForbidden, "solution files")
		return &verifyReject{code: code, detail: detail}
	}
	order, err := TopoSortModules(depGraph)
	if err != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
	}
	p.order = order
	return nil
}

func (p *verifyPipeline) createWorkspace() error {
	workRootRaw, err := os.MkdirTemp("", "ar-v6-verify-")
	if err != nil {
		return err
	}
	workRoot := workRootRaw
	if evalRoot, eerr := filepath.EvalSymlinks(workRootRaw); eerr == nil {
		workRoot = evalRoot
	}
	p.workRoot = workRoot
	stageChallengeDir := filepath.Join(workRoot, "stage_challenge")
	stageSolutionDir := filepath.Join(workRoot, "stage_solution")
	stageAuditDir := filepath.Join(workRoot, "stage_audit")
	p.dirs = verifyStageDirs{
		challengeSrc:   filepath.Join(stageChallengeDir, "src"),
		challengeOlean: filepath.Join(stageChallengeDir, "olean"),
		challengeTmp:   filepath.Join(stageChallengeDir, "tmp"),
		solSrc:         filepath.Join(stageSolutionDir, "src"),
		solChallengeRO: filepath.Join(stageSolutionDir, "ro_challenge"),
		solOlean:       filepath.Join(stageSolutionDir, "olean"),
		solTmp:         filepath.Join(stageSolutionDir, "tmp"),
		auditSrc:       filepath.Join(stageAuditDir, "src"),
		auditOlean:     filepath.Join(stageAuditDir, "olean"),
		auditTmp:       filepath.Join(stageAuditDir, "tmp"),
	}
	for _, d := range []string{
		p.dirs.challengeSrc, p.dirs.challengeOlean, p.dirs.challengeTmp,
		p.dirs.solSrc, p.dirs.solChallengeRO, p.dirs.solOlean, p.dirs.solTmp,
		p.dirs.auditSrc, p.dirs.auditOlean, p.dirs.auditTmp,
	} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			return err
		}
	}
	return nil
}

func (p *verifyPipeline) prepareToolchainAndSandbox() *verifyReject {
	// P0-1: Mandatory Linux kernel sandbox (minimal-root bwrap) — fail closed if missing.
	var err error
	if p.bwrapBin, err = resolveBwrapBin(p.opts.BwrapPath); err != nil {
		return &verifyReject{code: "SANDBOX_ERROR", detail: err.Error(), err: err}
	}
	if p.leanRoot, err = FindLeanRoot(p.opts.LeanRoot); err != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
	}
	if p.opts.ReceiptPath != "" {
		if err := ensurePathsDisjoint(p.opts.ReceiptPath, p.leanRoot, "LeanRoot", false); err != nil {
			p.receiptWritable = false
			return &verifyReject{code: "FORBIDDEN_CONSTRUCT", detail: err.Error(), err: err}
		}
	}
	p.leanBin, p.checkerBin, p.toolchainDir, err = resolveToolchainBins(p.leanRoot)
	if err != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
	}
	if err := p.createWorkspace(); err != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
	}
	if p.toolchainDir != "" {
		p.toolchainRO = []string{p.toolchainDir}
	}
	verOut, verr := runSandboxedTool(p.ctx, p.bwrapBin, sandboxSpec{
		WorkRoot: p.workRoot,
		WorkDir:  p.dirs.challengeTmp,
		TmpDir:   p.dirs.challengeTmp,
		ROBind:   p.toolchainRO,
		RWBind:   []string{p.dirs.challengeTmp},
	}, p.leanBin, "--version")
	if verr != nil {
		return &verifyReject{code: "SANDBOX_ERROR", detail: fmt.Sprintf("bwrap sandbox probe failed: %s", strings.TrimSpace(verOut)), err: verr}
	}
	p.receipt.LeanVersion = strings.TrimSpace(verOut)
	p.receipt.SandboxEnforced = true
	p.receipt.SandboxBackend = sandboxBackendBwrap
	return nil
}

func (p *verifyPipeline) compileChallengeStage() *verifyReject {
	// STAGE 1: Compile immutable Challenge.lean inside minimal-root bwrap.
	challengeLeanPath, sysroot, mathlibDirs, err := buildLeanPath(p.ctx, p.bwrapBin, p.leanBin, p.toolchainDir, p.leanRoot, p.workRoot, []string{p.dirs.challengeOlean}, p.dirs.challengeTmp)
	if err != nil {
		code, detail := classifySandboxedFailure("Challenge.lean leanpath", err.Error(), err)
		return &verifyReject{code: code, detail: detail, err: err}
	}
	baseLeanRO := append(append([]string{}, p.toolchainRO...), mathlibDirs...)
	stageChallengeFile := filepath.Join(p.dirs.challengeSrc, "Challenge.lean")
	if p.refutation {
		err = writeFileAtomicRoot(stageChallengeFile, p.challengeBytes, 0444, "refutation challenge")
	} else {
		stageChallengeFile, err = p.authorized.MaterializeImmutableTarget(p.dirs.challengeSrc)
	}
	if err != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
	}
	p.dirs.challengeSrc = filepath.Dir(stageChallengeFile)
	trustedChallengeOlean := filepath.Join(p.dirs.challengeOlean, "Challenge.olean")
	if out, cerr := runSandboxedTool(p.ctx, p.bwrapBin, sandboxSpec{
		WorkRoot: p.workRoot,
		WorkDir:  p.dirs.challengeSrc,
		TmpDir:   p.dirs.challengeTmp,
		LeanPath: challengeLeanPath,
		Sysroot:  sysroot,
		ROBind:   append(append([]string{}, baseLeanRO...), p.dirs.challengeSrc),
		RWBind:   []string{p.dirs.challengeOlean, p.dirs.challengeTmp},
	}, p.leanBin, "--root="+p.dirs.challengeSrc, "-o", trustedChallengeOlean, stageChallengeFile); cerr != nil {
		code, detail := classifySandboxedFailure("Challenge.lean", out, cerr)
		return &verifyReject{code: code, detail: detail, err: cerr}
	}
	trustedBytes, _, err := readRegularFileNoFollow(trustedChallengeOlean, maxOleanBytes, "Challenge.olean")
	if err != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: fmt.Sprintf("read trusted Challenge.olean: %v", err), err: err}
	}
	p.trustedChallengeOlean = trustedBytes
	p.trustedChallengeOleanHash = sha256Hex(trustedBytes)
	return nil
}

// Compile the expected type before Solution exists. Neither the compiler nor
// the candidate gets write access to the copy read by the auditor. Bind the
// compiled obligation to the exact original stub, including imports and levels.
func (p *verifyPipeline) compileExpectedStage() *verifyReject {
	d := p.dirs
	stub := p.helper.ExpectedType
	in := filepath.Join(d.challengeSrc, "V6Expected.lean")
	out := filepath.Join(d.challengeOlean, "V6Expected.olean")
	src := string(stub) + "\ndef _root_.V6ExpectedSource : String := " + strconv.Quote(string(stub)) + "\n"
	if err := writeFileAtomicRoot(in, []byte(src), 0444, "expected type"); err != nil {
		return &verifyReject{code: "COMPILE_ERROR", err: err}
	}
	path, sysroot, libs, err := buildLeanPath(p.ctx, p.bwrapBin, p.leanBin, p.toolchainDir, p.leanRoot, p.workRoot, []string{d.challengeOlean}, d.challengeTmp)
	if err != nil {
		code, detail := classifySandboxedFailure("expected type leanpath", err.Error(), err)
		return &verifyReject{code: code, detail: detail, err: err}
	}
	spec := sandboxSpec{WorkRoot: p.workRoot, WorkDir: d.challengeSrc, TmpDir: d.challengeTmp,
		LeanPath: path, Sysroot: sysroot, ROBind: append(append(libs, p.toolchainRO...), d.challengeSrc),
		RWBind: []string{d.challengeOlean, d.challengeTmp}}
	log, err := runSandboxedTool(p.ctx, p.bwrapBin, spec, p.leanBin, "--root="+d.challengeSrc, "-o", out, in)
	if err != nil || strings.Contains(log, "declaration uses 'sorry'") {
		code, detail := classifySandboxedFailure("expected type", log, err)
		return &verifyReject{code: code, detail: detail, err: err}
	}
	if err := copyFileStrict(out, filepath.Join(d.auditSrc, "V6Expected.olean"), 0444); err != nil {
		return &verifyReject{code: "COMPILE_ERROR", err: err}
	}
	if err := writeFileAtomicRoot(filepath.Join(d.auditSrc, "V6Expected.lean"), stub, 0444, "expected type"); err != nil {
		return &verifyReject{code: "COMPILE_ERROR", err: err}
	}
	return nil
}

func (p *verifyPipeline) stageSolutionSources() *verifyReject {
	if err := writeFileAtomicRoot(filepath.Join(p.dirs.solChallengeRO, "Challenge.lean"), p.challengeBytes, 0o444, "ro_challenge_lean"); err != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
	}
	if err := writeFileAtomicRoot(filepath.Join(p.dirs.solChallengeRO, "Challenge.olean"), p.trustedChallengeOlean, 0o444, "ro_challenge_olean"); err != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
	}
	if err := os.Chmod(p.dirs.solChallengeRO, 0o555); err != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
	}
	for _, mod := range p.order {
		ent := p.byMod[mod]
		dst := filepath.Join(p.dirs.solSrc, ent.stageRel)
		if err := writeFileAtomicRoot(dst, []byte(ent.content), 0o444, ent.stageRel); err != nil {
			return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
		}
	}
	return nil
}

func (p *verifyPipeline) compileSolutionStage() *verifyReject {
	// STAGE 2: Compile untrusted Solution/ inside minimal-root bwrap.
	if rej := p.stageSolutionSources(); rej != nil {
		return rej
	}
	// ro_challenge appears BEFORE solOleanDir so untrusted Solution cannot shadow Challenge.olean.
	solLeanPath, solSysroot, solMathlibDirs, err := buildLeanPath(p.ctx, p.bwrapBin, p.leanBin, p.toolchainDir, p.leanRoot, p.workRoot, []string{p.dirs.solChallengeRO, p.dirs.solOlean}, p.dirs.solTmp)
	if err != nil {
		code, detail := classifySandboxedFailure("Solution leanpath", err.Error(), err)
		return &verifyReject{code: code, detail: detail, err: err}
	}
	solBaseRO := append(append([]string{}, p.toolchainRO...), solMathlibDirs...)
	compilerSorryWarnings := 0
	for _, mod := range p.order {
		ent := p.byMod[mod]
		dst := filepath.Join(p.dirs.solSrc, ent.stageRel)
		olean := filepath.Join(p.dirs.solOlean, strings.ReplaceAll(mod, ".", string(filepath.Separator))+".olean")
		if err := os.MkdirAll(filepath.Dir(olean), 0o755); err != nil {
			return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
		}
		out, cerr := runSandboxedTool(p.ctx, p.bwrapBin, sandboxSpec{
			WorkRoot: p.workRoot,
			WorkDir:  p.dirs.solSrc,
			TmpDir:   p.dirs.solTmp,
			LeanPath: solLeanPath,
			Sysroot:  solSysroot,
			ROBind:   append(append([]string{}, solBaseRO...), p.dirs.solSrc, p.dirs.solChallengeRO),
			RWBind:   []string{p.dirs.solOlean, p.dirs.solTmp},
		}, p.leanBin, "--root="+p.dirs.solSrc, "-o", olean, dst)
		if strings.Contains(out, "declaration uses 'sorry'") {
			compilerSorryWarnings += strings.Count(out, "declaration uses 'sorry'")
		}
		if cerr != nil {
			code, detail := classifySandboxedFailure(mod, out, cerr)
			return &verifyReject{code: code, detail: detail, err: cerr}
		}
	}
	if compilerSorryWarnings > p.receipt.SorryCount {
		p.receipt.SorryCount = compilerSorryWarnings
	}
	return nil
}

func (p *verifyPipeline) stageAuditOleans() *verifyReject {
	auditChallengeOlean := filepath.Join(p.dirs.auditOlean, "Challenge.olean")
	if err := writeFileAtomicRoot(auditChallengeOlean, p.trustedChallengeOlean, 0o444, "audit_challenge_olean"); err != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
	}
	for _, mod := range p.order {
		if strings.EqualFold(mod, "Challenge") {
			return &verifyReject{code: "FORBIDDEN_CONSTRUCT", detail: "solution module shadows Challenge"}
		}
		relOlean := strings.ReplaceAll(mod, ".", string(filepath.Separator)) + ".olean"
		srcOlean := filepath.Join(p.dirs.solOlean, relOlean)
		dstOlean := filepath.Join(p.dirs.auditOlean, relOlean)
		if err := copyFileStrict(srcOlean, dstOlean, 0o444); err != nil {
			if strings.Contains(err.Error(), "symlink") {
				return &verifyReject{code: "FORBIDDEN_CONSTRUCT", detail: fmt.Sprintf("symlinked %s olean artifact forbidden: %v", mod, err), err: err}
			}
			return &verifyReject{code: "COMPILE_ERROR", detail: fmt.Sprintf("stage %s olean into audit dir: %v", mod, err), err: err}
		}
	}
	return nil
}

func (p *verifyPipeline) handleAuditorOutcome(auditOut string, auditErr error) *verifyReject {
	if auditErr != nil && isOutputLimitError(auditErr) {
		return &verifyReject{code: "COMPILE_ERROR", detail: "output_limit_exceeded", err: auditErr}
	}
	if auditErr != nil && isSandboxError(auditErr) {
		return &verifyReject{code: "SANDBOX_ERROR", detail: fmt.Sprintf("auditor sandbox failure: %s", strings.TrimSpace(auditOut)), err: auditErr}
	}
	if rejectCode, rejectDetail := parseReject(auditOut); rejectCode != "" {
		if rejectCode == "SORRY_DETECTED" && p.receipt.SorryCount == 0 {
			p.receipt.SorryCount = 1
		}
		return &verifyReject{code: rejectCode, detail: rejectDetail}
	}
	if auditErr != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: fmt.Sprintf("auditor failed: %s", strings.TrimSpace(auditOut)), err: auditErr}
	}
	if p.helper != nil {
		return p.applyHelperAuditOK(auditOut)
	}
	return p.applyAuditOK(auditOut)
}

func (p *verifyPipeline) applyHelperAuditOK(out string) *verifyReject {
	prefix := "V6_HELPER_AUDIT_OK|decl=" + p.helper.Decl + "|axioms="
	list, ok := strings.CutPrefix(strings.TrimSpace(out), prefix)
	if !ok || p.receipt.SorryCount != 0 {
		return &verifyReject{code: "COMPILE_ERROR", detail: "missing or invalid clean helper audit"}
	}
	if list != "" {
		p.receipt.Axioms = strings.Split(list, ",")
		for _, ax := range p.receipt.Axioms {
			if ax != "propext" && ax != "Classical.choice" && ax != "Quot.sound" {
				return &verifyReject{code: "UNAPPROVED_AXIOM", detail: "invalid helper axiom"}
			}
		}
	}
	p.receipt.ResolvedProofDecl, p.receipt.ResolvedGoalDecl = p.helper.Decl, "V6Expected"
	p.receipt.ComparatorPass = true
	return nil
}

func (p *verifyPipeline) applyAuditOK(auditOut string) *verifyReject {
	proofDecl, goalDecl, axioms, ok := parseAuditOK(auditOut)
	if !ok {
		return &verifyReject{code: "COMPILE_ERROR", detail: fmt.Sprintf("missing V6_AUDIT_OK marker in output: %s", strings.TrimSpace(auditOut))}
	}
	if proofDecl == "" || goalDecl == "" {
		return &verifyReject{code: "COMPILE_ERROR", detail: fmt.Sprintf("V6_AUDIT_OK missing resolved declaration names: %s", strings.TrimSpace(auditOut))}
	}
	p.receipt.ResolvedProofDecl = proofDecl
	p.receipt.ResolvedGoalDecl = goalDecl
	if p.receipt.ChallengeDecl == "" {
		p.receipt.ChallengeDecl = goalDecl
	}
	p.receipt.Axioms = axioms
	p.receipt.ComparatorPass = true
	if p.receipt.SorryCount > 0 {
		return &verifyReject{code: "SORRY_DETECTED", detail: "sorry/admit detected in solution compilation"}
	}
	return nil
}

func (p *verifyPipeline) runLeanCheckerStage(auditSpec sandboxSpec) *verifyReject {
	// Independent kernel replay via leanchecker inside minimal-root bwrap against read-only stage_audit/olean.
	checkMods := append([]string{"Challenge"}, p.order...)
	if p.refutation {
		// The fixed Challenge is an empty comment (no declarations to replay).
		// leanchecker walks the entire Mathlib tree once per target.
		checkMods = p.order
		// initSearchPath appends the sysroot itself. Avoid a duplicate full scan,
		// and resolve the largest dependency first (never before the audit root).
		paths := filepath.SplitList(auditSpec.LeanPath)
		paths = paths[:len(paths)-1]
		for i, path := range paths {
			if i > 1 && strings.Contains(path, "/packages/mathlib/") {
				paths[1], paths[i] = paths[i], paths[1]
				break
			}
		}
		auditSpec.LeanPath = strings.Join(paths, string(os.PathListSeparator))
	}
	if out, lerr := runSandboxedTool(p.ctx, p.bwrapBin, auditSpec, p.checkerBin, checkMods...); lerr != nil {
		if isOutputLimitError(lerr) {
			return &verifyReject{code: "COMPILE_ERROR", detail: "output_limit_exceeded", err: lerr}
		}
		if isSandboxError(lerr) {
			return &verifyReject{code: "SANDBOX_ERROR", detail: fmt.Sprintf("leanchecker sandbox failure on %v: %s", checkMods, strings.TrimSpace(out)), err: lerr}
		}
		return &verifyReject{code: "LEANCHECKER_FAILED", detail: fmt.Sprintf("leanchecker failed on %v: %s", checkMods, strings.TrimSpace(out)), err: lerr}
	}
	auditChallengeOlean := filepath.Join(p.dirs.auditOlean, "Challenge.olean")
	if afterBytes, _, rerr := readRegularFileNoFollow(auditChallengeOlean, maxOleanBytes, "audit_challenge_olean"); rerr != nil || sha256Hex(afterBytes) != p.trustedChallengeOleanHash {
		return &verifyReject{code: "FORBIDDEN_CONSTRUCT", detail: "immutable Challenge.olean integrity check failed", err: rerr}
	}
	return nil
}

func (p *verifyPipeline) runAuditStage() *verifyReject {
	// STAGE 3: Copy ONLY the original immutable Challenge.olean plus expected Solution/*.olean
	// artifacts into fresh stage_audit/, then run the standalone pure-data auditor.lean
	// (ZERO import of Challenge/Solution; Lean.importModules loadExts := false) and leanchecker
	// inside minimal-root bwrap with stage_audit/olean mounted READ-ONLY.
	if rej := p.stageAuditOleans(); rej != nil {
		return rej
	}
	auditLeanPath, auditSysroot, auditMathlibDirs, err := buildLeanPath(p.ctx, p.bwrapBin, p.leanBin, p.toolchainDir, p.leanRoot, p.workRoot, []string{p.dirs.auditOlean}, p.dirs.auditTmp)
	if err != nil {
		code, detail := classifySandboxedFailure("Audit leanpath", err.Error(), err)
		return &verifyReject{code: code, detail: detail, err: err}
	}
	auditBaseRO := append(append([]string{}, p.toolchainRO...), auditMathlibDirs...)
	stageAuditFile := filepath.Join(p.dirs.auditSrc, "auditor.lean")
	if err := writeFileAtomicRoot(stageAuditFile, []byte(auditorSource), 0o444, "auditor.lean"); err != nil {
		return &verifyReject{code: "COMPILE_ERROR", detail: err.Error(), err: err}
	}
	auditSpec := sandboxSpec{
		WorkRoot: p.workRoot,
		WorkDir:  p.dirs.auditSrc,
		TmpDir:   p.dirs.auditTmp,
		LeanPath: auditLeanPath,
		Sysroot:  auditSysroot,
		ROBind:   append(append([]string{}, auditBaseRO...), p.dirs.auditSrc, p.dirs.auditOlean),
		RWBind:   []string{p.dirs.auditTmp},
	}
	auditArgs := []string{"--run", stageAuditFile}
	if p.helper != nil {
		auditArgs = append(auditArgs, "--helper-mode", "--decl", p.helper.Decl,
			"--expected-type-file", filepath.Join(p.dirs.auditSrc, "V6Expected.lean"))
	} else {
		auditArgs = append(auditArgs, "--target", p.opts.TargetDecl, "--challenge-decl", p.opts.ChallengeDecl)
	}
	auditArgs = append(auditArgs, "--solution-mods", strings.Join(p.order, ","),
		"--lean-path", auditLeanPath, "--sysroot", auditSysroot)
	auditOut, auditErr := runSandboxedTool(p.ctx, p.bwrapBin, auditSpec, p.leanBin, auditArgs...)
	if rej := p.handleAuditorOutcome(auditOut, auditErr); rej != nil {
		return rej
	}
	return p.runLeanCheckerStage(auditSpec)
}

// VerifyHelper verifies a single self-contained module. As with Verify, success
// requires both the pure-data auditor and independent sandboxed kernel replay.
func VerifyHelper(ctx context.Context, h HelperOptions) (Receipt, error) {
	if h.Options.Timeout <= 0 {
		h.Options.Timeout = 4 * time.Minute
	}
	return verifyHelper(ctx, h, false)
}

// Only the canonical, single-declaration module is an expected type. Never
// locate the declaration by searching arbitrary Lean text (including comments).
func refutationStatement(module string) (string, bool) {
	header, decl, ok := strings.Cut(module, "\n\n")
	if !ok {
		return "", false
	}
	for line := range strings.SplitSeq(header, "\n") {
		name, ok := strings.CutPrefix(line, "import ")
		if !ok || !validTargetDeclRe.MatchString(name) {
			return "", false
		}
	}
	body, ok := strings.CutPrefix(decl, "def V6Expected : Prop := ¬ (")
	statement, closed := strings.CutSuffix(body, ")\n")
	if !ok || !closed || strings.TrimSpace(statement) == "" || strings.ContainsAny(statement, "\r\n;\"`«»#@\x00") || strings.Contains(statement, "--") || strings.Contains(statement, "/-") || strings.Contains(statement, ":=") {
		return "", false
	}
	depth := 0
	for _, c := range statement {
		switch c {
		case '(':
			depth++
		case ')':
			depth--
			if depth < 0 {
				return "", false
			}
		}
	}
	return statement, depth == 0
}

// VerifyRefutation audits a standalone negation in a fresh, fixed challenge.
func VerifyRefutation(ctx context.Context, o RefutationOptions) (Receipt, error) {
	if len(o.Source) > 64<<10 || len(o.ExpectedType) > 64<<10 {
		return Receipt{Status: "rejected", FailureCode: "COMPILE_ERROR"}, errors.New("oversized replay source")
	}
	o.ExpectedType = bytes.Clone(o.ExpectedType)
	statement, ok := refutationStatement(string(o.ExpectedType))
	if !ok || sha256Hex([]byte(statement)) != o.StatementSHA256 || o.Slug != "ar_refute_"+o.StatementSHA256[:8] || o.Decl != "Solution.Vault."+o.Slug+".refutation" || o.Timeout <= 0 || o.MaxCPUSeconds <= 0 || o.MaxASBytes <= 0 {
		return Receipt{Status: "rejected", FailureCode: "STATEMENT_DRIFT"}, errors.New("invalid refutation identity, size or limits")
	}
	ctx = context.WithValue(ctx, replayLimitsKey{}, replayLimits{o.MaxCPUSeconds, o.MaxASBytes})
	return verifyHelper(ctx, HelperOptions{Options: Options{LeanRoot: o.LeanRoot, Timeout: o.Timeout, ChallengePath: "Challenge.lean"}, Slug: o.Slug, Decl: o.Decl, Source: o.Source, ExpectedType: o.ExpectedType}, true)
}

func verifyHelper(ctx context.Context, h HelperOptions, refutation bool) (Receipt, error) {
	ctx, cancel := context.WithTimeout(ctx, h.Options.Timeout)
	defer cancel()
	h.Options.ReceiptPath, h.Options.SolutionPath = "", ""
	p := newVerifyPipeline(ctx, h.Options, time.Now())
	defer p.cleanupWorkspace()
	p.helper = &h
	p.refutation = refutation
	p.receipt.SchemaVersion = "ar-v6.helper-audit.v1"
	p.receipt.TargetDecl = h.Decl
	for _, stage := range []func() *verifyReject{p.prepareHelper, p.screenStaticAndOrder,
		p.prepareToolchainAndSandbox, p.compileChallengeStage, p.compileExpectedStage,
		p.compileSolutionStage, p.runAuditStage} {
		if rej := stage(); rej != nil {
			return p.finishReject(rej)
		}
	}
	p.receipt.LeancheckerPass, p.receipt.Status = true, "verified"
	return p.finalize("", "", nil)
}

// Verify runs the full Zero-Drift Mathlib Lean 4 verification pipeline with
// unconditional pre-compilation static screening on both Challenge and Solution,
// FD-pinned O_NOFOLLOW I/O, input/output overlap & hardlink protection,
// minimal-root Linux kernel sandboxing (bwrap), 3-stage directory isolation,
// and a standalone Lean.importModules (loadExts := false) auditor.
func Verify(ctx context.Context, opts Options) (Receipt, error) {
	start := time.Now()
	if opts.Timeout <= 0 {
		opts.Timeout = 4 * time.Minute
	}
	ctx, cancel := context.WithTimeout(ctx, opts.Timeout)
	defer cancel()

	p := newVerifyPipeline(ctx, opts, start)
	defer p.cleanupWorkspace()

	stages := []func() *verifyReject{
		p.validateOptionsAndSymlinks,
		p.statChallengeInput,
		p.authorizeAndCollect,
		p.screenStaticAndOrder,
		p.prepareToolchainAndSandbox,
		p.compileChallengeStage,
		p.compileSolutionStage,
		p.runAuditStage,
	}
	for _, stage := range stages {
		if rej := stage(); rej != nil {
			return p.finishReject(rej)
		}
	}

	p.receipt.LeancheckerPass = true
	p.receipt.Status = "verified"
	p.receipt.FailureCode = ""
	p.receipt.ElapsedMS = time.Since(start).Milliseconds()
	if p.receiptWritable {
		if err := writeReceipt(opts.ReceiptPath, p.receipt); err != nil {
			return p.receipt, err
		}
	}
	return p.receipt, nil
}

func parseReject(out string) (code, detail string) {
	for _, line := range strings.Split(out, "\n") {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, "V6_REJECT:") {
			rest := strings.TrimPrefix(line, "V6_REJECT:")
			parts := strings.SplitN(rest, ":", 2)
			if len(parts) == 2 {
				return parts[0], parts[1]
			}
			return parts[0], rest
		}
	}
	return "", ""
}

func parseAuditOK(out string) (proofDecl, goalDecl string, axioms []string, ok bool) {
	for _, line := range strings.Split(out, "\n") {
		line = strings.TrimSpace(line)
		if !strings.HasPrefix(line, "V6_AUDIT_OK|") {
			continue
		}
		fields := strings.Split(strings.TrimPrefix(line, "V6_AUDIT_OK|"), "|")
		axioms = []string{}
		for _, f := range fields {
			if v, has := strings.CutPrefix(f, "proof="); has {
				proofDecl = v
			} else if v, has := strings.CutPrefix(f, "goal="); has {
				goalDecl = v
			} else if v, has := strings.CutPrefix(f, "axioms="); has && v != "" {
				axioms = strings.Split(v, ",")
			}
		}
		return proofDecl, goalDecl, axioms, true
	}
	return "", "", nil, false
}
