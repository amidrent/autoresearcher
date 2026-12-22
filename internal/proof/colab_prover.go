package proof

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"syscall"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
)

var (
	errColabCLI        = errors.New("Colab command failed")
	errCapacity503     = errors.New("Colab assignment HTTP 503")
	errGenerationBound = errors.New("Colab generation reached a worker limit")
	generationLimit    = regexp.MustCompile(`(?i)prompt exceeds max_model_len|\b(?:timed out|timeouterror|execution timeout)\b`)
	assignmentEndpoint = regexp.MustCompile(`(?i)(?:^|[\s:('"]|https://colab\.research\.google\.com)/tun/m/assign(?:[?\s:,'"]|$)`)
	capacityStatus     = regexp.MustCompile(`(?i)\b(?:HTTP(?:/[0-9.]+)?\s+503|503\s+(?:server error|service unavailable)|status(?: code)?[: =]+503|service\s+unavailable)\b`)
	conflictingCLI     = regexp.MustCompile(`(?i)/oauth|/auth|/token|/userinfo|accounts\.google\.com|googleapis\.com/drive|assigned|connected|endpoint\s*:|runtime_id|kernel\s+ready|unauthorized|forbidden`)
	httpStatus         = regexp.MustCompile(`(?i)\b(?:HTTP(?:/[0-9.]+)?\s+|status(?: code)?[: =]+)(\d{3})\b`)
	requestBreak       = regexp.MustCompile(`\n\s*\n`)
)

func isAssignmentCapacity503(raw []byte) bool {
	if len(raw) > 64<<10 || conflictingCLI.Match(raw) {
		return false
	}
	for _, status := range httpStatus.FindAllSubmatch(raw, -1) {
		if string(status[1]) != "503" {
			return false
		}
	}
	// Ignore unrelated paragraphs (e.g. a CLI update banner), but never
	// combine the endpoint of one request with a status from another.
	for _, part := range requestBreak.Split(string(raw), -1) {
		endpoint := assignmentEndpoint.FindStringIndex(part)
		if endpoint == nil {
			continue
		}
		for _, status := range capacityStatus.FindAllStringIndex(part, -1) {
			if status[0]-endpoint[1] <= 400 && endpoint[0]-status[1] <= 400 {
				return true
			}
		}
	}
	return false
}

type ColabUsage struct {
	BalanceMCU, UsageRateMCU int64
	ActiveAssignments        int
}

// Never round a balance up, nor a rate down. Reject values outside the
// fixed-point domain rather than letting a CLI decimal wrap around int64.
func parseMCU(s string, rate bool) (int64, error) {
	whole, frac, _ := strings.Cut(s, ".")
	n, err := strconv.ParseInt(whole, 10, 64)
	if err != nil || n < 0 || n > maxColabMCU/1000 {
		return 0, ErrInvalid
	}
	frac += "000"
	f, err := strconv.ParseInt(frac[:3], 10, 64)
	if err != nil {
		return 0, ErrInvalid
	}
	if rate && strings.Trim(frac[3:], "0") != "" {
		f++
	}
	return n*1000 + f, nil
}

func cliLines(raw []byte, t ColabTransport) []string {
	var lines []string
next:
	for line := range strings.SplitSeq(string(raw), "\n") {
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		for _, prefix := range t.BannerPrefixes {
			if strings.HasPrefix(line, prefix) {
				continue next
			}
		}
		lines = append(lines, line)
	}
	return lines
}

func parseColabUsage(raw []byte, t ColabTransport) (ColabUsage, error) {
	var u ColabUsage
	fields := make([]string, 3)
	for _, line := range cliLines(raw, t) {
		matched := false
		for i, pattern := range []string{t.UsageBalanceRegex, t.UsageRateRegex, t.UsageAssignmentsRegex} {
			match := regexp.MustCompile("^(?:" + pattern + ")$").FindStringSubmatch(line)
			if match == nil {
				continue
			}
			if fields[i] != "" {
				return u, ErrInvalid
			}
			fields[i], matched = match[1], true
		}
		if !matched {
			return u, ErrInvalid
		}
	}
	var err error
	if u.BalanceMCU, err = parseMCU(fields[0], false); err != nil {
		return u, err
	}
	if u.UsageRateMCU, err = parseMCU(fields[1], true); err != nil || u.UsageRateMCU > maxColabRate {
		return u, ErrInvalid
	}
	u.ActiveAssignments, err = strconv.Atoi(fields[2])
	if err != nil || u.ActiveAssignments < 0 {
		return u, ErrInvalid
	}
	return u, nil
}

func sessionAbsent(raw []byte, t ColabTransport, name string) bool {
	lines := cliLines(raw, t)
	if len(lines) == 1 && strings.TrimPrefix(lines[0], "[colab] ") == t.SessionsEmptyMarker {
		return true
	}
	re := regexp.MustCompile(t.SessionsActiveRegex)
	for _, line := range lines {
		match := re.FindStringSubmatch(line)
		// An unmatched server endpoint may be the result of an ambiguous new.
		if len(match) < 2 || match[1] == name || match[1] == "?" {
			return false
		}
	}
	return len(lines) > 0
}

func (c *ColabCUController) command(ctx context.Context, op string, args ...string) ([]byte, error) {
	t := c.matrix.Transport.SubcommandTimeoutsSec
	sec := map[string]int64{"usage": t.Usage, "sessions": t.Sessions, "new": t.New, "upload": t.Upload, "exec_init": t.ExecInit, "exec_generate": t.ExecGenerate, "download": t.Download, "stop": t.Stop}[op]
	if sec <= 0 {
		return nil, ErrInvalid
	}
	ctx, cancel := context.WithTimeout(ctx, time.Duration(sec)*time.Second)
	defer cancel()
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	generating := op == "exec_generate"
	if strings.HasPrefix(op, "exec_") {
		op = "exec"
	}
	var raw []byte
	var err error
	if c.invoke != nil {
		raw, err = c.invoke(ctx, op, args...)
	} else {
		raw, err = c.runCLI(ctx, op, args...)
	}
	if generating && (errors.Is(ctx.Err(), context.DeadlineExceeded) || errors.Is(err, context.DeadlineExceeded) ||
		err != nil && generationLimit.Match(raw)) {
		return nil, errGenerationBound
	}
	if ctx.Err() != nil {
		return nil, ctx.Err()
	}
	if err != nil {
		if op == "new" && isAssignmentCapacity503(raw) {
			return nil, errCapacity503
		}
		// CLI diagnostics can contain credentials or local paths.
		return nil, fmt.Errorf("%w: %s", errColabCLI, op)
	}
	return raw, nil
}

func (c *ColabCUController) runCLI(ctx context.Context, op string, args ...string) ([]byte, error) {
	path := c.opts.ColabBinary
	if !filepath.IsAbs(path) || filepath.Clean(path) != path {
		return nil, ErrUnsafePath
	}
	parent, err := pinDir(filepath.Dir(path), false, true)
	if err != nil {
		return nil, err
	}
	defer parent.Close()
	f, err := parent.openRegular(filepath.Base(path), os.O_RDONLY, 0)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	st, err := f.Stat()
	if err != nil || st.Mode().Perm()&0022 != 0 || st.Mode().Perm()&0111 == 0 {
		return nil, ErrUnsafePath
	}
	c.pinOnce.Do(func() { c.binary = st })
	if !os.SameFile(st, c.binary) || st.Sys().(*syscall.Stat_t).Ctim != c.binary.Sys().(*syscall.Stat_t).Ctim {
		return nil, ErrUnsafePath
	}
	home := os.Getenv("HOME")
	if home == "" {
		home, err = ownerHomeDir(strconv.Itoa(os.Geteuid()))
		if err != nil {
			return nil, err
		}
	}
	ctx, cancel := context.WithCancel(ctx)
	defer cancel()
	cmd := exec.CommandContext(ctx, "/proc/self/fd/3", append([]string{op}, args...)...)
	cmd.ExtraFiles = []*os.File{f}
	cmd.Env = []string{"PATH=/usr/local/bin:/usr/bin:/bin", "LANG=C.UTF-8", "PYTHONNOUSERSITE=1", "HOME=" + home}
	for key, v := range c.matrix.Transport.AssignEnv {
		cmd.Env = append(cmd.Env, key+"="+v)
	}
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true, Pdeathsig: syscall.SIGKILL}
	cmd.Cancel = func() error { return syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL) }
	cmd.WaitDelay = time.Second
	out := &toolOutput{remaining: toolLimit, cancel: cancel}
	cmd.Stdout, cmd.Stderr = outputStream{out, true}, outputStream{out, true}
	err = cmd.Run()
	if out.overflow || parent.checkFile(f, filepath.Base(path)) != nil {
		return nil, ErrUnsafePath
	}
	return out.stdout.Bytes(), err
}

func (c *ColabCUController) usage(ctx context.Context) (ColabUsage, error) {
	raw, err := c.command(ctx, "usage")
	if err != nil {
		return ColabUsage{}, err
	}
	return parseColabUsage(raw, c.matrix.Transport)
}

func (c *ColabCUController) sessions(ctx context.Context) ([]byte, error) {
	return c.command(ctx, "sessions")
}

func (c *ColabCUController) stop(name string) error {
	if !sessionPattern.MatchString(name) {
		return ErrInvalid
	}
	// Never inherit cancellation or a paid-work deadline for teardown.
	ctx, cancel := context.WithTimeout(context.Background(), 90*time.Second)
	defer cancel()
	_, _ = c.command(ctx, "stop", "-s", name)
	raw, err := c.sessions(ctx)
	if err != nil || !sessionAbsent(raw, c.matrix.Transport, name) {
		return ErrOrphanSessionUnconfirmed
	}
	return nil
}

func (s *colabSession) batchSize() int {
	if s.c.opts.Problem.Mode == admission.Moonshot {
		return s.model.SamplingDefaults.PassNMoonshot
	}
	return s.model.SamplingDefaults.PassNStandard
}

func (s *colabSession) initKernel(script []byte) (string, error) {
	if digest(script) != ColabWorkerScriptSHA256 {
		return "", ErrInvalid
	}
	family, err := ColabPromptFamily(s.model.HFRepo)
	if err != nil {
		return "", err
	}
	policy, cfg := s.c.matrix.CUPolicy, s.model.SamplingDefaults
	// Closed numeric/string projection only. No run, branch, secret, prompt
	// or user-assigned identifier is interpolated into executable code.
	config, err := novelty.Canonical(map[string]any{
		"prompt_family": family,
		"gpu":           s.identity.GPU, "repo": s.model.HFRepo, "revision": s.model.HFRevisionSHA, "model_len": s.model.DefaultMaxModelLen,
		"idle": policy.RemoteIdleSelfDestructSec, "wall": policy.RemoteWallSelfDestructSec,
		"sampling": map[string]any{"n": s.batchSize(), "temperature": cfg.Temperature, "top_p": cfg.TopP, "top_k": cfg.TopK, "max_tokens": cfg.MaxTokens},
	})
	if err != nil {
		return "", err
	}
	body := append(append([]byte("AR_CONFIG = "), config...), '\n')
	body = append(body, script...)
	dir, err := os.MkdirTemp("", "ar-kernel-")
	if err != nil {
		return "", err
	}
	defer os.RemoveAll(dir)
	file := filepath.Join(dir, "init.py")
	if err := os.WriteFile(file, body, 0600); err != nil {
		return "", err
	}
	execInitTimeout := strconv.FormatInt(s.c.matrix.Transport.SubcommandTimeoutsSec.ExecInit, 10)
	raw, err := s.c.command(s.ctx, "exec_init", "-s", s.identity.SessionName, "--timeout", execInitTimeout, "-f", file)
	if err != nil {
		return "", err
	}
	var mode string
	for _, line := range cliLines(raw, s.c.matrix.Transport) {
		if v, ok := strings.CutPrefix(line, "AR_READY:"); ok {
			if mode != "" || !oneOf(v, "fp8_per_tensor", "bfloat16", "float16") {
				return "", ErrInvalid
			}
			mode = v
		}
	}
	if colabRate(s.model.HFRepo, s.model.HFRevisionSHA, s.identity.GPU, mode) == 0 {
		return "", ErrInvalid
	}
	return mode, nil
}

func (s *colabSession) generate(ctx context.Context, raw []byte) ([]string, error) {
	dir, err := os.MkdirTemp("", "ar-generate-")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(dir)
	d, err := PinDir(dir)
	if err != nil {
		return nil, err
	}
	defer d.Close()
	if err := d.WriteImmutable("in.json", raw); err != nil {
		return nil, err
	}
	if err := d.WriteImmutable("generate.py", []byte("generate(AR_STATE)\n")); err != nil {
		return nil, err
	}
	name := s.identity.SessionName
	if _, err := s.c.command(ctx, "upload", "-s", name, filepath.Join(dir, "in.json"), "/content/ar-input.json"); err != nil {
		return nil, err
	}
	execGenTimeout := strconv.FormatInt(s.c.matrix.Transport.SubcommandTimeoutsSec.ExecGenerate, 10)
	if _, err := s.c.command(ctx, "exec_generate", "-s", name, "--timeout", execGenTimeout, "-f", filepath.Join(dir, "generate.py")); err != nil {
		return nil, err
	}
	if _, err := s.c.command(ctx, "download", "-s", name, "/content/ar-output.json", filepath.Join(dir, "out.json")); err != nil {
		return nil, err
	}
	data, err := d.ReadFile("out.json", 8<<20)
	if err != nil {
		return nil, err
	}
	var out struct {
		PromptSHA256 string   `json:"prompt_sha256"`
		Candidates   []string `json:"candidates"`
	}
	if novelty.Decode(bytes.TrimSpace(data), &out) != nil || out.PromptSHA256 != digest(raw) || len(out.Candidates) != s.batchSize() {
		return nil, ErrInvalid
	}
	return out.Candidates, nil
}
