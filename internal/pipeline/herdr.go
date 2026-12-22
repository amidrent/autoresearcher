package pipeline

import (
	"bytes"
	"context"
	"crypto/rand"
	"encoding/json/jsontext"
	json "encoding/json/v2"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"syscall"
	"time"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
)

var tabName = regexp.MustCompile(`^[a-z0-9][a-z0-9._-]{0,31}$`)

type runnerRequest struct {
	Schema          string            `json:"schema_version"`
	ControllerTabID string            `json:"controller_tab_id"`
	RunID           string            `json:"run_id"`
	Role            string            `json:"role"`
	Family          string            `json:"family"`
	Model           string            `json:"model"`
	Task            string            `json:"task"`
	Evidence        map[string][]byte `json:"evidence_files"`
	RWDir           string            `json:"rw_dir"`
	ToolSocket      string            `json:"tool_socket"`
	TimeoutSec      int               `json:"timeout_sec"`
}

type runnerResponse struct {
	Schema          string         `json:"schema_version"`
	ControllerTabID string         `json:"controller_tab_id"`
	Role            string         `json:"role"`
	Family          string         `json:"family"`
	Model           string         `json:"model"`
	SessionID       string         `json:"session_id"`
	Status          string         `json:"status"`
	Structured      jsontext.Value `json:"structured_json"`
	Summary         string         `json:"summary_md"`
	ChangedFiles    []string       `json:"changed_files"`
	ElapsedMS       int64          `json:"elapsed_ms"`
}

type runnerOutput struct{ buf bytes.Buffer }

func (w *runnerOutput) Write(p []byte) (int, error) {
	if w.buf.Len()+len(p) > 16<<20 {
		return 0, errors.New("oversized proof runner response")
	}
	return w.buf.Write(p)
}

func privateRunnerDirs(trust, dir string) error {
	for _, path := range []string{trust, dir} {
		st, err := os.Lstat(path)
		if err != nil || st.Mode() != os.ModeDir|0700 || st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) {
			return proof.ErrUnsafePath
		}
	}
	return nil
}

func proofShim(trust string, req runnerRequest) (*os.File, error) {
	if !slices.Contains([]string{"formalizer", "strategist", "critic", "simplify-finder", "simplify-editor"}, req.Role) ||
		!slices.Contains([]string{"openai", "google", "deepseek"}, req.Family) || req.Role == "critic" && (req.ToolSocket != "" || req.RWDir != "") {
		return nil, proof.ErrInvalid
	}
	dir := filepath.Join(trust, "runners")
	pin, err := proof.PinDir(dir)
	if err != nil {
		return nil, err
	}
	defer pin.Close()
	if err := privateRunnerDirs(trust, dir); err != nil {
		return nil, err
	}
	root, err := openDir(dir)
	if err != nil {
		return nil, err
	}
	defer root.Close()
	return req.openShim(root, pin)
}

func (req runnerRequest) openShim(root *os.Root, pin *proof.PinnedDir) (*os.File, error) {
	f, err := openRegular(root, "proof-"+req.Role+"-"+req.Family)
	if err != nil {
		return nil, errors.New("missing proof runner; run trust-init")
	}
	st, err := f.Stat()
	if err != nil || st.Mode() != 0700 || st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) || pin.Verify() != nil {
		f.Close()
		return nil, proof.ErrUnsafePath
	}
	return f, nil
}

func invokeProofShim(ctx context.Context, trust string, req runnerRequest) ([]byte, error) {
	shim, err := proofShim(trust, req)
	if err != nil {
		return nil, err
	}
	defer shim.Close()
	raw, err := novelty.Canonical(req)
	if err != nil || len(raw) > 64<<20 {
		return nil, proof.ErrInvalid
	}
	var out runnerOutput
	cmd := exec.CommandContext(ctx, "/proc/self/fd/3")
	cmd.ExtraFiles = []*os.File{shim}
	cmd.Dir = trust
	cmd.Env = []string{"PATH=/usr/local/bin:/usr/bin:/bin", "LANG=C.UTF-8", "HOME=" + os.Getenv("HOME")}
	cmd.Stdin, cmd.Stdout = bytes.NewReader(raw), &out
	// The installed runner retires the sandboxed Herdr terminal in finally.
	// Run waits for this exit; cancellation is never permission to harvest.
	cmd.Cancel = func() error { return cmd.Process.Signal(syscall.SIGTERM) }
	cmd.WaitDelay = 30 * time.Second
	if err := cmd.Run(); err != nil {
		if cmd.ProcessState != nil && cmd.ProcessState.ExitCode() == 3 {
			return nil, context.DeadlineExceeded
		}
		return nil, fmt.Errorf("proof transport failed: %w", err)
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	return req.response(out.buf.Bytes())
}

func (req runnerRequest) matches(resp runnerResponse) bool {
	return resp.Schema == "ar.proof_runner_resp.v1" && resp.Status == "ok" && resp.ControllerTabID == req.ControllerTabID && resp.Family == req.Family && resp.Role == req.Role && resp.Model == req.Model && resp.SessionID != "" && resp.ElapsedMS >= 0 && resp.Structured.Kind() == '{'
}

func (req runnerRequest) response(raw []byte) ([]byte, error) {
	var resp runnerResponse
	if novelty.Decode(raw, &resp) != nil || !req.matches(resp) || req.RWDir == "" && len(resp.ChangedFiles) > 0 {
		return nil, proof.ErrInvalid
	}
	for _, path := range resp.ChangedFiles {
		if !filepath.IsLocal(path) || filepath.Clean(path) != path || !strings.HasPrefix(path, "Solution/") || !strings.HasSuffix(path, ".lean") {
			return nil, proof.ErrUnsafePath
		}
	}
	return resp.Structured, nil
}

// Never enumerate the workspace or signal a process group inferred from a
// PID file. Only the controller-assigned, signed tab identity is eligible.
func (e *proofEngine) retireTab(id string) error {
	if !tabName.MatchString(id) {
		return proof.ErrInvalid
	}
	if e.tools.retire != nil {
		return e.tools.retire(id)
	}
	hc, err := exec.LookPath("hc")
	if err != nil {
		return err
	}
	h := herdr{hc: hc, name: id}
	ctx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
	defer cancel()
	t, err := h.get(ctx)
	if err != nil || t.gone() {
		return err
	}
	if err := h.stop(); err != nil {
		return err
	}
	for ctx.Err() == nil {
		t, err = h.get(ctx)
		if err != nil || t.gone() {
			return err
		}
		time.Sleep(50 * time.Millisecond)
	}
	return errors.New("Herdr tab retirement not confirmed")
}

func (e *proofEngine) bindRequest(ctx context.Context, req *runnerRequest) error {
	if err := e.recheck(ctx); err != nil {
		return err
	}
	req.Schema, req.RunID = "ar.proof_runner_req.v1", e.problem.RunID
	switch req.Family {
	case "openai":
		req.Model = "gpt-6.3-astra"
	case "google":
		req.Model = "gemini-4-neon"
	case "deepseek":
		req.Model = "deepseek-v4.1-flash"
	default:
		return proof.ErrInvalid
	}
	if !slices.Contains(e.families, req.Family) || len(proof.AvailablePCFamilies(e.auth.Policy, e.families)) < 2 {
		return errors.New("unenrolled proof runner or insufficient PC family independence")
	}
	if req.Role == "critic" && (e.mode != portfolio || req.Family != e.problem.ProverFamily || req.ToolSocket != "" || req.RWDir != "") {
		return proof.ErrInvalid
	}
	deadline, ok := ctx.Deadline()
	if !ok {
		return errors.New("proof runner requires a deadline")
	}
	req.TimeoutSec = min(14400, int((time.Until(deadline)+time.Second-1)/time.Second))
	switch req.Role {
	case "simplify-finder":
		req.TimeoutSec = min(req.TimeoutSec, int(proof.FinderLimit/time.Second))
	case "simplify-editor":
		req.TimeoutSec = min(req.TimeoutSec, int(proof.Tier2Reserve/time.Second))
	}
	if req.TimeoutSec < 1 {
		return context.DeadlineExceeded
	}
	return nil
}

type runnerOutcome struct {
	TabID             string
	Launched, Retired bool
	Raw               []byte
}

func (e *proofEngine) callRunner(ctx context.Context, req runnerRequest) ([]byte, error) {
	out, err := e.callRunnerWithOutcome(ctx, req)
	return out.Raw, err
}

func (e *proofEngine) callRunnerWithOutcome(ctx context.Context, req runnerRequest) (runnerOutcome, error) {
	var out runnerOutcome
	if err := e.bindRequest(ctx, &req); err != nil {
		return out, err
	}
	// The simplifier has already enrolled its own simplify_launch record.
	polish := req.Role == "simplify-finder" || req.Role == "simplify-editor"
	if !polish {
		req.ControllerTabID = "ar-proof-" + strings.ToLower(rand.Text())[:20]
	}
	event := proof.RunLedgerEntry{Event: "worker_launched", Family: req.Family, Role: req.Role, Epoch: e.guard.WavesCompleted, ControllerTabID: req.ControllerTabID}
	out.TabID = req.ControllerTabID
	if !polish {
		if err := e.appendEvent(event); err != nil {
			return out, err
		}
	}
	out.Launched = true
	var raw []byte
	var err error
	if e.tools.actor != nil {
		raw, err = e.tools.actor(ctx, req)
	} else {
		raw, err = invokeProofShim(ctx, e.auth.TrustDir, req)
		if err != nil {
			if check := e.retireTab(req.ControllerTabID); check != nil {
				return out, fmt.Errorf("cannot confirm runner retirement: %w", check)
			}
		}
	}
	if !polish {
		event.Event = "worker_retired"
		if logErr := e.appendEvent(event); logErr != nil {
			return out, logErr
		}
	}
	out.Retired = true
	if len(raw) > 16<<20 {
		return out, proof.ErrInvalid
	}
	out.Raw = raw
	return out, errors.Join(err, ctx.Err())
}

// Simplify owns the reservation, pass limits, and disposable passN/Solution
// inode. Temporarily expose that same inode under the proxy's sole permitted
// scratch path; never expose the authoritative generation for writing.
func (e *proofEngine) simplifyTurn(ctx context.Context, t proof.SimplifyTurn) (out []byte, err error) {
	if t.Pass < 1 || t.Pass > 2 || t.RunID != e.problem.RunID || !tabName.MatchString(t.ControllerTabID) {
		return nil, proof.ErrInvalid
	}
	work := filepath.Join(e.root.Name(), proofDir, ".simplify_work")
	d, err := proof.PinDir(work)
	if err != nil {
		return nil, err
	}
	defer d.Close()
	root, err := openDir(work)
	if err != nil {
		return nil, err
	}
	defer root.Close()
	if _, err := root.Lstat("Solution"); !errors.Is(err, os.ErrNotExist) {
		return nil, proof.ErrUnsafePath
	}
	task, seconds, err := t.RunnerTask(ctx)
	if err != nil {
		return nil, err
	}
	req := runnerRequest{Role: t.Role, Family: t.Family, ControllerTabID: t.ControllerTabID, Evidence: t.EvidenceFiles, Task: task, TimeoutSec: seconds}
	park, err := stagePolish(root, d, t, &req)
	if err != nil {
		return nil, err
	}
	pin, err := proof.PinDir(filepath.Join(work, "Solution"))
	if err != nil {
		return nil, err
	}
	defer pin.Close()
	defer func() {
		if _, statErr := root.Lstat(park); !errors.Is(statErr, os.ErrNotExist) || pin.Verify() != nil || d.Verify() != nil {
			err = proof.ErrUnsafePath
			return
		}
		err = errors.Join(err, root.Rename("Solution", park))
		if t.Solution != nil {
			err = errors.Join(err, t.Solution.Verify())
		}
	}()
	screen := proof.HelperScreenOptions{RunRoot: e.root.Name(), BranchID: "b01", SolutionPath: ".simplify_work/Solution", TargetDecl: t.TargetDecl, TargetStatementSHA256: e.graph.Nodes[0].LeanStatementSHA256, Falsifier: e.falsifier}
	out, err = e.withProxy(ctx, req, screen)
	if err == nil && t.Solution != nil {
		// Also screen an editor that never used its interactive socket.
		// These trial records go to .simplify_work, not the sealed logs.
		_, err = proof.ScreenFileHelpersBeforeElaboration(ctx, screen)
	}
	return out, err
}

func stagePolish(root *os.Root, d *proof.PinnedDir, t proof.SimplifyTurn, req *runnerRequest) (string, error) {
	switch t.Role {
	case "simplify-finder":
		if t.Solution != nil || t.RWDir != "" {
			return "", proof.ErrUnsafePath
		}
		for name, data := range t.EvidenceFiles {
			if strings.HasPrefix(name, "Solution/") {
				if err := d.WriteAtomic(name, data); err != nil {
					return "", err
				}
			}
		}
		return fmt.Sprintf("finder%d", t.Pass), nil
	case "simplify-editor":
		raw, err := novelty.Canonical(t.Findings)
		if err != nil {
			return "", err
		}
		req.Evidence["findings.json"] = raw
		req.RWDir = filepath.Join(root.Name(), "Solution")
		return parkEditor(root, t)
	default:
		return "", proof.ErrInvalid
	}
}

func parkEditor(root *os.Root, t proof.SimplifyTurn) (string, error) {
	park := fmt.Sprintf("pass%d/Solution", t.Pass)
	if t.Solution == nil || t.RWDir != filepath.Join(root.Name(), park) {
		return "", proof.ErrUnsafePath
	}
	fd, err := t.Solution.BindFile()
	if err != nil {
		return "", err
	}
	defer fd.Close()
	before, err := fd.Stat()
	if err != nil {
		return "", err
	}
	if err := root.Rename(park, "Solution"); err != nil {
		return "", err
	}
	if st, err := root.Lstat("Solution"); err != nil || !os.SameFile(before, st) {
		return "", proof.ErrUnsafePath
	}
	return park, nil
}

// The only direct hc operations left in production are authenticated
// retirement and liveness checks. Launch belongs to ar-proof-runner.py.
type herdr struct{ hc, name string }

type terminal struct {
	Name   string `json:"name"`
	State  string `json:"state"`
	Turn   *int   `json:"turn"`
	Status struct {
		State string `json:"state"`
	} `json:"status"`
	Error struct {
		Kind string `json:"kind"`
	} `json:"error"`
}

func (t terminal) gone() bool {
	return t.State == "finished" || t.State == "exited" || t.State == "" && t.Error.Kind == "not_found"
}

func (h *herdr) get(ctx context.Context) (terminal, error) {
	ctx, cancel := context.WithTimeout(ctx, 5*time.Second)
	defer cancel()
	// hc reports not_found as JSON on stderr with a nonzero exit code.
	data, err := exec.CommandContext(ctx, h.hc, "get", "--json", h.name).CombinedOutput()
	var t terminal
	if json.Unmarshal(data, &t, jsontext.AllowDuplicateNames(false)) != nil {
		return terminal{}, errors.New("invalid Herdr terminal status")
	}
	if t.Name != "" && t.Name != h.name || !t.gone() && (err != nil || t.State != "live" || t.Turn == nil || *t.Turn < 0) {
		return terminal{}, errors.New("cannot confirm Herdr terminal status")
	}
	return t, nil
}

func (h *herdr) stop() error {
	// Always attempt both operations, even after budget cancellation. A
	// concurrent clean exit is success, not grounds to discard a kernel proof.
	err := errors.Join(h.stopCommand("keep", "--off"), h.stopCommand("kill"))
	if err == nil {
		return nil
	}
	t, checkErr := h.get(context.Background())
	if checkErr == nil && t.gone() {
		return nil
	}
	return errors.Join(err, checkErr)
}

func (h *herdr) stopCommand(args ...string) error {
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
	defer cancel()
	if err := exec.CommandContext(ctx, h.hc, append(args, h.name)...).Run(); err != nil {
		return fmt.Errorf("hc %s failed", args[0])
	}
	return nil
}
