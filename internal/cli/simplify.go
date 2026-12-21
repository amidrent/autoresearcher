package cli

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json/jsontext"
	"errors"
	"flag"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"time"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
)

func cmdProofSimplify(ctx context.Context, args []string, cfg runConfig) (int, error) {
	// The installed Domain A adapter is supplied here by the runner installer;
	// never accept a worker command or a verifier override from the run.
	return proofSimplifyWithRunner(ctx, args, cfg, nil)
}

func proofSimplifyWithRunner(ctx context.Context, args []string, cfg runConfig, runner proof.SimplifyRunner) (int, error) {
	var a admissionFlags
	o := proof.SimplifyOptions{RepoRoot: cfg.repoRoot, Runner: runner, VerifyTimeout: proof.Tier1Reserve}
	flags := flag.NewFlagSet("proof-simplify", flag.ContinueOnError)
	flags.StringVar(&o.TrustDir, "trust-dir", "", "external trust root (default: policy directory)")
	flags.StringVar(&o.LeanRoot, "lean-root", "", "verification/lean directory")
	flags.StringVar(&o.FinderFamily, "finder-family", "", "contributing finder family (default: prover)")
	flags.StringVar(&o.EditorFamily, "editor-family", "", "contributing editor family (default: prover)")
	flags.Func("verify-timeout", "verification limit in seconds or duration (default 480s)", func(value string) error {
		if _, err := strconv.ParseUint(value, 10, 32); err == nil {
			value += "s"
		}
		d, err := time.ParseDuration(value)
		if err != nil || d <= 0 || d > proof.Tier1Reserve {
			return errors.New("expected a positive duration <= 480s")
		}
		o.VerifyTimeout = d
		return nil
	})
	if err := a.parse(flags, args, cfg.stderr); err != nil {
		return 2, err
	}
	runDir, err := filepath.Abs(a.runDir)
	if err != nil {
		return 2, err
	}
	o.RunDir, o.PolicyPath = runDir, a.policy
	if o.TrustDir == "" {
		o.TrustDir = filepath.Dir(a.policy)
	}
	trust, err := filepath.Abs(o.TrustDir)
	if err != nil {
		return 2, err
	}
	o.TrustDir = trust
	if o.Runner == nil {
		o.Runner = installedSimplifyRunner(o, nil)
	}
	// Simplify replays Stage 1–3 live admission and authenticates the complete
	// proved generation under the same exclusive lock as the one-shot guard.
	receipt, err := proof.Simplify(ctx, o)
	if err != nil {
		return 2, fmt.Errorf("proof-simplify: %w", err)
	}
	if a.json {
		err = admissionJSON(cfg.stdout, receipt)
	} else if receipt.Outcome == "pending" {
		_, err = fmt.Fprintln(cfg.stdout, "recovered verified baseline; no computation repeated")
	} else {
		_, err = fmt.Fprintf(cfg.stdout, "%s (%d -> %d Solution LOC, %d semantic passes)\n", receipt.Outcome, receipt.Tier1LOCBefore, receipt.Tier2LOCAfter, receipt.Tier2Passes)
	}
	if err != nil {
		return 2, err
	}
	return 0, nil
}

type proofRequest struct {
	Schema          string            `json:"schema_version"`
	ControllerTabID string            `json:"controller_tab_id"`
	RunID           string            `json:"run_id"`
	Role            string            `json:"role"`
	Family          string            `json:"family"`
	Model           string            `json:"model"`
	Task            string            `json:"task"`
	EvidenceFiles   map[string][]byte `json:"evidence_files"`
	RWDir           string            `json:"rw_dir"`
	ToolSocket      string            `json:"tool_socket"`
	TimeoutSec      int               `json:"timeout_sec"`
}

type proofResponse struct {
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

type proofOutput struct{ buf bytes.Buffer }

func (w *proofOutput) Write(p []byte) (int, error) {
	if w.buf.Len()+len(p) > 16<<20 {
		return 0, errors.New("oversized proof runner response")
	}
	return w.buf.Write(p)
}

// The executable is pinned across exec; a workspace path or another family's
// shim must not be substituted between mode validation and process launch.
func simplifyShim(trust, role, family string) (*os.File, error) {
	if role != "simplify-editor" && role != "simplify-finder" || family != "google" && family != "openai" && family != "deepseek" {
		return nil, proof.ErrInvalid
	}
	dir := filepath.Join(trust, "runners")
	pin, err := proof.PinDir(dir)
	if err != nil {
		return nil, err
	}
	defer pin.Close()
	for _, path := range []string{trust, dir} {
		st, err := os.Lstat(path)
		if err != nil || st.Mode() != os.ModeDir|0700 || st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) {
			return nil, proof.ErrUnsafePath
		}
	}
	name := filepath.Join(dir, "proof-"+role+"-"+family)
	before, err := os.Lstat(name)
	if err != nil || before.Mode() != 0700 {
		return nil, errors.New("missing or unsafe proof shim; run trust-init")
	}
	f, err := os.OpenFile(name, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, err
	}
	st, err := f.Stat()
	if err != nil || !os.SameFile(st, before) || st.Mode() != 0700 || st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) || st.Sys().(*syscall.Stat_t).Nlink != 1 || pin.Verify() != nil {
		f.Close()
		return nil, proof.ErrUnsafePath
	}
	return f, nil
}

func invokeSimplify(ctx context.Context, trust string, turn proof.SimplifyTurn, rw, socket string) ([]byte, error) {
	shim, err := simplifyShim(trust, turn.Role, turn.Family)
	if err != nil {
		return nil, err
	}
	defer shim.Close()
	req := proofRequest{Schema: "ar.proof_runner_req.v1", ControllerTabID: turn.ControllerTabID, RunID: turn.RunID,
		Role: turn.Role, Family: turn.Family, EvidenceFiles: maps.Clone(turn.EvidenceFiles), RWDir: rw, ToolSocket: socket}
	for _, route := range reviewRoutes {
		if route.family == turn.Family {
			req.Model = route.model
		}
	}
	req.Task = fmt.Sprintf("Follow skills/proof-simplify/SKILL.md for %s, pass %d. Frozen target: %s. Return the skill's exact JSON as structured_json.", turn.Role, turn.Pass, turn.TargetDecl)
	if turn.Role == "simplify-editor" {
		req.Task += " Apply only the independently checked recommendations from findings.json."
		req.EvidenceFiles["findings.json"], err = novelty.Canonical(turn.Findings)
		if err != nil {
			return nil, err
		}
	}
	deadline, ok := ctx.Deadline()
	if !ok {
		deadline = time.Now().Add(proof.Tier2Reserve)
	}
	req.TimeoutSec = int(min(time.Until(deadline), proof.Tier2Reserve) / time.Second)
	if req.TimeoutSec < 1 {
		return nil, context.DeadlineExceeded
	}
	raw, err := novelty.Canonical(req)
	if err != nil || len(raw) > 64<<20 {
		return nil, proof.ErrInvalid
	}
	var out proofOutput
	cmd := exec.CommandContext(ctx, "/proc/self/fd/3")
	cmd.ExtraFiles = []*os.File{shim}
	cmd.Dir = trust
	cmd.Env = []string{"PATH=/usr/local/bin:/usr/bin:/bin", "LANG=C.UTF-8", "HOME=" + os.Getenv("HOME")}
	cmd.Stdin, cmd.Stdout = bytes.NewReader(raw), &out
	cmd.Cancel = func() error { return cmd.Process.Signal(syscall.SIGTERM) }
	cmd.WaitDelay = 30 * time.Second // runner retires and removes the tab in finally
	if err := cmd.Run(); err != nil {
		if cmd.ProcessState != nil && cmd.ProcessState.ExitCode() == 3 {
			return nil, context.DeadlineExceeded
		}
		return nil, fmt.Errorf("proof transport failed: %w", err)
	}
	var resp proofResponse
	if novelty.Decode(out.buf.Bytes(), &resp) != nil || resp.Schema != "ar.proof_runner_resp.v1" || resp.Status != "ok" || resp.ControllerTabID != req.ControllerTabID ||
		resp.Family != req.Family || resp.Model != req.Model || resp.Role != req.Role || resp.SessionID == "" || resp.ElapsedMS < 0 || resp.Structured.Kind() != '{' ||
		turn.Role == "simplify-finder" && len(resp.ChangedFiles) != 0 {
		return nil, proof.ErrInvalid
	}
	for _, name := range resp.ChangedFiles {
		if !filepath.IsLocal(name) || filepath.Clean(name) != name || !strings.HasPrefix(name, "Solution/") || !strings.HasSuffix(name, ".lean") {
			return nil, proof.ErrUnsafePath
		}
	}
	return resp.Structured, ctx.Err()
}

// The proxy accepts exactly .simplify_work/Solution for trial screens. Give
// it the Finder's byte snapshot, or temporarily park the Editor's original
// pinned inode there. No symlink, second editable copy or baseline RW mount.
func withSimplifyProject(o proof.SimplifyOptions, turn proof.SimplifyTurn, run func(string) ([]byte, error)) (data []byte, err error) {
	if turn.Pass < 1 || turn.Pass > 2 {
		return nil, proof.ErrInvalid
	}
	work := filepath.Join(o.RunDir, "04_proof", ".simplify_work")
	pin, err := proof.PinDir(work)
	if err != nil {
		return nil, err
	}
	defer pin.Close()
	d, err := os.OpenRoot(work)
	if err != nil {
		return nil, err
	}
	defer d.Close()
	if _, err := d.Lstat("Solution"); !errors.Is(err, os.ErrNotExist) {
		return nil, proof.ErrUnsafePath
	}
	if turn.Role == "simplify-finder" && turn.Solution == nil && turn.RWDir == "" {
		for name, raw := range turn.EvidenceFiles {
			if strings.HasPrefix(name, "Solution/") {
				if err := pin.WriteAtomic(name, raw); err != nil {
					return nil, err
				}
			}
		}
		data, err = run("")
		return data, errors.Join(err, pin.Verify(), d.Rename("Solution", fmt.Sprintf("finder%d", turn.Pass)))
	}
	rel := fmt.Sprintf("pass%d/Solution", turn.Pass)
	if turn.Role != "simplify-editor" || turn.Solution == nil || turn.RWDir != filepath.Join(work, rel) {
		return nil, proof.ErrUnsafePath
	}
	fd, err := turn.Solution.BindFile()
	if err != nil {
		return nil, err
	}
	defer fd.Close()
	before, err := fd.Stat()
	if err != nil {
		return nil, err
	}
	if err := d.Rename(rel, "Solution"); err != nil {
		return nil, err
	}
	check := func() error {
		st, err := d.Lstat("Solution")
		if err != nil || !os.SameFile(st, before) || pin.Verify() != nil {
			return proof.ErrUnsafePath
		}
		return nil
	}
	if err := check(); err != nil {
		return nil, err
	}
	data, err = run(filepath.Join(work, "Solution"))
	if check() != nil {
		return nil, proof.ErrUnsafePath
	}
	if _, e := d.Lstat(rel); !errors.Is(e, os.ErrNotExist) {
		return nil, proof.ErrUnsafePath
	}
	return data, errors.Join(err, d.Rename("Solution", rel), turn.Solution.Verify())
}

func installedSimplifyRunner(o proof.SimplifyOptions, testBudget *proof.Budget) proof.SimplifyRunner {
	return func(ctx context.Context, turn proof.SimplifyTurn) ([]byte, error) {
		return withSimplifyProject(o, turn, func(rw string) ([]byte, error) {
			budget := testBudget
			if budget == nil {
				var err error
				budget, err = proof.NewBudget()
				if err != nil {
					return nil, err
				}
				defer budget.Close()
			}
			runtime := proof.ToolRuntime{RepoRoot: o.RepoRoot, RunnerDir: filepath.Join(o.TrustDir, "runners")}
			if o.LeanRoot != "" {
				lean, err := filepath.Abs(o.LeanRoot)
				if err != nil {
					return nil, err
				}
				runtime.RuntimeRoot = filepath.Dir(filepath.Dir(lean))
			}
			screen := proof.HelperScreenOptions{RunRoot: o.RunDir, BranchID: "b01", SolutionPath: ".simplify_work/Solution", TargetDecl: turn.TargetDecl, Falsifier: proof.Falsifier{Runtime: runtime}}
			proxy, err := proof.NewToolProxy(proof.ToolProxyOptions{Role: turn.Role, TrustDir: o.TrustDir, Screen: screen, Budget: budget, ChallengeSHA256: fmt.Sprintf("%x", sha256.Sum256(turn.EvidenceFiles["Challenge.lean"]))})
			if err != nil {
				return nil, err
			}
			defer proxy.Close()
			dir, err := os.MkdirTemp("", "ar-turn-*")
			if err != nil {
				return nil, err
			}
			defer os.Remove(dir)
			socket, err := proxy.Listen(dir)
			if err != nil {
				return nil, err
			}
			serve, cancel := context.WithCancel(ctx)
			done := make(chan error, 1)
			go func() { done <- socket.Serve(serve) }()
			result, err := invokeSimplify(ctx, o.TrustDir, turn, rw, socket.Path())
			cancel()
			serveErr := <-done
			if errors.Is(serveErr, context.Canceled) {
				serveErr = nil
			}
			return result, errors.Join(err, serveErr, socket.Close())
		})
	}
}
