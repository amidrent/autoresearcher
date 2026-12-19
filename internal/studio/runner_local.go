package studio

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"sync"
	"syscall"
	"time"

	"autoresearcher/internal/pipeline"
)

type localJob struct {
	cancel context.CancelFunc
	done   chan struct{}
	err    error
}

type LocalCLIAdapter struct {
	config RunnerConfig
	mu     sync.Mutex
	jobs   map[string]*localJob
	closed bool
}

func NewLocalCLIAdapter(config RunnerConfig) *LocalCLIAdapter {
	return &LocalCLIAdapter{config: config, jobs: map[string]*localJob{}}
}

func (a *LocalCLIAdapter) Capabilities() Capabilities {
	caps := Capabilities{Mode: "local", Stages: []string{}}
	if a.config.ClearancePolicy == "" {
		return caps
	}
	if a.config.ARBin != "" {
		caps.Stages = append(caps.Stages, "admit", "proof-run")
	}
	if a.config.PaperCommand != "" {
		caps.Stages = append(caps.Stages, "paper-run")
	}
	return caps
}

func (a *LocalCLIAdapter) Running(id string) bool {
	a.mu.Lock()
	defer a.mu.Unlock()
	return a.jobs[id] != nil
}

func proofArgs(b, cap Budget, c RunnerConfig) ([]string, error) {
	if b.MaxWaves < 0 || b.MaxWaves > cap.MaxWaves || b.MaxWallMinutes < 0 || b.MaxWallMinutes > cap.MaxWallMinutes {
		return nil, ErrInvalidBudget
	}
	var args []string
	if c.LeanRoot != "" {
		args = append(args, "--lean-root", c.LeanRoot)
	}
	if c.TelemetryDB != "" {
		args = append(args, "--telemetry-db", c.TelemetryDB)
	}
	if b.MaxWaves > 0 {
		args = append(args, "--max-waves-override", strconv.Itoa(b.MaxWaves))
	}
	if b.MaxWallMinutes > 0 {
		args = append(args, "--max-wall-minutes-override", strconv.Itoa(b.MaxWallMinutes))
	}
	return args, nil
}

func (l Launch) valid() bool {
	return validRunID(l.ID) && filepath.IsAbs(l.RunDir) && filepath.Clean(l.RunDir) == l.RunDir && filepath.Base(l.RunDir) == l.ID && allowedStage(l.Stage)
}

func (c RunnerConfig) command(l Launch) (string, []string, error) {
	if !l.valid() {
		return "", nil, ErrInvalidRecord
	}
	if st, err := os.Lstat(c.ClearancePolicy); err != nil || !singleLink(st) {
		return "", nil, errRunner
	}
	if l.Stage == "paper-run" {
		if c.PaperCommand == "" {
			return "", nil, errRunner
		}
		return c.PaperCommand, []string{"--run-dir", l.RunDir, "--no-external-publish"}, nil
	}
	if c.ARBin == "" {
		return "", nil, errRunner
	}
	args := []string{l.Stage, "--run-dir", l.RunDir, "--clearance-policy", c.ClearancePolicy}
	if l.Stage == "admit" {
		return c.ARBin, args, nil
	}
	extra, err := proofArgs(l.Budget, l.Cap, c)
	return c.ARBin, append(args, extra...), err
}

func (a *LocalCLIAdapter) launch(l Launch, bin string, args []string) (*localJob, error) {
	a.mu.Lock()
	defer a.mu.Unlock()
	if a.closed || a.jobs[l.ID] != nil {
		return nil, errRunner
	}
	// A proof outlives the HTTP request. Let the CLI's signal handler cancel
	// its controller and reap the worker before resorting to a hard deadline.
	ctx, cancel := context.WithCancel(context.Background())
	cmd := exec.CommandContext(ctx, bin, args...)
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Cancel = func() error { return syscall.Kill(-cmd.Process.Pid, syscall.SIGTERM) }
	cmd.WaitDelay = 15 * time.Second
	if err := cmd.Start(); err != nil {
		cancel()
		return nil, errRunner
	}
	job := &localJob{cancel: cancel, done: make(chan struct{})}
	a.jobs[l.ID] = job
	go func() {
		job.err = cmd.Wait()
		if job.err == nil && l.Stage == "paper-run" {
			job.err = a.verifyPaper(ctx, l.RunDir)
		}
		cancel()
		a.mu.Lock()
		defer a.mu.Unlock()
		delete(a.jobs, l.ID)
		close(job.done)
	}()
	return job, nil
}

func (a *LocalCLIAdapter) verifyPaper(ctx context.Context, dir string) error {
	report, err := pipeline.Check(ctx, pipeline.CheckOptions{RunDir: dir, PolicyPath: a.config.ClearancePolicy, ThroughStage: 6})
	if err != nil || report.Status != "PASS" {
		return errConflict
	}
	return nil
}

func (a *LocalCLIAdapter) Start(ctx context.Context, l Launch) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	bin, args, err := a.config.command(l)
	if err != nil {
		return err
	}
	job, err := a.launch(l, bin, args)
	if err != nil || l.Stage == "proof-run" {
		return err
	}
	// A paper is never reported successful based on process exit alone.
	select {
	case <-ctx.Done():
		job.cancel()
		return ctx.Err()
	case <-job.done:
		if errors.Is(job.err, errConflict) {
			return errConflict
		}
		if job.err != nil {
			return errRunner
		}
		return nil
	}
}

func (a *LocalCLIAdapter) Stop(ctx context.Context, id string) error {
	a.mu.Lock()
	job := a.jobs[id]
	a.mu.Unlock()
	if job == nil {
		return errRunner
	}
	job.cancel()
	select {
	case <-ctx.Done():
		return ctx.Err()
	case <-job.done:
		return nil
	}
}

func (a *LocalCLIAdapter) Close() {
	a.mu.Lock()
	a.closed = true
	jobs := []*localJob{}
	for _, job := range a.jobs {
		job.cancel()
		jobs = append(jobs, job)
	}
	a.mu.Unlock()
	for _, job := range jobs {
		<-job.done
	}
}
