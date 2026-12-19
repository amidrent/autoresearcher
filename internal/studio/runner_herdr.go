package studio

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
)

// The production proof-run command owns Herdr launch, verification, wave
// accounting and cleanup. Never start a second terminal or inject hint text.
type HerdrAdapter struct{ *LocalCLIAdapter }

func NewHerdrAdapter(c RunnerConfig) *HerdrAdapter { return &HerdrAdapter{NewLocalCLIAdapter(c)} }

func transportReady() bool {
	if _, err := exec.LookPath("hc"); err != nil {
		return false
	}
	if _, err := exec.LookPath("hc-space"); err == nil {
		return true
	}
	home, err := os.UserHomeDir()
	if err != nil {
		return false
	}
	_, err = exec.LookPath(filepath.Join(home, ".local", "bin", "hc-space"))
	return err == nil
}

func (a *HerdrAdapter) Capabilities() Capabilities {
	c := a.LocalCLIAdapter.Capabilities()
	c.Mode = "active"
	if !transportReady() {
		c.Stages = slices.DeleteFunc(c.Stages, func(s string) bool { return s == "proof-run" })
	}
	return c
}

func (a *HerdrAdapter) Start(ctx context.Context, l Launch) error {
	if l.Stage == "proof-run" && !transportReady() {
		return errRunner
	}
	return a.LocalCLIAdapter.Start(ctx, l)
}
