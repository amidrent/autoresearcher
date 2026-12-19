package proof

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
	"time"
)

func testBudget(t *testing.T, path string) *Budget {
	t.Helper()
	b, err := NewBudgetAtDir(path)
	must(t, err)
	t.Cleanup(func() { must(t, b.Close()) })
	return b
}

func TestParsePasswdHome(t *testing.T) {
	const record = "worker:x:123:456::/srv/worker:/bin/sh"
	for _, raw := range []string{record, record + "\n"} {
		if got, err := parsePasswdHome([]byte(raw), "123"); err != nil || got != "/srv/worker" {
			t.Fatalf("valid record: got %q, %v", got, err)
		}
	}
	for name, raw := range map[string]string{
		"empty":         "",
		"truncated":     "worker:x:123:456::/srv/worker",
		"extra field":   record + ":extra",
		"multiple rows": record + "\n" + record + "\n",
		"blank row":     record + "\n\n",
		"wrong uid":     "worker:x:124:456::/srv/worker:/bin/sh",
		"relative":      "worker:x:123:456::srv/worker:/bin/sh",
		"root":          "worker:x:123:456::/:/bin/sh",
		"unclean":       "worker:x:123:456::/srv/../worker:/bin/sh",
		"nul":           "worker:x:123:456::/srv/worker\x00:/bin/sh",
	} {
		if got, err := parsePasswdHome([]byte(raw), "123"); !errors.Is(err, ErrUnsafePath) || got != "" {
			t.Errorf("%s: got %q, %v", name, got, err)
		}
	}
}

func TestBudgetPathScrambledEnv(t *testing.T) {
	if want := os.Getenv("V4_TEST_BUDGET_PATH"); want != "" {
		got, err := budgetPath()
		if err != nil || got != want {
			t.Fatal("budget changed under scrambled environment", err)
		}
		return
	}
	want, err := budgetPath()
	must(t, err)
	// Start with a fresh os/user.Current cache, both with and without USER.
	for _, user := range []string{"", "worker"} {
		cmd := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestBudgetPathScrambledEnv$")
		cmd.Env = []string{"V4_TEST_BUDGET_PATH=" + want, "USER=" + user, "PATH=/nonexistent",
			"HOME=/nonexistent", "XDG_RUNTIME_DIR=/nonexistent", "TMPDIR=/nonexistent"}
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("USER=%q: %v: %s", user, err, out)
		}
	}
}

func TestBudgetAuthority(t *testing.T) {
	uid := strconv.Itoa(os.Geteuid())
	home, err := ownerHomeDir(uid)
	must(t, err)
	want := filepath.Join(home, ".local/state/autoresearcher", "lean-budget-"+uid)
	for range 2 {
		for _, key := range []string{"HOME", "XDG_RUNTIME_DIR", "TMPDIR", "AR_TRUST_DIR"} {
			t.Setenv(key, t.TempDir())
		}
		got, err := budgetPath()
		if err != nil || got != want {
			t.Fatal("split budget", err)
		}
	}
}

func TestPermitPartitionAcrossProcesses(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 4*time.Second)
	defer cancel()
	if path := os.Getenv("V4_TEST_LOCK_DIR"); path != "" {
		b := testBudget(t, path)
		p, err := b.AcquireBatch(ctx)
		must(t, err)
		defer p.Close()
		if p.held[0].Name() != slotName(2) {
			t.Fatal("batch did not take reserved slot")
		}
		short, stop := context.WithTimeout(ctx, 80*time.Millisecond)
		defer stop()
		if _, err := b.AcquireBatch(short); !errors.Is(err, context.DeadlineExceeded) {
			t.Fatal("fourth process permitted", err)
		}
		return
	}
	path := t.TempDir()
	b := testBudget(t, path)
	watch, err := b.AcquireInteractive(ctx)
	must(t, err)
	defer watch.Close()
	if len(watch.held) != 2 || watch.held[0].Name() != slotName(0) || watch.held[1].Name() != slotName(1) {
		t.Fatal("watchdog lease")
	}
	cmd := exec.CommandContext(ctx, os.Args[0], "-test.run=^TestPermitPartitionAcrossProcesses$")
	cmd.Env = append(os.Environ(), "V4_TEST_LOCK_DIR="+path, "XDG_RUNTIME_DIR="+t.TempDir(), "HOME="+t.TempDir(), "TMPDIR="+t.TempDir(), "AR_TRUST_DIR="+t.TempDir())
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	must(t, watch.Close())
	for _, slot := range []int{2, 0, 1} {
		p, err := b.AcquireBatch(ctx)
		must(t, err)
		defer p.Close()
		if p.held[0].Name() != slotName(slot) {
			t.Fatal("batch slot order")
		}
	}
}

func TestCanceledPermitOwnerMustReapBeforeRelease(t *testing.T) {
	b := testBudget(t, t.TempDir())
	ctx, cancel := context.WithCancel(t.Context())
	watch, err := b.AcquireInteractive(ctx)
	must(t, err)
	cancel()
	if _, err = b.AcquireBatch(ctx); !errors.Is(err, context.Canceled) {
		t.Fatal("canceled acquisition", err)
	}
	if _, err = b.try([]int{0}); !errors.Is(err, syscall.EWOULDBLOCK) {
		t.Fatal("cancellation released watchdog early", err)
	}
	must(t, watch.Close())
	slot, err := b.try([]int{1})
	must(t, err)
	defer slot.Close()
	if _, err = b.try([]int{0, 1}); !errors.Is(err, syscall.EWOULDBLOCK) {
		t.Fatal("conflicting lease")
	}
	zero, err := b.try([]int{0})
	must(t, err)
	must(t, zero.Close())
}

func TestBudgetContention(t *testing.T) {
	dir := t.TempDir()
	bs := []*Budget{testBudget(t, dir), testBudget(t, dir)}
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()
	var wg sync.WaitGroup
	var active atomic.Int32
	for i := range 18 {
		wg.Go(func() {
			b := bs[i%2]
			acquire := b.AcquireBatch
			if i%4 == 0 {
				acquire = b.AcquireInteractive
			}
			p, err := acquire(ctx)
			if err != nil {
				t.Error(err)
				return
			}
			count := int32(len(p.held))
			if active.Add(count) > 3 {
				t.Error("budget exceeded")
			}
			time.Sleep(time.Millisecond)
			active.Add(-count)
			if err := p.Close(); err != nil {
				t.Error(err)
			}
		})
	}
	wg.Wait()
}

func TestBudgetRejectsAliasesAndReplacements(t *testing.T) {
	base := t.TempDir()
	path := filepath.Join(base, "budget")
	b := testBudget(t, path)
	must(t, os.Symlink(path, path+"-alias"))
	if _, err := NewBudgetAtDir(path + "-alias"); err == nil {
		t.Fatal("symlinked budget")
	}
	name := filepath.Join(path, slotName(2))
	must(t, os.Rename(name, name+"-old"))
	writeTest(t, name, nil)
	if _, err := b.AcquireBatch(t.Context()); err == nil {
		t.Fatal("replaced slot")
	}
	must(t, os.Link(name, name+"-hard"))
	if _, err := NewBudgetAtDir(path); err == nil {
		t.Fatal("hardlinked slot")
	}
}
