package proof

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"os/user"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"
)

// All flock users keep a permanent directory entry. Never unlink on release:
// another process may already be sleeping on this inode.
func lockFile(dir *PinnedDir, name string, flags, how int) (*os.File, error) {
	f, err := dir.openRegular(name, flags, 0600)
	if err != nil {
		return nil, err
	}
	for {
		err = syscall.Flock(int(f.Fd()), how)
		if err != syscall.EINTR {
			break
		}
	}
	if err == nil {
		err = dir.checkFile(f, name)
	}
	if err != nil {
		f.Close()
		return nil, err
	}
	return f, nil
}

// Budget coordinates unrelated controllers as well as independent goroutines.
// Keep it open for the lifetime of the controller.
type Budget struct {
	dir   *PinnedDir
	slots [3]os.FileInfo
}

func validateHomeDir(home string) (string, error) {
	if !filepath.IsAbs(home) || filepath.Clean(home) != home || home == "/" || strings.ContainsAny(home, "\x00\r\n") {
		return "", ErrUnsafePath
	}
	return home, nil
}

func parsePasswdHome(raw []byte, uid string) (string, error) {
	line := strings.TrimSuffix(string(raw), "\n")
	if strings.ContainsAny(line, "\x00\r\n") {
		return "", ErrUnsafePath
	}
	fields := strings.SplitN(line, ":", 8)
	if len(fields) != 7 || fields[0] == "" || fields[2] != uid {
		return "", ErrUnsafePath
	}
	return validateHomeDir(fields[5])
}

func lookupNSSHome(uid string) (string, error) {
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, "/usr/bin/getent", "passwd", uid)
	cmd.Env = []string{"PATH=/usr/bin:/bin", "LANG=C.UTF-8"}
	raw, err := cmd.Output()
	if err != nil {
		return "", fmt.Errorf("getent passwd: %w", err)
	}
	return parsePasswdHome(raw, uid)
}

func ownerHomeDir(uid string) (string, error) {
	entry, err := user.LookupId(uid)
	if err != nil {
		return lookupNSSHome(uid)
	}
	if entry.Uid != uid {
		return "", ErrUnsafePath
	}
	// Without cgo, LookupId can also return a cached Current synthesized
	// from USER and HOME for a missing local UID. Its Name is always empty;
	// confirm ambiguous records via NSS rather than trusting the environment.
	if entry.Name == "" && uid == strconv.Itoa(os.Getuid()) {
		return lookupNSSHome(uid)
	}
	return validateHomeDir(entry.HomeDir)
}

func budgetPath() (string, error) {
	uid := strconv.Itoa(os.Geteuid())
	home, err := ownerHomeDir(uid)
	if err != nil {
		return "", err
	}
	return filepath.Join(home, ".local", "state", "autoresearcher", "lean-budget-"+uid), nil
}

// NewBudget never consults HOME, XDG_RUNTIME_DIR, TMPDIR or a run/trust root.
func NewBudget() (*Budget, error) {
	path, err := budgetPath()
	if err != nil {
		return nil, err
	}
	return openBudget(path, false)
}

// NewBudgetAtDir is the explicit unit-test constructor. It makes the supplied
// test directory private; production must use NewBudget.
func NewBudgetAtDir(dir string) (*Budget, error) { return openBudget(dir, true) }

func slotName(i int) string { return fmt.Sprintf("slot-%d.lock", i) }

func openBudget(path string, testDir bool) (*Budget, error) {
	dir, err := pinDir(path, true, false)
	if err != nil {
		return nil, err
	}
	if testDir {
		err = dir.dir.Chmod(0700)
	}
	st, statErr := dir.dir.Stat()
	if err != nil || statErr != nil || st.Mode() != os.ModeDir|0700 {
		dir.Close()
		return nil, ErrUnsafePath
	}
	b := &Budget{dir: dir}
	for i := range b.slots {
		f, err := dir.openRegular(slotName(i), os.O_RDWR|os.O_CREATE, 0600)
		if err != nil {
			dir.Close()
			return nil, err
		}
		b.slots[i], err = f.Stat()
		f.Close()
		if err != nil || b.slots[i].Mode() != 0600 {
			dir.Close()
			return nil, ErrUnsafePath
		}
	}
	return b, nil
}

func (b *Budget) Close() error { return b.dir.Close() }

// Permit is not released by context cancellation. The owner must terminate
// and wait for the PID-namespace sandbox *before* closing this lease.
type Permit struct {
	held []*os.File
	once sync.Once
	err  error
}

func (p *Permit) Close() error {
	p.once.Do(func() {
		for _, f := range p.held {
			p.err = errors.Join(p.err, f.Close())
		}
	})
	return p.err
}

func (b *Budget) try(slots []int) (*Permit, error) {
	p := &Permit{}
	for _, i := range slots {
		f, err := lockFile(b.dir, slotName(i), os.O_RDWR, syscall.LOCK_EX|syscall.LOCK_NB)
		if err != nil {
			p.Close()
			return nil, err
		}
		p.held = append(p.held, f)
		st, err := f.Stat()
		if err != nil || st.Mode() != 0600 || !os.SameFile(st, b.slots[i]) {
			p.Close()
			return nil, ErrUnsafePath
		}
	}
	return p, nil
}

func (b *Budget) acquire(ctx context.Context, choices ...[]int) (*Permit, error) {
	for {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		st, err := b.dir.dir.Stat()
		if err != nil || st.Mode() != os.ModeDir|0700 {
			return nil, ErrUnsafePath
		}
		for _, slots := range choices {
			p, err := b.try(slots)
			if errors.Is(err, syscall.EWOULDBLOCK) {
				continue
			}
			if err == nil && ctx.Err() != nil {
				p.Close()
				return nil, ctx.Err()
			}
			return p, err
		}
		select {
		case <-ctx.Done():
			return nil, ctx.Err()
		case <-time.After(10 * time.Millisecond):
		}
	}
}

func (b *Budget) AcquireInteractive(ctx context.Context) (*Permit, error) {
	return b.acquire(ctx, []int{0, 1})
}

func (b *Budget) AcquireBatch(ctx context.Context) (*Permit, error) {
	return b.acquire(ctx, []int{2}, []int{0}, []int{1})
}
