// Package proof provides the trusted host primitives for Stage 4. It does not
// own admission, the orchestration state machine, or command-line policy.
package proof

import (
	"crypto/rand"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"syscall"
)

const maxArtifact = 64 << 20

var ErrUnsafePath = errors.New("unsafe or replaced proof path")

func digest(data []byte) string { return fmt.Sprintf("%x", sha256.Sum256(data)) }

func local(name string) bool {
	return name != "." && fs.ValidPath(name) && !strings.ContainsAny(name, "\\\x00")
}

func owned(st os.FileInfo) bool { return st.Sys().(*syscall.Stat_t).Uid == uint32(os.Geteuid()) }

func regular(st os.FileInfo) bool {
	return st.Mode().IsRegular() && owned(st) && st.Sys().(*syscall.Stat_t).Nlink == 1
}

// PinnedDir retains the original inode, not a path to be resolved again on
// harvest. Verify immediately before binding and after the worker exits.
type PinnedDir struct {
	path    string
	dir     *os.File
	root    *os.Root
	runtime bool
}

func (d *PinnedDir) Close() error { return errors.Join(d.root.Close(), d.dir.Close()) }

// Openat one component at a time: os.Root alone permits in-tree symlinks.
func openAt(parent *os.File, name string, flags int, mode os.FileMode) (*os.File, error) {
	fd, err := syscall.Openat(int(parent.Fd()), name, flags|syscall.O_CLOEXEC|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, uint32(mode.Perm()))
	if err != nil {
		return nil, &os.PathError{Op: "openat", Path: name, Err: err}
	}
	return os.NewFile(uintptr(fd), name), nil
}

func nextDir(parent *os.File, part string, create bool) (*os.File, error) {
	f, err := openAt(parent, part, syscall.O_DIRECTORY, 0)
	if !create || !errors.Is(err, fs.ErrNotExist) {
		return f, err
	}
	if err = syscall.Mkdirat(int(parent.Fd()), part, 0700); err != nil && !errors.Is(err, fs.ErrExist) {
		return nil, err
	}
	if err = parent.Sync(); err != nil {
		return nil, err
	}
	return openAt(parent, part, syscall.O_DIRECTORY, 0)
}

// Host ancestors such as the filesystem root and sticky temporary directory
// may belong to root. Every component below a pinned workspace is user owned.
func walkDir(start *os.File, rel string, create, host, runtime bool) (*os.File, error) {
	parts := strings.Split(rel, "/")
	parent := start
	for i, part := range parts {
		child, err := nextDir(parent, part, create)
		if parent != start {
			parent.Close()
		}
		if err != nil {
			return nil, err
		}
		st, err := child.Stat()
		allowRoot := runtime || host && i < len(parts)-1
		if err != nil || !st.IsDir() || (!owned(st) && !(allowRoot && st.Sys().(*syscall.Stat_t).Uid == 0)) ||
			st.Mode().Perm()&0002 != 0 && !(allowRoot && i < len(parts)-1 && st.Mode()&os.ModeSticky != 0) {
			child.Close()
			return nil, ErrUnsafePath
		}
		parent = child
	}
	return parent, nil
}

func walkAbsolute(path string, create, runtime bool) (*os.File, error) {
	if !filepath.IsAbs(path) || !local(path[1:]) {
		return nil, ErrUnsafePath
	}
	root, err := os.Open("/")
	if err != nil {
		return nil, err
	}
	defer root.Close()
	return walkDir(root, path[1:], create, true, runtime)
}

func pinned(path string, dir *os.File, runtime bool) (*PinnedDir, error) {
	// Only our own live descriptor is dereferenced here, never a worker link.
	root, err := os.OpenRoot(fmt.Sprintf("/proc/self/fd/%d", dir.Fd()))
	if err != nil {
		dir.Close()
		return nil, err
	}
	d := &PinnedDir{path, dir, root, runtime}
	if err := d.Verify(); err != nil {
		d.Close()
		return nil, err
	}
	return d, nil
}

func pinDir(path string, create, runtime bool) (*PinnedDir, error) {
	if path == "" || filepath.Clean(path) != path {
		return nil, ErrUnsafePath
	}
	abs, err := filepath.Abs(path)
	if err != nil {
		return nil, err
	}
	f, err := walkAbsolute(abs, create, runtime)
	if err != nil {
		return nil, err
	}
	return pinned(abs, f, runtime)
}

func PinDir(path string) (*PinnedDir, error) { return pinDir(path, false, false) }

// Verify reopens every ancestor with O_NOFOLLOW. A rename of the directory
// followed by a replacement (even with identical contents) invalidates the pin.
func (d *PinnedDir) Verify() error {
	current, err := walkAbsolute(d.path, false, d.runtime)
	if err != nil {
		return err
	}
	defer current.Close()
	before, e1 := d.dir.Stat()
	after, e2 := current.Stat()
	root, e3 := d.root.Stat(".")
	if e1 != nil || e2 != nil || e3 != nil || !os.SameFile(before, after) || !os.SameFile(before, root) {
		return ErrUnsafePath
	}
	return nil
}

// BindFile returns an independently closeable descriptor for cmd.ExtraFiles.
// The sandbox should bind its inherited /proc/self/fd/N, not a workspace name.
func (d *PinnedDir) BindFile() (*os.File, error) {
	if err := d.Verify(); err != nil {
		return nil, err
	}
	return openAt(d.dir, ".", syscall.O_DIRECTORY, 0)
}

var runtimePrefix = regexp.MustCompile(`/(verification/lean/\.lake|toolchains/[a-zA-Z0-9_+.-]+|\.venv/lib/python[0-9]+\.[0-9]+/site-packages)$`)

// PinRuntimeRoot takes the controller's narrow, canonical installation prefix
// (not a model-provided prefix). A resolved alias must stay inside it.
func PinRuntimeRoot(path, trustedPrefix string) (*PinnedDir, error) {
	if !filepath.IsAbs(trustedPrefix) || filepath.Clean(trustedPrefix) != trustedPrefix || !runtimePrefix.MatchString(trustedPrefix) {
		return nil, ErrUnsafePath
	}
	resolved, err := filepath.EvalSymlinks(path)
	if err != nil {
		return nil, err
	}
	if home, err := os.UserHomeDir(); err == nil && resolved == filepath.Clean(home) {
		return nil, ErrUnsafePath
	}
	rel, err := filepath.Rel(trustedPrefix, resolved)
	if err != nil || !filepath.IsLocal(rel) {
		return nil, ErrUnsafePath
	}
	return pinDir(resolved, false, true)
}

func (d *PinnedDir) subdir(rel string, create bool) (*PinnedDir, error) {
	if !local(rel) || d.runtime && create {
		return nil, ErrUnsafePath
	}
	if err := d.Verify(); err != nil {
		return nil, err
	}
	f, err := walkDir(d.dir, rel, create, false, d.runtime)
	if err != nil {
		return nil, err
	}
	return pinned(filepath.Join(d.path, rel), f, d.runtime)
}

func (d *PinnedDir) parent(rel string, create bool) (*PinnedDir, string, error) {
	if !local(rel) || d.runtime && create {
		return nil, "", ErrUnsafePath
	}
	base := filepath.Base(rel)
	if base == rel {
		dup, err := d.BindFile()
		if err != nil {
			return nil, "", err
		}
		dir, err := pinned(d.path, dup, d.runtime)
		return dir, base, err
	}
	dir, err := d.subdir(filepath.Dir(rel), create)
	return dir, base, err
}

func (d *PinnedDir) accepts(st os.FileInfo) bool {
	if !d.runtime {
		return regular(st)
	}
	stat := st.Sys().(*syscall.Stat_t)
	return st.Mode().IsRegular() && stat.Nlink == 1 && (owned(st) || stat.Uid == 0) && st.Mode().Perm()&0002 == 0
}

func (d *PinnedDir) checkFile(f *os.File, name string) error {
	st, e1 := f.Stat()
	cur, e2 := d.root.Lstat(name)
	if e1 != nil || e2 != nil || !d.accepts(st) || !d.accepts(cur) || !os.SameFile(st, cur) {
		return ErrUnsafePath
	}
	return d.Verify()
}

func (d *PinnedDir) openRegular(name string, flags int, mode os.FileMode) (*os.File, error) {
	if !local(name) || filepath.Base(name) != name || d.runtime && flags != os.O_RDONLY {
		return nil, ErrUnsafePath
	}
	before, err := d.root.Lstat(name)
	if err == nil && !d.accepts(before) {
		return nil, ErrUnsafePath
	}
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return nil, err
	}
	f, err := openAt(d.dir, name, flags, mode)
	if err != nil {
		return nil, err
	}
	st, err := f.Stat()
	if err != nil || before != nil && !os.SameFile(before, st) || d.checkFile(f, name) != nil {
		f.Close()
		return nil, ErrUnsafePath
	}
	return f, nil
}

func (d *PinnedDir) ReadFile(rel string, limit int64) ([]byte, error) {
	parent, name, err := d.parent(rel, false)
	if err != nil {
		return nil, err
	}
	defer parent.Close()
	f, err := parent.openRegular(name, os.O_RDONLY, 0)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	return parent.readOpen(f, name, limit)
}

func (d *PinnedDir) readOpen(f *os.File, name string, limit int64) ([]byte, error) {
	before, err := f.Stat()
	if err != nil || limit < 0 || before.Size() > limit {
		return nil, ErrUnsafePath
	}
	raw, err := io.ReadAll(io.NewSectionReader(f, 0, before.Size()))
	if err != nil {
		return nil, err
	}
	after, err := f.Stat()
	if err != nil || int64(len(raw)) != before.Size() || before.Size() != after.Size() ||
		before.Sys().(*syscall.Stat_t).Ctim != after.Sys().(*syscall.Stat_t).Ctim || d.checkFile(f, name) != nil {
		return nil, ErrUnsafePath
	}
	return raw, nil
}

// WriteAtomic publishes a durable, private file by same-directory rename.
func (d *PinnedDir) WriteAtomic(rel string, data []byte) error {
	if reservedPublication(rel) {
		return ErrUnsafePath
	}
	return d.publish(rel, data, 0600, false)
}

// WriteImmutable durably publishes once; a competing publisher gets fs.ErrExist.
func (d *PinnedDir) WriteImmutable(rel string, data []byte) error {
	if reservedPublication(rel) {
		return ErrUnsafePath
	}
	return d.publish(rel, data, 0600, true)
}

// Permanent locks and append-only logs are reserved even from a parent pin.
func reservedPublication(rel string) bool {
	base := filepath.Base(rel)
	return oneOf(base, ledgerName, obstructionsName, falsifyName, warningsName, "colab_egress.jsonl") || strings.HasSuffix(base, ".lock")
}

func (d *PinnedDir) publish(rel string, data []byte, mode os.FileMode, immutable bool) error {
	parent, name, err := d.parent(rel, true)
	if err != nil {
		return err
	}
	defer parent.Close()
	tmp := ".publish-" + rand.Text()
	f, err := parent.openRegular(tmp, os.O_WRONLY|os.O_CREATE|os.O_EXCL, mode)
	if err != nil {
		return err
	}
	defer f.Close()
	defer parent.root.Remove(tmp)
	if _, err = f.Write(data); err != nil {
		return err
	}
	if err = f.Sync(); err != nil {
		return err
	}
	if err = parent.checkFile(f, tmp); err != nil {
		return err
	}
	if immutable {
		// linkat gives atomic no-replace semantics, then drop the private name.
		if err := parent.root.Link(tmp, name); err != nil {
			return err
		}
		if err := parent.root.Remove(tmp); err != nil {
			return err
		}
	} else {
		st, err := parent.root.Lstat(name)
		if err == nil && !regular(st) {
			return ErrUnsafePath
		}
		if err != nil && !errors.Is(err, fs.ErrNotExist) {
			return err
		}
		if err = parent.root.Rename(tmp, name); err != nil {
			return err
		}
	}
	if err = parent.dir.Sync(); err != nil {
		return err
	}
	return parent.checkFile(f, name)
}
