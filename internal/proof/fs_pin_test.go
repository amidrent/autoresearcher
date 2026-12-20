package proof

import (
	"os"
	"path/filepath"
	"syscall"
	"testing"
)

func must(t testing.TB, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}
func writeTest(t testing.TB, path string, data []byte) {
	t.Helper()
	must(t, os.MkdirAll(filepath.Dir(path), 0700))
	must(t, os.WriteFile(path, data, 0600))
}
func readTest(t testing.TB, path string) []byte {
	t.Helper()
	data, err := os.ReadFile(path)
	must(t, err)
	return data
}

func TestPinnedIO(t *testing.T) {
	tmp := t.TempDir()
	root, err := PinDir(tmp)
	must(t, err)
	defer root.Close()
	for _, reserved := range []string{ledgerName, obstructionsName, falsifyName, warningsName, mutationLock} {
		if root.WriteAtomic("sub/"+reserved, nil) == nil {
			t.Fatal("replaceable authority", reserved)
		}
	}
	must(t, root.WriteAtomic("sub/file", []byte("abc")))
	got, err := root.ReadFile("sub/file", 3)
	if err != nil || string(got) != "abc" {
		t.Fatal(string(got), err)
	}
	if _, err = root.ReadFile("sub/file", 2); err == nil {
		t.Fatal("size limit")
	}
	must(t, os.Symlink("sub", filepath.Join(tmp, "alias")))
	must(t, os.Symlink("sub/file", filepath.Join(tmp, "sym")))
	must(t, syscall.Mkfifo(filepath.Join(tmp, "fifo"), 0600))
	must(t, os.Link(filepath.Join(tmp, "sub/file"), filepath.Join(tmp, "hard")))
	for _, name := range []string{".", "../file", "/file", "sub/../sub/file", "alias/file", "sub/file", "sym", "fifo", "hard", "sub"} {
		if _, err := root.ReadFile(name, 10); err == nil {
			t.Fatal("unsafe read", name)
		}
		if err := root.WriteAtomic(name, []byte("overwrite")); err == nil {
			t.Fatal("unsafe write", name)
		}
	}
	if _, err := PinDir(filepath.Join(tmp, "alias")); err == nil {
		t.Fatal("symlink accepted")
	}
	if string(readTest(t, filepath.Join(tmp, "hard"))) != "abc" {
		t.Fatal("hardlink modified")
	}
}

func TestPinDetectsReplacementAtHarvest(t *testing.T) {
	base := t.TempDir()
	path := filepath.Join(base, "branch")
	writeTest(t, filepath.Join(path, "x"), []byte("same"))
	d, err := PinDir(path)
	must(t, err)
	defer d.Close()
	bound, err := d.BindFile()
	must(t, err)
	defer bound.Close()
	f, err := d.openRegular("x", os.O_RDONLY, 0)
	must(t, err)
	defer f.Close()
	must(t, os.Rename(filepath.Join(path, "x"), filepath.Join(path, "old")))
	writeTest(t, filepath.Join(path, "x"), []byte("same"))
	if _, err := d.readOpen(f, "x", 100); err == nil {
		t.Fatal("replaced file accepted")
	}
	must(t, os.Rename(path, path+"-old"))
	writeTest(t, filepath.Join(path, "x"), []byte("same"))
	if d.Verify() == nil {
		t.Fatal("directory replacement accepted")
	}
	if _, err := d.ReadFile("x", 10); err == nil {
		t.Fatal("harvest followed replaced dir")
	}
	if err := d.WriteAtomic("x", []byte("oops")); err == nil {
		t.Fatal("published after replacement")
	}
	st, err := bound.Stat()
	must(t, err)
	prior, err := os.Stat(path + "-old")
	must(t, err)
	if !os.SameFile(st, prior) {
		t.Fatal("bind was not pinned")
	}
}

func TestRuntimeRoots(t *testing.T) {
	base := t.TempDir()
	for _, rel := range []string{"verification/lean/.lake", ".venv/lib/python3.12/site-packages", ".elan/toolchains/pinned"} {
		path := filepath.Join(base, rel)
		must(t, os.MkdirAll(path, 0700))
		must(t, os.Symlink(path, path+"-alias"))
		d, err := PinRuntimeRoot(path+"-alias", path)
		must(t, err)
		if err := d.WriteAtomic("bad", nil); err == nil {
			t.Fatal("writable runtime")
		}
		must(t, d.Close())
		must(t, os.Symlink(base, filepath.Join(path, "escape")))
		if _, err := PinRuntimeRoot(filepath.Join(path, "escape"), path); err == nil {
			t.Fatal("runtime escape")
		}
		must(t, os.Chmod(path, 0702))
		if _, err := PinRuntimeRoot(path, path); err == nil {
			t.Fatal("world writable runtime")
		}
	}
	for _, s := range []string{base, "/", "/etc", "/root"} {
		if _, err := PinRuntimeRoot(s, s); err == nil {
			t.Fatal("broad bind", s)
		}
	}
}
