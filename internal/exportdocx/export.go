// Package exportdocx converts authenticated, sealed manuscripts without
// granting the converter access to the research run or the publication path.
package exportdocx

import (
	"context"
	"crypto/rand"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"syscall"
	"time"

	"autoresearcher/internal/pipeline"
	"autoresearcher/internal/proof"
)

var ApprovedPandocSHA256s = []string{
	"3dd273647f0265cb439f22976d5366a54b071a3783f6fec50838b47fb53d701b", // Ubuntu Noble pandoc 3.1.3+ds-2 (/usr/bin/pandoc)
}

type ExportOptions struct {
	RunDir, Out, ReferenceDocx  string
	PolicyPath, ArchiveManifest string
	PandocBin, PandocSHA256     string
	runPandoc                   func(context.Context, workspace) (pandocInfo, error)
}

type ExportReceipt struct {
	SchemaVersion          string `json:"schema_version"`
	RunID                  string `json:"run_id"`
	EffectiveVerdict       string `json:"effective_verdict"`
	DecisionSHA256         string `json:"decision_sha256"`
	FinalRound             int    `json:"final_round"`
	BuildMetaSHA256        string `json:"build_meta_sha256"`
	PaperTeXSHA256         string `json:"paper_tex_sha256"`
	DocxSHA256             string `json:"docx_sha256"`
	OMMLMathCount          int    `json:"omml_math_count"`
	BibEntryCount          int    `json:"bib_entry_count"`
	CyrillicSourceWords    int    `json:"cyrillic_source_words"`
	CyrillicPreservedWords int    `json:"cyrillic_preserved_words"`
	UnresolvedRefs         int    `json:"unresolved_refs"`
	RunDirUnchanged        bool   `json:"run_dir_unchanged"`
	PandocVersion          string `json:"pandoc_version"`
	PandocSHA256           string `json:"pandoc_sha256"`
}

type treeEntry struct {
	mode     fs.FileMode
	dev, ino uint64
	changed  syscall.Timespec
	content  string // regular file SHA-256 or literal symlink target
}

func metadata(info os.FileInfo) treeEntry {
	st := info.Sys().(*syscall.Stat_t)
	return treeEntry{mode: info.Mode(), dev: st.Dev, ino: st.Ino, changed: st.Ctim}
}

func fdPath(f *os.File) string { return fmt.Sprintf("/proc/self/fd/%d", f.Fd()) }

func fileDigest(f *os.File) (string, error) {
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return fmt.Sprintf("%x", h.Sum(nil)), nil
}

// Walk one held directory at a time. Only our own descriptor alias is
// dereferenced: not even an in-tree symlink may become a traversal root.
func snapshotRunTree(runDir string) (map[string]treeEntry, error) {
	pin, err := proof.PinDir(runDir)
	if err != nil {
		return nil, err
	}
	defer pin.Close()
	root, err := pin.BindFile()
	if err != nil {
		return nil, err
	}
	defer root.Close()
	info, err := root.Stat()
	if err != nil {
		return nil, err
	}
	tree := map[string]treeEntry{".": metadata(info)}
	if err := snapshotDir(root, ".", tree); err != nil {
		return nil, err
	}
	if after, err := root.Stat(); err != nil || metadata(after) != tree["."] {
		return nil, errors.New("run changed during snapshot")
	}
	return tree, pin.Verify()
}

func snapshotDir(dir *os.File, rel string, tree map[string]treeEntry) error {
	entries, err := dir.ReadDir(-1)
	if err != nil {
		return err
	}
	for _, entry := range entries {
		name := filepath.Join(fdPath(dir), entry.Name())
		key := filepath.Join(rel, entry.Name())
		st, err := os.Lstat(name)
		if err != nil {
			return err
		}
		record := metadata(st)
		switch {
		case st.Mode()&os.ModeSymlink != 0:
			record.content, err = os.Readlink(name)
		case st.IsDir(), st.Mode().IsRegular():
			record.content, err = snapshotEntry(name, key, st, tree)
		default:
			return errors.New("unexpected special file in run tree")
		}
		if err != nil {
			return err
		}
		tree[key] = record
	}
	return nil
}

func snapshotEntry(name, key string, before os.FileInfo, tree map[string]treeEntry) (string, error) {
	f, err := os.OpenFile(name, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return "", err
	}
	defer f.Close()
	if st, err := f.Stat(); err != nil || !os.SameFile(before, st) {
		return "", proof.ErrUnsafePath
	}
	var hash string
	if before.IsDir() {
		err = snapshotDir(f, key, tree)
	} else {
		hash, err = fileDigest(f)
	}
	if after, e := f.Stat(); e != nil || metadata(before) != metadata(after) {
		return "", errors.New("run changed during snapshot")
	}
	return hash, err
}

type job struct {
	opts      ExportOptions
	parent    *proof.PinnedDir
	before    map[string]treeEntry
	reference []byte
}

func external(run, path string) (string, error) {
	abs, err := filepath.Abs(path)
	if err != nil || path == "" {
		return "", errors.New("missing or invalid external path")
	}
	rel, err := filepath.Rel(run, abs)
	if err != nil || filepath.IsLocal(rel) {
		return "", errors.New("path must be outside --run-dir")
	}
	return abs, nil
}

func readReference(run, name string) ([]byte, error) {
	abs, err := external(run, name)
	if err != nil {
		return nil, err
	}
	f, err := os.OpenFile(abs, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	real, err := os.Readlink(fdPath(f))
	if err != nil || real != abs {
		return nil, errors.New("aliased reference document")
	}
	st, err := f.Stat()
	if err != nil || !singleFile(st) || st.Size() <= 0 || st.Size() > maxDocx {
		return nil, errors.New("invalid reference document")
	}
	data, err := io.ReadAll(io.LimitReader(f, maxDocx+1))
	after, statErr := f.Stat()
	if err != nil || statErr != nil || metadata(st) != metadata(after) || int64(len(data)) != st.Size() {
		return nil, errors.New("changed or unreadable reference document")
	}
	return data, nil
}

func singleFile(st os.FileInfo) bool {
	return st.Mode().IsRegular() && st.Sys().(*syscall.Stat_t).Nlink == 1
}

func checkTarget(root *os.Root, name string) error {
	st, err := root.Lstat(name)
	if errors.Is(err, fs.ErrNotExist) {
		return nil
	}
	if err != nil || !singleFile(st) {
		return errors.New("unsafe DOCX output target")
	}
	return nil
}

func startExport(o ExportOptions) (*job, error) {
	if o.RunDir == "" || !strings.HasSuffix(o.Out, ".docx") {
		return nil, errors.New("export requires --run-dir and an external .docx --out")
	}
	var err error
	if o.RunDir, err = filepath.Abs(o.RunDir); err != nil {
		return nil, err
	}
	if o.Out, err = external(o.RunDir, o.Out); err != nil {
		return nil, err
	}
	j := &job{opts: o}
	if o.ReferenceDocx != "" {
		j.reference, err = readReference(o.RunDir, o.ReferenceDocx)
		if err != nil {
			return nil, fmt.Errorf("--reference-docx: %w", err)
		}
	}
	j.parent, err = proof.PinDir(filepath.Dir(o.Out))
	if err != nil {
		return nil, err
	}
	if err = j.withParent(checkTarget); err == nil {
		j.before, err = snapshotRunTree(o.RunDir)
	}
	if err != nil {
		j.parent.Close()
		return nil, err
	}
	return j, nil
}

// Export snapshots before verification. From the handoff onwards the only
// run access is the independent read-only drift check before publication.
func Export(ctx context.Context, opts ExportOptions) (ExportReceipt, error) {
	if err := ctx.Err(); err != nil {
		return ExportReceipt{}, err
	}
	j, err := startExport(opts)
	if err != nil {
		return ExportReceipt{}, err
	}
	defer j.parent.Close()
	bundle, err := pipeline.LoadVerifiedExportBundle(ctx, pipeline.CheckOptions{
		RunDir: j.opts.RunDir, PolicyPath: opts.PolicyPath, ArchiveManifest: opts.ArchiveManifest, ThroughStage: 7,
	})
	if err != nil {
		return ExportReceipt{}, err
	}
	return j.finish(ctx, bundle)
}

func (j *job) finish(ctx context.Context, b pipeline.ExportBundle) (ExportReceipt, error) {
	data, info, err := j.convert(ctx, b)
	if err != nil {
		return ExportReceipt{}, err
	}
	v, err := ValidateDocx(data, b.PaperTeX, b.ReferencesBib)
	if err != nil {
		return ExportReceipt{}, err
	}
	after, err := snapshotRunTree(j.opts.RunDir)
	if err != nil {
		return ExportReceipt{}, err
	}
	if !maps.Equal(j.before, after) {
		return ExportReceipt{}, errors.New("run changed during export; publication refused")
	}
	if err := ctx.Err(); err != nil {
		return ExportReceipt{}, err
	}
	if err := j.publish(data); err != nil {
		return ExportReceipt{}, err
	}
	return ExportReceipt{
		SchemaVersion: "ar.export_docx.v1", RunID: b.RunID, EffectiveVerdict: b.EffectiveVerdict,
		DecisionSHA256: b.DecisionSHA256, FinalRound: b.FinalRound, BuildMetaSHA256: b.BuildMetaSHA256,
		PaperTeXSHA256: b.PaperTeXSHA256, DocxSHA256: fmt.Sprintf("%x", sha256.Sum256(data)),
		OMMLMathCount: v.OMMLMathCount, BibEntryCount: v.BibEntryCount, CyrillicSourceWords: v.CyrillicSourceWords,
		CyrillicPreservedWords: v.CyrillicPreservedWords, UnresolvedRefs: v.UnresolvedRefs, RunDirUnchanged: true,
		PandocVersion: info.version, PandocSHA256: info.sha,
	}, nil
}

// A descriptor-backed root also keeps same-directory temp creation, cleanup
// and rename confined if an ancestor is renamed during conversion.
func (j *job) withParent(fn func(*os.Root, string) error) error {
	dir, err := j.parent.BindFile()
	if err != nil {
		return err
	}
	defer dir.Close()
	root, err := os.OpenRoot(fdPath(dir))
	if err != nil {
		return err
	}
	defer root.Close()
	if err := fn(root, filepath.Base(j.opts.Out)); err != nil {
		return err
	}
	return j.parent.Verify()
}

func (j *job) publish(data []byte) error {
	return j.withParent(func(root *os.Root, name string) error {
		tmp := ".docx-" + rand.Text()
		f, err := root.OpenFile(tmp, os.O_WRONLY|os.O_CREATE|os.O_EXCL|syscall.O_NOFOLLOW, 0600)
		if err != nil {
			return err
		}
		defer f.Close()
		defer root.Remove(tmp)
		if _, err := f.Write(data); err != nil {
			return err
		}
		if err := f.Chmod(0644); err != nil {
			return err
		}
		if err := f.Sync(); err != nil {
			return err
		}
		if err := checkTarget(root, name); err != nil {
			return err
		}
		if err := j.parent.Verify(); err != nil {
			return err
		}
		if err := sameTarget(f, root, tmp); err != nil {
			return err
		}
		if err := root.Rename(tmp, name); err != nil {
			return err
		}
		dir, err := root.Open(".")
		if err != nil {
			return err
		}
		defer dir.Close()
		return errors.Join(dir.Sync(), sameTarget(f, root, name))
	})
}

func sameTarget(f *os.File, root *os.Root, name string) error {
	a, err := f.Stat()
	b, err2 := root.Lstat(name)
	if err != nil || err2 != nil || !singleFile(b) || !os.SameFile(a, b) {
		return proof.ErrUnsafePath
	}
	return nil
}

type workspace struct {
	in, out, reference *os.File
	bibliography       bool
}

type pandocInfo struct{ version, sha string }

func stageInputs(dir string, b pipeline.ExportBundle) error {
	if err := os.WriteFile(filepath.Join(dir, "paper.tex"), b.PaperTeX, 0600); err != nil {
		return err
	}
	if len(b.ReferencesBib) != 0 {
		if err := os.WriteFile(filepath.Join(dir, "references.bib"), b.ReferencesBib, 0600); err != nil {
			return err
		}
	}
	for name, raw := range b.Figures {
		if !fs.ValidPath(name) || !strings.HasPrefix(name, "figure_inputs/") || strings.Contains(name, "\\") {
			return proof.ErrUnsafePath
		}
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			return err
		}
		if err := os.WriteFile(path, raw, 0600); err != nil {
			return err
		}
	}
	return nil
}

func (j *job) convert(ctx context.Context, b pipeline.ExportBundle) ([]byte, pandocInfo, error) {
	var info pandocInfo
	if err := ctx.Err(); err != nil {
		return nil, info, err
	}
	tmp, err := filepath.EvalSymlinks(os.TempDir())
	if err != nil {
		return nil, info, err
	}
	tmp, err = external(j.opts.RunDir, tmp)
	if err != nil {
		return nil, info, err
	}
	scratch, err := os.MkdirTemp(tmp, "ar-docx-*")
	if err != nil {
		return nil, info, err
	}
	defer os.RemoveAll(scratch)
	in, out := filepath.Join(scratch, "in"), filepath.Join(scratch, "out")
	for _, dir := range []string{in, out} {
		if err := os.Mkdir(dir, 0700); err != nil {
			return nil, info, err
		}
	}
	if err := stageInputs(in, b); err != nil {
		return nil, info, err
	}
	return j.runInWorkspace(ctx, in, out, len(b.ReferencesBib) != 0)
}

func (j *job) runInWorkspace(ctx context.Context, in, out string, bibliography bool) ([]byte, pandocInfo, error) {
	var info pandocInfo
	var err error
	w := workspace{bibliography: bibliography}
	w.in, err = os.OpenFile(in, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_DIRECTORY, 0)
	if err != nil {
		return nil, info, err
	}
	defer w.in.Close()
	output, err := proof.PinDir(out)
	if err != nil {
		return nil, info, err
	}
	defer output.Close()
	w.out, err = output.BindFile()
	if err != nil {
		return nil, info, err
	}
	defer w.out.Close()
	if j.reference != nil {
		path := filepath.Join(filepath.Dir(in), "reference.docx")
		if err := os.WriteFile(path, j.reference, 0400); err != nil {
			return nil, info, err
		}
		w.reference, err = os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW, 0)
		if err != nil {
			return nil, info, err
		}
		defer w.reference.Close()
	}
	run := j.opts.runPandoc
	if run == nil {
		run = j.opts.pandoc
	}
	ctx, cancel := context.WithTimeout(ctx, 120*time.Second)
	defer cancel()
	info, err = run(ctx, w)
	if err != nil {
		return nil, info, err
	}
	if err := ctx.Err(); err != nil {
		return nil, info, err
	}
	data, err := output.ReadFile("staged.docx", maxDocx)
	return data, info, err
}

func openPandoc(path, narrow string) (*os.File, string, error) {
	if path == "" {
		path = "/usr/bin/pandoc"
	}
	abs, err := filepath.Abs(path)
	if err != nil {
		return nil, "", err
	}
	f, err := os.OpenFile(abs, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, "", err
	}
	hash, err := verifyPandoc(f, narrow)
	if err != nil {
		f.Close()
		return nil, "", err
	}
	return f, hash, nil
}

func verifyPandoc(f *os.File, narrow string) (string, error) {
	st, err := f.Stat()
	if err != nil || !st.Mode().IsRegular() || st.Mode().Perm()&0022 != 0 || st.Mode().Perm()&0111 == 0 {
		return "", errors.New("unsafe pandoc executable")
	}
	if uid := st.Sys().(*syscall.Stat_t).Uid; uid != 0 && uid != uint32(os.Geteuid()) {
		return "", errors.New("unsafe pandoc owner")
	}
	hash, err := fileDigest(f)
	if err != nil {
		return "", err
	}
	if !slices.Contains(ApprovedPandocSHA256s, hash) {
		return "", errors.New("unapproved pandoc SHA-256")
	}
	if narrow != "" && (!slices.Contains(ApprovedPandocSHA256s, narrow) || hash != narrow) {
		return "", errors.New("--pandoc-sha256 does not match the approved executable")
	}
	if after, err := f.Stat(); err != nil || metadata(after) != metadata(st) {
		return "", errors.New("pandoc changed while hashing")
	}
	return hash, nil
}

func (o ExportOptions) pandoc(ctx context.Context, w workspace) (pandocInfo, error) {
	bin, hash, err := openPandoc(o.PandocBin, o.PandocSHA256)
	if err != nil {
		return pandocInfo{}, err
	}
	defer bin.Close()
	version, err := w.invoke(ctx, bin, "--version")
	if err != nil {
		return pandocInfo{}, fmt.Errorf("pandoc --version: %w", err)
	}
	first, _, _ := strings.Cut(string(version), "\n")
	if !strings.HasPrefix(first, "pandoc ") {
		return pandocInfo{}, errors.New("invalid pandoc version")
	}
	args := []string{"--from=latex", "--to=docx", "--output=/work/out/staged.docx", "--resource-path=/work/in", "--citeproc"}
	if w.bibliography {
		args = append(args, "--bibliography=references.bib", "--metadata=nocite:@*")
	}
	if w.reference != nil {
		args = append(args, "--reference-doc=/opt/reference.docx")
	}
	if _, err := w.invoke(ctx, bin, append(args, "paper.tex")...); err != nil {
		return pandocInfo{}, fmt.Errorf("pandoc conversion: %w", err)
	}
	return pandocInfo{first, hash}, nil
}

func (w workspace) invoke(ctx context.Context, bin *os.File, args ...string) ([]byte, error) {
	cmd := w.command(ctx, bin, args...)
	out, err := cmd.Output()
	if ctx.Err() != nil {
		return nil, ctx.Err()
	}
	return out, err
}

func (w workspace) command(ctx context.Context, bin *os.File, args ...string) *exec.Cmd {
	files := []*os.File{bin, w.in, w.out}
	argv := []string{
		"--unshare-net", "--unshare-pid", "--die-with-parent", "--new-session", "--tmpfs", "/",
		"--ro-bind", "/usr", "/usr", "--ro-bind", "/lib", "/lib", "--ro-bind", "/lib64", "/lib64", "--symlink", "usr/bin", "/bin",
		"--dev", "/dev", "--proc", "/proc", "--dir", "/tmp",
		"--ro-bind-fd", "3", "/opt/bin/pandoc", "--ro-bind-fd", "4", "/work/in", "--bind-fd", "5", "/work/out",
	}
	if w.reference != nil {
		files = append(files, w.reference)
		argv = append(argv, "--ro-bind-fd", "6", "/opt/reference.docx")
	}
	argv = append(argv, "--remount-ro", "/", "--clearenv", "--setenv", "PATH", "/usr/bin:/bin", "--setenv", "HOME", "/tmp",
		"--setenv", "LANG", "C.UTF-8", "--setenv", "LC_ALL", "C.UTF-8", "--chdir", "/work/in", "--", "/opt/bin/pandoc")
	cmd := exec.CommandContext(ctx, "/usr/bin/bwrap", append(argv, args...)...)
	cmd.ExtraFiles = files
	cmd.Env = []string{"PATH=/usr/bin:/bin", "LANG=C.UTF-8", "LC_ALL=C.UTF-8", "HOME=/tmp"}
	return cmd
}
