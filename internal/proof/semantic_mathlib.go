package proof

import (
	"bytes"
	"context"
	"crypto/rand"
	"crypto/sha256"
	"database/sql"
	"encoding/base64"
	"encoding/json/jsontext"
	json "encoding/json/v2"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"math"
	"net/http"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"
	"sync"
	"syscall"
	"unicode/utf8"

	"autoresearcher/internal/novelty"
)

const (
	PinnedEmbedModelSHA256      = "f0d8f6eeb64205f9a9172d817e85e86239838408047ea640a8650bf52e0fbb73"
	SemanticIndexEnvelopeSchema = "ar.semantic_index_envelope.v1"
	SemanticIndexDBSchema       = "ar.semantic_mathlib_index.v1"
	embeddedModelID             = "Xenova/bge-small-en-v1.5"
	embeddedModelRevision       = "ea104dacec62c0de699686887e3f920caeb4f3e3"
	embeddedModelQuantization   = "int8_symmetric_unit_norm"
	embeddedModelDims           = 384
	semanticReceiptSuffix       = ".receipt.json"
	semanticSQLiteSuffix        = ".sqlite"
	semanticQueryMaxBytes       = 1024
	semanticRRFK                = 60
	semanticDefaultLimit        = 10
)

var hash64Pattern = regexp.MustCompile(`^[0-9a-f]{64}$`)

type embedModelFile struct {
	Name   string `json:"name"`
	SHA256 string `json:"sha256"`
	Size   int64  `json:"size"`
}

type embedModelManifest struct {
	Dims         int              `json:"dims"`
	Files        []embedModelFile `json:"files"`
	ID           string           `json:"id"`
	Quantization string           `json:"quantization"`
	Revision     string           `json:"revision"`
}

type embedModelSpec struct {
	ID           string
	Revision     string
	SHA256       string
	Quantization string
	Dims         int
	Files        []embedModelFile
	URLs         map[string]string
}

func (m embedModelSpec) manifest() embedModelManifest {
	return embedModelManifest{
		Dims:         m.Dims,
		Files:        slices.Clone(m.Files),
		ID:           m.ID,
		Quantization: m.Quantization,
		Revision:     m.Revision,
	}
}

func (m embedModelSpec) manifestSHA256() string {
	raw, err := novelty.Canonical(m.manifest())
	if err != nil {
		return ""
	}
	return digest(raw)
}

var pinnedEmbeddedModel = embedModelSpec{
	ID:           embeddedModelID,
	Revision:     embeddedModelRevision,
	SHA256:       PinnedEmbedModelSHA256,
	Quantization: embeddedModelQuantization,
	Dims:         embeddedModelDims,
	Files: []embedModelFile{
		{Name: "config.json", SHA256: "fa73f90bf92c8cace1fbcb709626306f2bdbc9ea3e5b5f94b440df9b6aa56350", Size: 683},
		{Name: "model_int8.onnx", SHA256: "bf64d05457cb391fa88d045faf5927a15ea36d96228ddf23ea970087afdc1197", Size: 33760831},
		{Name: "tokenizer.json", SHA256: "d241a60d5e8f04cc1b2b3e9ef7a4921b27bf526d9f6050ab90f9267a1f9e5c66", Size: 711396},
	},
	URLs: map[string]string{
		"config.json":     "https://huggingface.co/Xenova/bge-small-en-v1.5/resolve/ea104dacec62c0de699686887e3f920caeb4f3e3/config.json",
		"model_int8.onnx": "https://huggingface.co/Xenova/bge-small-en-v1.5/resolve/ea104dacec62c0de699686887e3f920caeb4f3e3/onnx/model_int8.onnx",
		"tokenizer.json":  "https://huggingface.co/Xenova/bge-small-en-v1.5/resolve/ea104dacec62c0de699686887e3f920caeb4f3e3/tokenizer.json",
	},
}

type SemanticIndexReceipt struct {
	ManifestSHA256     string `json:"manifest_sha256"`
	MathlibRev         string `json:"mathlib_rev"`
	PreludeSHA256      string `json:"prelude_sha256"`
	DeclarationsSHA256 string `json:"declarations_sha256"`
	EmbedModelID       string `json:"embed_model_id"`
	EmbedModelRev      string `json:"embed_model_rev"`
	EmbedModelSHA256   string `json:"embed_model_sha256"`
	Dims               int    `json:"dims"`
	Quantization       string `json:"quantization"`
	RowCount           int    `json:"row_count"`
	VectorsSHA256      string `json:"vectors_sha256"`
	SQLiteSHA256       string `json:"sqlite_sha256"`
	LoogleSQLiteSHA256 string `json:"loogle_sqlite_sha256"`
}

func (r SemanticIndexReceipt) Validate() error {
	if !hash64Pattern.MatchString(r.ManifestSHA256) || !gitRevision.MatchString(r.MathlibRev) ||
		!hash64Pattern.MatchString(r.PreludeSHA256) || !hash64Pattern.MatchString(r.DeclarationsSHA256) ||
		!nonempty(r.EmbedModelID) || !nonempty(r.EmbedModelRev) || !hash64Pattern.MatchString(r.EmbedModelSHA256) ||
		r.Dims < 1 || r.Dims > 4096 || r.Quantization != embeddedModelQuantization ||
		r.RowCount < 1 || !hash64Pattern.MatchString(r.VectorsSHA256) || !hash64Pattern.MatchString(r.SQLiteSHA256) ||
		(r.LoogleSQLiteSHA256 != "" && !hash64Pattern.MatchString(r.LoogleSQLiteSHA256)) {
		return ErrInvalid
	}
	return nil
}

type SemanticIndexEnvelope struct {
	SchemaVersion string               `json:"schema_version"`
	Receipt       SemanticIndexReceipt `json:"receipt"`
	Signature     []byte               `json:"signature"`
}

func (e SemanticIndexEnvelope) Verify(p novelty.Policy) error {
	if e.SchemaVersion != SemanticIndexEnvelopeSchema || e.Receipt.Validate() != nil || len(e.Signature) != 64 {
		return ErrInvalid
	}
	if !novelty.VerifyV3(p, novelty.V4SemanticIndex, e, e.Signature) {
		return fmt.Errorf("%w: semantic index receipt signature rejected", ErrInvalid)
	}
	return nil
}

// SemanticDefaultLimit returns the default semantic hit limit.
func SemanticDefaultLimit() int { return semanticDefaultLimit }

// SemanticQueryMaxBytes returns the maximum accepted query byte length.
func SemanticQueryMaxBytes() int { return semanticQueryMaxBytes }

func loadSemanticPolicy(trustDir string) (novelty.Policy, error) {
	p, err := novelty.LoadPolicy(filepath.Join(trustDir, "clearance-policy.json"))
	if err != nil {
		return p, fmt.Errorf("%w: invalid clearance policy", ErrInvalid)
	}
	return p, nil
}

func checkPrivateMode(st os.FileInfo) bool {
	return st != nil && st.Mode().IsRegular() && st.Mode().Perm() == 0600 && st.Sys().(*syscall.Stat_t).Nlink == 1
}

type openStat struct {
	dev, ino            uint64
	ctimeSec, ctimeNsec int64
	size                int64
}

func statOf(st os.FileInfo) (openStat, error) {
	if st == nil {
		return openStat{}, ErrUnsafePath
	}
	sys, ok := st.Sys().(*syscall.Stat_t)
	if !ok {
		return openStat{}, ErrUnsafePath
	}
	return openStat{uint64(sys.Dev), sys.Ino, sys.Ctim.Sec, sys.Ctim.Nsec, st.Size()}, nil
}

func (o openStat) matches(st os.FileInfo) bool {
	cur, err := statOf(st)
	return err == nil && cur == o
}

func openPrivate(d *PinnedDir, name string) (*os.File, openStat, error) {
	f, err := d.openRegular(name, os.O_RDONLY, 0)
	if err != nil {
		return nil, openStat{}, err
	}
	st, err := f.Stat()
	if err != nil || !checkPrivateMode(st) {
		f.Close()
		return nil, openStat{}, ErrUnsafePath
	}
	key, err := statOf(st)
	if err != nil {
		f.Close()
		return nil, openStat{}, err
	}
	if err = d.checkFile(f, name); err != nil {
		f.Close()
		return nil, openStat{}, err
	}
	return f, key, nil
}

func hashOpenFile(f *os.File) (string, int64, error) {
	if _, err := f.Seek(0, io.SeekStart); err != nil {
		return "", 0, err
	}
	h := sha256.New()
	n, err := io.Copy(h, f)
	if err != nil {
		return "", 0, err
	}
	if _, err := f.Seek(0, io.SeekStart); err != nil {
		return "", 0, err
	}
	return fmt.Sprintf("%x", h.Sum(nil)), n, nil
}

func openVerifiedEmbedModelFile(d *PinnedDir, file embedModelFile) (*os.File, openStat, error) {
	f, key, err := openPrivate(d, file.Name)
	if err != nil {
		return nil, openStat{}, err
	}
	if key.size != file.Size {
		f.Close()
		return nil, openStat{}, fmt.Errorf("%w: embedding model size mismatch", ErrInvalid)
	}
	sum, n, err := hashOpenFile(f)
	if err != nil || n != file.Size || sum != file.SHA256 {
		f.Close()
		return nil, openStat{}, fmt.Errorf("%w: embedding model digest mismatch", ErrInvalid)
	}
	if err = d.checkFile(f, file.Name); err != nil {
		f.Close()
		return nil, openStat{}, err
	}
	return f, key, nil
}

func verifyEmbedModelFile(d *PinnedDir, file embedModelFile) error {
	f, _, err := openVerifiedEmbedModelFile(d, file)
	if err != nil {
		return err
	}
	return f.Close()
}

type verifiedEmbedFile struct {
	spec embedModelFile
	f    *os.File
	key  openStat
}

// verifiedEmbedModel retains authenticated regular file descriptors through
// the entire Domain-B execution so a path swap cannot substitute model bytes.
type verifiedEmbedModel struct {
	dir   *PinnedDir
	files []verifiedEmbedFile
}

func (m *verifiedEmbedModel) close() error {
	if m == nil {
		return nil
	}
	var errs []error
	for _, file := range m.files {
		errs = append(errs, file.f.Close())
	}
	if m.dir != nil {
		errs = append(errs, m.dir.Close())
	}
	return errors.Join(errs...)
}

func (m *verifiedEmbedModel) verifyFile(i int) error {
	if m == nil || m.dir == nil || i < 0 || i >= len(m.files) {
		return ErrUnsafePath
	}
	vf := m.files[i]
	st, err := vf.f.Stat()
	if err != nil || !checkPrivateMode(st) || !vf.key.matches(st) || st.Size() != vf.spec.Size {
		return ErrUnsafePath
	}
	if err = m.dir.checkFile(vf.f, vf.spec.Name); err != nil {
		return err
	}
	return m.dir.Verify()
}

func (m *verifiedEmbedModel) verify() error {
	if m == nil || len(m.files) == 0 {
		return ErrUnsafePath
	}
	for i := range m.files {
		if err := m.verifyFile(i); err != nil {
			return err
		}
	}
	return m.dir.Verify()
}

func (m *verifiedEmbedModel) bind(b *domainBinds) ([]string, error) {
	args := []string{"--dir", "/opt/model"}
	for i := range m.files {
		dup, err := syscall.Dup(int(m.files[i].f.Fd()))
		if err != nil {
			return nil, err
		}
		f := os.NewFile(uintptr(dup), m.files[i].spec.Name)
		if _, err = f.Seek(0, io.SeekStart); err != nil {
			f.Close()
			return nil, err
		}
		idx := i
		fd := b.add(f, func() error { return m.verifyFile(idx) })
		args = append(args, "--ro-bind-fd", fd, "/opt/model/"+m.files[idx].spec.Name)
	}
	return args, nil
}

func openVerifiedEmbedModel(d *PinnedDir, spec embedModelSpec) (*verifiedEmbedModel, error) {
	if spec.SHA256 == "" || spec.SHA256 != spec.manifestSHA256() || len(spec.Files) == 0 {
		return nil, ErrInvalid
	}
	models, err := d.subdir("models", false)
	if err != nil {
		return nil, err
	}
	defer models.Close()
	modelDir, err := models.subdir(spec.SHA256, false)
	if err != nil {
		return nil, err
	}
	st, err := modelDir.dir.Stat()
	if err != nil || !st.IsDir() || st.Mode().Perm() != 0700 {
		modelDir.Close()
		return nil, ErrUnsafePath
	}
	m := &verifiedEmbedModel{dir: modelDir}
	for _, file := range spec.Files {
		f, key, err := openVerifiedEmbedModelFile(modelDir, file)
		if err != nil {
			m.close()
			return nil, err
		}
		m.files = append(m.files, verifiedEmbedFile{spec: file, f: f, key: key})
	}
	if err = m.verify(); err != nil {
		m.close()
		return nil, err
	}
	return m, nil
}

func validateProvisionSpec(spec embedModelSpec) error {
	if spec.SHA256 == "" || spec.SHA256 != spec.manifestSHA256() || len(spec.Files) == 0 {
		return ErrInvalid
	}
	return nil
}

func newModelHTTPClient(transport http.RoundTripper) *http.Client {
	base := transport
	if base == nil {
		base = http.DefaultTransport
	}
	return &http.Client{
		Transport: base,
		CheckRedirect: func(req *http.Request, via []*http.Request) error {
			if len(via) >= 5 || req.URL.Scheme != "https" {
				return errors.New("non-HTTPS or excessive redirect rejected")
			}
			return nil
		},
	}
}

func safeProvisionEntry(st os.FileInfo) bool {
	if st == nil || !owned(st) {
		return false
	}
	sys := st.Sys().(*syscall.Stat_t)
	return st.Mode().IsRegular() && sys.Nlink == 1
}

func existingModelComplete(models *PinnedDir, spec embedModelSpec) (bool, error) {
	st, err := models.root.Lstat(spec.SHA256)
	if errors.Is(err, fs.ErrNotExist) {
		return false, nil
	}
	if err != nil {
		return false, err
	}
	if !st.IsDir() || st.Mode().Perm() != 0700 || !owned(st) {
		return false, ErrUnsafePath
	}
	modelDir, err := models.subdir(spec.SHA256, false)
	if err != nil {
		return false, err
	}
	defer modelDir.Close()
	entries, err := modelDir.dir.ReadDir(-1)
	if err != nil {
		return false, err
	}
	expected := map[string]bool{}
	for _, file := range spec.Files {
		expected[file.Name] = true
	}
	complete := len(entries) == len(spec.Files)
	for _, entry := range entries {
		info, err := modelDir.root.Lstat(entry.Name())
		if err != nil {
			return false, err
		}
		if !expected[entry.Name()] {
			if info.IsDir() {
				return false, ErrUnsafePath
			}
			complete = false
			continue
		}
		if !safeProvisionEntry(info) {
			if info.Mode().IsRegular() && owned(info) {
				complete = false
				continue
			}
			return false, ErrUnsafePath
		}
	}
	if !complete {
		return false, nil
	}
	for _, file := range spec.Files {
		if err = verifyEmbedModelFile(modelDir, file); err != nil {
			return false, nil
		}
	}
	return true, modelDir.Verify()
}

func writeDownloadedModel(ctx context.Context, client *http.Client, url string, file embedModelFile, f *os.File) error {
	if !strings.HasPrefix(url, "https://") {
		return fmt.Errorf("%w: provisioning URL must be HTTPS", ErrInvalid)
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, url, nil)
	if err != nil {
		return ErrInvalid
	}
	resp, err := client.Do(req)
	if err != nil {
		if ctx.Err() != nil {
			return ctx.Err()
		}
		return fmt.Errorf("%w: model download failed", ErrInvalid)
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return fmt.Errorf("%w: model download status", ErrInvalid)
	}
	h := sha256.New()
	var count int64
	buf := make([]byte, 64<<10)
	for {
		n, rerr := resp.Body.Read(buf)
		if n > 0 {
			count += int64(n)
			if count > file.Size {
				return fmt.Errorf("%w: model size or digest mismatch", ErrInvalid)
			}
			if _, werr := f.Write(buf[:n]); werr != nil {
				return fmt.Errorf("%w: model write failed", ErrInvalid)
			}
			h.Write(buf[:n])
		}
		if rerr == io.EOF {
			break
		}
		if rerr != nil {
			return fmt.Errorf("%w: model download failed", ErrInvalid)
		}
	}
	if count != file.Size || fmt.Sprintf("%x", h.Sum(nil)) != file.SHA256 {
		return fmt.Errorf("%w: model size or digest mismatch", ErrInvalid)
	}
	return nil
}

func downloadModelComponent(ctx context.Context, client *http.Client, spec embedModelSpec, file embedModelFile, stage *PinnedDir) error {
	url := spec.URLs[file.Name]
	if !strings.HasPrefix(url, "https://") {
		return fmt.Errorf("%w: provisioning URL must be HTTPS", ErrInvalid)
	}
	tmp := ".download-" + rand.Text()
	f, err := stage.openRegular(tmp, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return err
	}
	cleanup := func() {
		f.Close()
		_ = stage.root.Remove(tmp)
	}
	if err = writeDownloadedModel(ctx, client, url, file, f); err != nil {
		cleanup()
		return err
	}
	if err = errors.Join(f.Sync(), stage.checkFile(f, tmp)); err != nil {
		cleanup()
		return err
	}
	if err = f.Close(); err != nil {
		_ = stage.root.Remove(tmp)
		return err
	}
	if _, lerr := stage.root.Lstat(file.Name); lerr == nil {
		_ = stage.root.Remove(tmp)
		return ErrUnsafePath
	} else if !errors.Is(lerr, fs.ErrNotExist) {
		_ = stage.root.Remove(tmp)
		return ErrUnsafePath
	}
	if err = stage.root.Rename(tmp, file.Name); err != nil {
		_ = stage.root.Remove(tmp)
		return err
	}
	return stage.dir.Sync()
}

func installStagedModel(models *PinnedDir, stageName string, spec embedModelSpec) error {
	trash := ""
	if st, err := models.root.Lstat(spec.SHA256); err == nil {
		if !st.IsDir() || st.Mode().Perm() != 0700 || !owned(st) {
			return ErrUnsafePath
		}
		trash = ".trash-" + rand.Text()
		if err = models.root.Rename(spec.SHA256, trash); err != nil {
			return err
		}
		if err = models.dir.Sync(); err != nil {
			return err
		}
	} else if !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	if err := models.root.Rename(stageName, spec.SHA256); err != nil {
		if trash != "" {
			_ = models.root.Rename(trash, spec.SHA256)
		}
		return err
	}
	if err := models.dir.Sync(); err != nil {
		return err
	}
	if trash != "" {
		if err := models.root.RemoveAll(trash); err != nil {
			return err
		}
		if err := models.dir.Sync(); err != nil {
			return err
		}
	}
	dest, err := models.subdir(spec.SHA256, false)
	if err != nil {
		return err
	}
	defer dest.Close()
	st, err := dest.dir.Stat()
	if err != nil || !st.IsDir() || st.Mode().Perm() != 0700 {
		return ErrUnsafePath
	}
	for _, file := range spec.Files {
		if err = verifyEmbedModelFile(dest, file); err != nil {
			return err
		}
	}
	if err = dest.Verify(); err != nil {
		return err
	}
	return errors.Join(dest.dir.Sync(), models.dir.Sync())
}

func ProvisionEmbedModel(ctx context.Context, trustDir string, transport http.RoundTripper) error {
	return provisionEmbedModel(ctx, trustDir, pinnedEmbeddedModel, transport)
}

func provisionEmbedModel(ctx context.Context, trustDir string, spec embedModelSpec, transport http.RoundTripper) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if err := validateProvisionSpec(spec); err != nil {
		return err
	}
	d, err := indexRoot(trustDir, true)
	if err != nil {
		return err
	}
	defer d.Close()
	models, err := d.subdir("models", true)
	if err != nil {
		return err
	}
	defer models.Close()
	complete, err := existingModelComplete(models, spec)
	if err != nil {
		return err
	}
	if complete {
		return models.dir.Sync()
	}
	stageName := ".stage-" + rand.Text()
	stage, err := models.subdir(stageName, true)
	if err != nil {
		return err
	}
	installed := false
	defer func() {
		stage.Close()
		if !installed {
			_ = models.root.RemoveAll(stageName)
			_ = models.dir.Sync()
		}
	}()
	if st, err := stage.dir.Stat(); err != nil || !st.IsDir() || st.Mode().Perm() != 0700 {
		return ErrUnsafePath
	}
	client := newModelHTTPClient(transport)
	for _, file := range spec.Files {
		if err := ctx.Err(); err != nil {
			return err
		}
		if err := downloadModelComponent(ctx, client, spec, file, stage); err != nil {
			return err
		}
	}
	for _, file := range spec.Files {
		if err := verifyEmbedModelFile(stage, file); err != nil {
			return err
		}
	}
	if err := stage.Verify(); err != nil {
		return err
	}
	if err := stage.dir.Sync(); err != nil {
		return err
	}
	if err := installStagedModel(models, stageName, spec); err != nil {
		return err
	}
	installed = true
	return nil
}

type semanticBuildDeclaration struct {
	Name      string `json:"name"`
	Module    string `json:"module"`
	Signature string `json:"signature"`
	Line      int    `json:"line"`
	Docstring string `json:"docstring,omitempty"`
}

type semanticBuildInput struct {
	SchemaVersion      string                     `json:"schema_version"`
	ManifestSHA256     string                     `json:"manifest_sha256"`
	MathlibRev         string                     `json:"mathlib_rev"`
	PreludeSHA256      string                     `json:"prelude_sha256"`
	DeclarationsSHA256 string                     `json:"declarations_sha256"`
	EmbedModelID       string                     `json:"embed_model_id"`
	EmbedModelRev      string                     `json:"embed_model_rev"`
	EmbedModelSHA256   string                     `json:"embed_model_sha256"`
	Dims               int                        `json:"dims"`
	Quantization       string                     `json:"quantization"`
	Declarations       []semanticBuildDeclaration `json:"declarations"`
}

func semanticBuildDeclarations(decls PinnedDeclarations) ([]semanticBuildDeclaration, error) {
	if len(decls.Docstrings) != len(decls.Hits) {
		return nil, fmt.Errorf("%w: declaration docstring mismatch", ErrInvalid)
	}
	out := make([]semanticBuildDeclaration, len(decls.Hits))
	for i, hit := range decls.Hits {
		out[i] = semanticBuildDeclaration{Name: hit.Name, Module: hit.Module, Signature: hit.Signature,
			Line: hit.Line, Docstring: decls.Docstrings[i]}
	}
	return out, nil
}

type semanticBuildSummary struct {
	RowCount      int    `json:"row_count"`
	VectorsSHA256 string `json:"vectors_sha256"`
}

func pinSemanticScript(rt ToolRuntime, b *domainBinds) ([]string, error) {
	repo, runtime, err := rt.roots()
	if err != nil {
		return nil, err
	}
	dir, err := pinDir(filepath.Join(repo, "engine/v6"), false, true)
	if err != nil {
		return nil, err
	}
	b.owned = append(b.owned, dir)
	scriptFD, err := b.file(dir, "semantic_mathlib.py")
	if err != nil {
		return nil, err
	}
	site, err := pinSite(runtime)
	if err != nil {
		return nil, err
	}
	b.owned = append(b.owned, site)
	siteFD, err := b.directory(site)
	if err != nil {
		return nil, err
	}
	return []string{"--ro-bind-fd", scriptFD, "/opt/semantic_mathlib.py", "--ro-bind-fd", siteFD, "/opt/venv-site"}, nil
}

func runSemanticBuildDomain(ctx context.Context, rt ToolRuntime, out *os.File, model *verifiedEmbedModel, input []byte) ([]byte, error) {
	var binds domainBinds
	defer binds.close()
	mounts, err := pinSemanticScript(rt, &binds)
	if err != nil {
		return nil, err
	}
	modelArgs, err := model.bind(&binds)
	if err != nil {
		return nil, err
	}
	dup, err := syscall.Dup(int(out.Fd()))
	if err != nil {
		return nil, err
	}
	bindOut := os.NewFile(uintptr(dup), "semantic-out")
	outFD := binds.add(bindOut, func() error {
		st, err := out.Stat()
		if err != nil || !st.Mode().IsRegular() {
			return ErrUnsafePath
		}
		return nil
	})
	args := domainArgs()
	args = append(args, mounts...)
	args = append(args, modelArgs...)
	args = append(args, "--bind-fd", outFD, "/opt/index.sqlite",
		"--setenv", "PYTHONPATH", "/opt/venv-site", "--setenv", "OPENBLAS_NUM_THREADS", "1",
		"--setenv", "OMP_NUM_THREADS", "1", "--setenv", "MKL_NUM_THREADS", "1",
		"--setenv", "TOKENIZERS_PARALLELISM", "false", "--chdir", "/opt", "--",
		"/usr/bin/prlimit", "--cpu=7200:7200", "--as=4294967296:4294967296", "--",
		"/usr/bin/python3", "-B", "-s", "/opt/semantic_mathlib.py", "build", "/opt/index.sqlite", "/opt/model")
	return runDomain(ctx, &binds, args, input)
}

type semanticCandidate struct {
	Name      string  `json:"name"`
	Module    string  `json:"module"`
	Signature string  `json:"signature"`
	Line      int     `json:"line"`
	Score     float64 `json:"score"`
}

type semanticDeclKey struct {
	Name      string
	Module    string
	Line      int
	Signature string
}

func (c semanticCandidate) valid() bool {
	return nonempty(c.Name) && nonempty(c.Module) && nonempty(c.Signature) &&
		c.Line >= 1 && validSemanticScore(c.Score)
}

type semanticQueryRequest struct {
	Query    string `json:"query"`
	Limit    int    `json:"limit"`
	Expected struct {
		SchemaVersion      string `json:"schema_version"`
		ManifestSHA256     string `json:"manifest_sha256"`
		MathlibRev         string `json:"mathlib_rev"`
		PreludeSHA256      string `json:"prelude_sha256"`
		DeclarationsSHA256 string `json:"declarations_sha256"`
		EmbedModelID       string `json:"embed_model_id"`
		EmbedModelRev      string `json:"embed_model_rev"`
		EmbedModelSHA256   string `json:"embed_model_sha256"`
		Dims               int    `json:"dims"`
		Quantization       string `json:"quantization"`
		RowCount           int    `json:"row_count"`
		VectorsSHA256      string `json:"vectors_sha256"`
	} `json:"expected"`
}

type semanticQueryDeps struct {
	Runtime ToolRuntime
	DB      *PinnedDir
	DBName  string
	Model   *verifiedEmbedModel
	Receipt SemanticIndexReceipt
	Query   string
	Limit   int
}

var semanticQueryFunc = runSemanticQueryDomain
var semanticBuildFunc = runSemanticBuildDomain
var semanticModelHook func()

func validSemanticScore(score float64) bool {
	return !math.IsNaN(score) && !math.IsInf(score, 0) && score >= -1.0 && score <= 2.0
}

func decodeSemanticCandidates(raw []byte, limit int) ([]semanticCandidate, error) {
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 || trimmed[0] != '[' {
		return nil, fmt.Errorf("%w: malformed semantic query response", ErrInvalid)
	}
	var wire []struct {
		Name      *string  `json:"name"`
		Module    *string  `json:"module"`
		Signature *string  `json:"signature"`
		Line      *int     `json:"line"`
		Score     *float64 `json:"score"`
	}
	if err := json.Unmarshal(trimmed, &wire, json.RejectUnknownMembers(true), jsontext.AllowDuplicateNames(false)); err != nil {
		return nil, fmt.Errorf("%w: malformed semantic query response", ErrInvalid)
	}
	if len(wire) > limit {
		return nil, fmt.Errorf("%w: excessive semantic candidates", ErrInvalid)
	}
	out := make([]semanticCandidate, 0, len(wire))
	for _, item := range wire {
		if item.Name == nil || item.Module == nil || item.Signature == nil || item.Line == nil || item.Score == nil {
			return nil, fmt.Errorf("%w: incomplete semantic candidate", ErrInvalid)
		}
		c := semanticCandidate{Name: *item.Name, Module: *item.Module, Signature: *item.Signature, Line: *item.Line, Score: *item.Score}
		if !c.valid() {
			return nil, fmt.Errorf("%w: invalid semantic candidate", ErrInvalid)
		}
		out = append(out, c)
	}
	return out, nil
}

func runSemanticQueryDomain(ctx context.Context, deps semanticQueryDeps) ([]semanticCandidate, error) {
	var binds domainBinds
	defer binds.close()
	mounts, err := pinSemanticScript(deps.Runtime, &binds)
	if err != nil {
		return nil, err
	}
	modelArgs, err := deps.Model.bind(&binds)
	if err != nil {
		return nil, err
	}
	dbFD, err := binds.file(deps.DB, deps.DBName)
	if err != nil {
		return nil, err
	}
	var body semanticQueryRequest
	body.Query, body.Limit = deps.Query, deps.Limit
	body.Expected.SchemaVersion = SemanticIndexDBSchema
	body.Expected.ManifestSHA256 = deps.Receipt.ManifestSHA256
	body.Expected.MathlibRev = deps.Receipt.MathlibRev
	body.Expected.PreludeSHA256 = deps.Receipt.PreludeSHA256
	body.Expected.DeclarationsSHA256 = deps.Receipt.DeclarationsSHA256
	body.Expected.EmbedModelID = deps.Receipt.EmbedModelID
	body.Expected.EmbedModelRev = deps.Receipt.EmbedModelRev
	body.Expected.EmbedModelSHA256 = deps.Receipt.EmbedModelSHA256
	body.Expected.Dims = deps.Receipt.Dims
	body.Expected.Quantization = deps.Receipt.Quantization
	body.Expected.RowCount = deps.Receipt.RowCount
	body.Expected.VectorsSHA256 = deps.Receipt.VectorsSHA256
	input, err := novelty.Canonical(body)
	if err != nil {
		return nil, err
	}
	args := domainArgs()
	args = append(args, mounts...)
	args = append(args, modelArgs...)
	args = append(args, "--ro-bind-fd", dbFD, "/opt/index.sqlite",
		"--setenv", "PYTHONPATH", "/opt/venv-site", "--setenv", "OPENBLAS_NUM_THREADS", "1",
		"--setenv", "OMP_NUM_THREADS", "1", "--setenv", "MKL_NUM_THREADS", "1",
		"--setenv", "TOKENIZERS_PARALLELISM", "false", "--chdir", "/opt", "--",
		"/usr/bin/prlimit", "--cpu=10:10", "--as=2147483648:2147483648", "--",
		"/usr/bin/python3", "-B", "-s", "/opt/semantic_mathlib.py", "query", "/opt/index.sqlite", "/opt/model")
	raw, err := runDomain(ctx, &binds, args, input)
	if err != nil {
		return nil, err
	}
	out, err := decodeSemanticCandidates(raw, deps.Limit)
	if err != nil {
		return nil, err
	}
	want := min(deps.Limit, deps.Receipt.RowCount)
	if len(out) != want {
		return nil, fmt.Errorf("%w: incomplete semantic candidate inventory", ErrInvalid)
	}
	return out, nil
}

func verifyPinnedClean(ctx context.Context, leanRoot string, pin mathlibPin) error {
	lean, err := PinDir(leanRoot)
	if err != nil {
		return err
	}
	defer lean.Close()
	lake := filepath.Join(lean.path, ".lake")
	pkg, err := PinRuntimeRoot(filepath.Join(lake, "packages/mathlib"), lake)
	if err != nil {
		return err
	}
	defer pkg.Close()
	return verifyMathlibClean(ctx, lean, pkg, pin)
}

func verifySemanticMetadata(ctx context.Context, db *sql.DB, pin mathlibPin, spec embedModelSpec, receipt SemanticIndexReceipt) error {
	var rows int
	if err := db.QueryRowContext(ctx, `SELECT COUNT(*) FROM metadata`).Scan(&rows); err != nil || rows != 1 {
		return fmt.Errorf("%w: semantic metadata inventory", ErrInvalid)
	}
	var schema, manifest, rev, prelude, declarations string
	var modelID, modelRev, modelSHA, quantization, vectors string
	var dims, rowCount int
	err := db.QueryRowContext(ctx, `SELECT schema_version,manifest_sha256,mathlib_rev,prelude_sha256,declarations_sha256,
		embed_model_id,embed_model_rev,embed_model_sha256,dims,quantization,row_count,vectors_sha256 FROM metadata`).
		Scan(&schema, &manifest, &rev, &prelude, &declarations, &modelID, &modelRev, &modelSHA, &dims, &quantization, &rowCount, &vectors)
	if err != nil {
		return fmt.Errorf("%w: semantic metadata unreadable", ErrInvalid)
	}
	if schema != SemanticIndexDBSchema || manifest != pin.hash || rev != pin.rev ||
		prelude != receipt.PreludeSHA256 || declarations != receipt.DeclarationsSHA256 ||
		modelID != spec.ID || modelRev != spec.Revision || modelSHA != spec.SHA256 ||
		dims != spec.Dims || quantization != spec.Quantization || rowCount != receipt.RowCount ||
		vectors != receipt.VectorsSHA256 || receipt.ManifestSHA256 != pin.hash || receipt.MathlibRev != pin.rev ||
		receipt.EmbedModelID != spec.ID || receipt.EmbedModelRev != spec.Revision ||
		receipt.EmbedModelSHA256 != spec.SHA256 || receipt.Dims != spec.Dims ||
		receipt.Quantization != spec.Quantization {
		return fmt.Errorf("%w: stale or mismatched semantic metadata", ErrInvalid)
	}
	return nil
}

type semanticCacheKey struct {
	trustDir, dbName           string
	dev, ino                   uint64
	ctimeSec, ctimeNsec        int64
	size                       int64
	manifest, model, sqliteSHA string
}

var semanticDBCache = struct {
	mu sync.Mutex
	ok map[semanticCacheKey]bool
}{ok: map[semanticCacheKey]bool{}}

func semanticEntryExists(ctx context.Context, db *sql.DB, name, module, signature string, line int) (bool, error) {
	var one int
	err := db.QueryRowContext(ctx, `SELECT 1 FROM entries WHERE name=? AND module=? AND signature=? AND line=? LIMIT 1`,
		name, module, signature, line).Scan(&one)
	if errors.Is(err, sql.ErrNoRows) {
		return false, nil
	}
	if err != nil {
		return false, err
	}
	return true, nil
}

func denseSemanticHits(candidates []semanticCandidate, limit int) []SemanticHit {
	best := map[string]SemanticHit{}
	for _, c := range candidates {
		key := fmt.Sprintf("%s\x00%s\x00%d\x00%s", c.Name, c.Module, c.Line, c.Signature)
		hit := SemanticHit{Name: c.Name, Module: c.Module, Signature: c.Signature, Line: c.Line, Score: c.Score, Sources: []string{"semantic"}}
		if prev, ok := best[key]; !ok || hit.Score > prev.Score {
			best[key] = hit
		}
	}
	out := make([]SemanticHit, 0, len(best))
	for _, hit := range best {
		out = append(out, hit)
	}
	sortSemanticHits(out)
	if len(out) > limit {
		out = out[:limit]
	}
	return out
}

func sortSemanticHits(out []SemanticHit) {
	sort.Slice(out, func(i, j int) bool {
		a, b := out[i], out[j]
		if a.Score != b.Score {
			return a.Score > b.Score
		}
		if a.Name != b.Name {
			return a.Name < b.Name
		}
		if a.Module != b.Module {
			return a.Module < b.Module
		}
		if a.Line != b.Line {
			return a.Line < b.Line
		}
		return a.Signature < b.Signature
	})
}

func hybridSemanticHits(semantic []semanticCandidate, lexical []LoogleHit, limit int) []SemanticHit {
	type entry struct {
		hit   SemanticHit
		semRk int
		lexRk int
	}
	acc := map[string]*entry{}
	keyOf := func(name, module string, line int, signature string) string {
		return fmt.Sprintf("%s\x00%s\x00%d\x00%s", name, module, line, signature)
	}
	for i, c := range semantic {
		key := keyOf(c.Name, c.Module, c.Line, c.Signature)
		e := acc[key]
		if e == nil {
			e = &entry{hit: SemanticHit{Name: c.Name, Module: c.Module, Signature: c.Signature, Line: c.Line}}
			acc[key] = e
		}
		if e.semRk == 0 {
			e.semRk = i + 1
		}
	}
	for i, h := range lexical {
		key := keyOf(h.Name, h.Module, h.Line, h.Signature)
		e := acc[key]
		if e == nil {
			e = &entry{hit: SemanticHit{Name: h.Name, Module: h.Module, Signature: h.Signature, Line: h.Line}}
			acc[key] = e
		}
		if e.lexRk == 0 {
			e.lexRk = i + 1
		}
	}
	out := make([]SemanticHit, 0, len(acc))
	for _, e := range acc {
		score := 0.0
		if e.semRk > 0 {
			score += 1.0 / float64(semanticRRFK+e.semRk)
			e.hit.Sources = append(e.hit.Sources, "semantic")
		}
		if e.lexRk > 0 {
			score += 1.0 / float64(semanticRRFK+e.lexRk)
			e.hit.Sources = append(e.hit.Sources, "loogle")
		}
		e.hit.Score = score
		out = append(out, e.hit)
	}
	sortSemanticHits(out)
	if len(out) > limit {
		out = out[:limit]
	}
	return out
}

func validateSemanticHits(hits []SemanticHit) error {
	seenIdentities := map[semanticDeclKey]bool{}
	for _, hit := range hits {
		if !nonempty(hit.Name) || !nonempty(hit.Module) || !nonempty(hit.Signature) || hit.Line < 1 ||
			!validSemanticScore(hit.Score) || len(hit.Sources) == 0 || len(hit.Sources) > 2 {
			return ErrInvalid
		}
		key := semanticDeclKey{hit.Name, hit.Module, hit.Line, hit.Signature}
		if seenIdentities[key] {
			return ErrInvalid
		}
		seenIdentities[key] = true
		seen := map[string]bool{}
		for _, src := range hit.Sources {
			if (src != "semantic" && src != "loogle") || seen[src] {
				return ErrInvalid
			}
			seen[src] = true
		}
	}
	return nil
}

// SemanticHit is one ranked semantic (or hybrid) Mathlib declaration hit.
type SemanticHit struct {
	Name      string   `json:"name"`
	Module    string   `json:"module"`
	Signature string   `json:"signature"`
	Line      int      `json:"line"`
	Score     float64  `json:"score"`
	Sources   []string `json:"sources"`
}

type semanticBuildState struct {
	spec        embedModelSpec
	decls       PinnedDeclarations
	pin         mathlibPin
	lean        *PinnedDir
	root        *PinnedDir
	model       *verifiedEmbedModel
	lexFinal    string
	semFinal    string
	receiptName string
}

func (s *semanticBuildState) close() error {
	var errs []error
	if s.model != nil {
		errs = append(errs, s.model.close())
	}
	if s.root != nil {
		errs = append(errs, s.root.Close())
	}
	if s.lean != nil {
		errs = append(errs, s.lean.Close())
	}
	return errors.Join(errs...)
}

func openSemanticBuildState(ctx context.Context, trustDir, leanRoot string, spec embedModelSpec) (*semanticBuildState, error) {
	if err := validateProvisionSpec(spec); err != nil {
		return nil, err
	}
	if _, err := loadSemanticPolicy(trustDir); err != nil {
		return nil, err
	}
	decls, err := ReadPinnedDeclarations(ctx, leanRoot)
	if err != nil {
		return nil, err
	}
	if len(decls.Docstrings) != len(decls.Hits) {
		return nil, fmt.Errorf("%w: declaration docstring mismatch", ErrInvalid)
	}
	pin := mathlibPin{decls.ManifestSHA256, decls.MathlibRev}
	lean, err := PinDir(leanRoot)
	if err != nil {
		return nil, err
	}
	if current, err := manifestPin(lean); err != nil || current != pin {
		lean.Close()
		return nil, fmt.Errorf("%w: changed manifest", ErrInvalid)
	}
	d, err := indexRoot(trustDir, true)
	if err != nil {
		lean.Close()
		return nil, err
	}
	model, err := openVerifiedEmbedModel(d, spec)
	if err != nil {
		errors.Join(d.Close())
		lean.Close()
		return nil, err
	}
	st := &semanticBuildState{spec: spec, decls: decls, pin: pin, lean: lean, root: d, model: model,
		lexFinal:    pin.hash + semanticSQLiteSuffix,
		semFinal:    pin.hash + "-" + spec.SHA256 + semanticSQLiteSuffix,
		receiptName: pin.hash + "-" + spec.SHA256 + semanticReceiptSuffix}
	for _, name := range []string{st.lexFinal, st.semFinal, st.receiptName} {
		info, lerr := d.root.Lstat(name)
		if lerr == nil && !regular(info) || lerr != nil && !errors.Is(lerr, fs.ErrNotExist) {
			st.close()
			return nil, ErrUnsafePath
		}
	}
	return st, nil
}

func buildLexicalTemp(ctx context.Context, d *PinnedDir, pin mathlibPin, hits []LoogleHit) (string, *os.File, string, error) {
	name := ".building-loogle-" + rand.Text()
	f, err := d.openRegular(name, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return "", nil, "", err
	}
	fail := func(cause error) (string, *os.File, string, error) {
		f.Close()
		_ = d.root.Remove(name)
		return "", nil, "", cause
	}
	if _, err = populateIndexFromHits(ctx, f, pin, hits); err != nil {
		return fail(err)
	}
	if err = errors.Join(f.Sync(), d.checkFile(f, name)); err != nil {
		return fail(err)
	}
	sha, size, err := hashOpenFile(f)
	if err != nil {
		return fail(err)
	}
	if st, serr := f.Stat(); serr != nil || st.Size() != size || !checkPrivateMode(st) {
		return fail(fmt.Errorf("%w: build output changed", ErrInvalid))
	}
	return name, f, sha, nil
}

func runBuildDomainAndVerify(ctx context.Context, rt ToolRuntime, st *semanticBuildState, semName string, sf *os.File, input []byte) (semanticBuildSummary, error) {
	var summary semanticBuildSummary
	if semanticModelHook != nil {
		semanticModelHook()
	}
	summaryRaw, runErr := semanticBuildFunc(ctx, rt, sf, st.model, input)
	if verifyErr := st.model.verify(); verifyErr != nil {
		return summary, verifyErr
	}
	if runErr != nil {
		return summary, runErr
	}
	if err := novelty.Decode(summaryRaw, &summary); err != nil || summary.RowCount != len(st.decls.Hits) ||
		!hash64Pattern.MatchString(summary.VectorsSHA256) {
		return summary, fmt.Errorf("%w: malformed semantic build summary", ErrInvalid)
	}
	for _, side := range []string{semName + "-wal", semName + "-shm", semName + "-journal"} {
		if _, lerr := st.root.root.Lstat(side); !errors.Is(lerr, fs.ErrNotExist) {
			return summary, fmt.Errorf("%w: sqlite sidecar published", ErrInvalid)
		}
	}
	return summary, nil
}

type semanticRowKey struct {
	name, module, signature string
	line                    int
}

type canonicalVectorRow struct {
	Line      int    `json:"line"`
	Module    string `json:"module"`
	Name      string `json:"name"`
	Signature string `json:"signature"`
	Vector    string `json:"vector"`
}

func expectedSemanticRows(hits []LoogleHit) map[semanticRowKey]bool {
	out := make(map[semanticRowKey]bool, len(hits))
	for _, hit := range hits {
		out[semanticRowKey{hit.Name, hit.Module, hit.Signature, hit.Line}] = true
	}
	return out
}

func computeVectorsSHA256(rows []canonicalVectorRow) (string, error) {
	sort.Slice(rows, func(i, j int) bool {
		a, b := rows[i], rows[j]
		if a.Module != b.Module {
			return a.Module < b.Module
		}
		if a.Line != b.Line {
			return a.Line < b.Line
		}
		if a.Name != b.Name {
			return a.Name < b.Name
		}
		return a.Signature < b.Signature
	})
	h := sha256.New()
	for _, row := range rows {
		raw, err := novelty.Canonical(row)
		if err != nil {
			return "", err
		}
		h.Write(raw)
		h.Write([]byte{'\n'})
	}
	return fmt.Sprintf("%x", h.Sum(nil)), nil
}

func verifySemanticEntries(ctx context.Context, db *sql.DB, decls PinnedDeclarations, spec embedModelSpec, summary semanticBuildSummary) error {
	expected := expectedSemanticRows(decls.Hits)
	rows, err := db.QueryContext(ctx, `SELECT name,module,signature,line,vector FROM entries`)
	if err != nil {
		return err
	}
	defer rows.Close()
	seen := map[semanticRowKey]bool{}
	var vectors []canonicalVectorRow
	for rows.Next() {
		var hit LoogleHit
		var vec []byte
		if err = rows.Scan(&hit.Name, &hit.Module, &hit.Signature, &hit.Line, &vec); err != nil {
			return err
		}
		key := semanticRowKey{hit.Name, hit.Module, hit.Signature, hit.Line}
		if !expected[key] || seen[key] || len(vec) != spec.Dims {
			return fmt.Errorf("%w: semantic entries inventory mismatch", ErrInvalid)
		}
		seen[key] = true
		vectors = append(vectors, canonicalVectorRow{Line: hit.Line, Module: hit.Module, Name: hit.Name,
			Signature: hit.Signature, Vector: base64.StdEncoding.EncodeToString(vec)})
	}
	if err = rows.Err(); err != nil {
		return err
	}
	if len(seen) != len(expected) || len(seen) != summary.RowCount {
		return fmt.Errorf("%w: semantic entries row count mismatch", ErrInvalid)
	}
	got, err := computeVectorsSHA256(vectors)
	if err != nil || got != summary.VectorsSHA256 {
		return fmt.Errorf("%w: semantic vectors digest mismatch", ErrInvalid)
	}
	return nil
}

func verifySemanticDeclarations(ctx context.Context, db *sql.DB, decls PinnedDeclarations, summary semanticBuildSummary) error {
	expected := expectedSemanticRows(decls.Hits)
	rows, err := db.QueryContext(ctx, `SELECT name,module,signature,line FROM declarations`)
	if err != nil {
		return err
	}
	defer rows.Close()
	seen := map[semanticRowKey]bool{}
	var hits []LoogleHit
	for rows.Next() {
		var hit LoogleHit
		if err = rows.Scan(&hit.Name, &hit.Module, &hit.Signature, &hit.Line); err != nil {
			return err
		}
		key := semanticRowKey{hit.Name, hit.Module, hit.Signature, hit.Line}
		if !expected[key] || seen[key] {
			return fmt.Errorf("%w: semantic declarations inventory mismatch", ErrInvalid)
		}
		seen[key] = true
		hits = append(hits, hit)
	}
	if err = rows.Err(); err != nil {
		return err
	}
	if len(seen) != len(expected) || len(seen) != summary.RowCount {
		return fmt.Errorf("%w: semantic declarations row count mismatch", ErrInvalid)
	}
	got, err := declarationsSHA256(hits)
	if err != nil || got != decls.DeclarationsSHA256 {
		return fmt.Errorf("%w: semantic declarations digest mismatch", ErrInvalid)
	}
	return nil
}

func verifyBuiltSemanticSQLite(ctx context.Context, sf *os.File, st *semanticBuildState, summary semanticBuildSummary) error {
	db, err := openSQLite(sf, true)
	if err != nil {
		return err
	}
	defer db.Close()
	receipt := SemanticIndexReceipt{
		ManifestSHA256: st.decls.ManifestSHA256, MathlibRev: st.decls.MathlibRev,
		PreludeSHA256: st.decls.PreludeSHA256, DeclarationsSHA256: st.decls.DeclarationsSHA256,
		EmbedModelID: st.spec.ID, EmbedModelRev: st.spec.Revision, EmbedModelSHA256: st.spec.SHA256,
		Dims: st.spec.Dims, Quantization: st.spec.Quantization, RowCount: summary.RowCount,
		VectorsSHA256: summary.VectorsSHA256,
	}
	if err = verifySemanticMetadata(ctx, db, st.pin, st.spec, receipt); err != nil {
		return err
	}
	if err = verifySemanticEntries(ctx, db, st.decls, st.spec, summary); err != nil {
		return err
	}
	return verifySemanticDeclarations(ctx, db, st.decls, summary)
}

func BuildSemanticMathlib(ctx context.Context, rt ToolRuntime, trustDir, leanRoot string) (SemanticIndexReceipt, error) {
	return buildSemanticMathlib(ctx, rt, trustDir, leanRoot, pinnedEmbeddedModel)
}

func buildSemanticMathlib(ctx context.Context, rt ToolRuntime, trustDir, leanRoot string, spec embedModelSpec) (SemanticIndexReceipt, error) {
	var out SemanticIndexReceipt
	if err := ctx.Err(); err != nil {
		return out, err
	}
	st, err := openSemanticBuildState(ctx, trustDir, leanRoot, spec)
	if err != nil {
		return out, err
	}
	defer st.close()
	lexName, lexF, lexSHA, err := buildLexicalTemp(ctx, st.root, st.pin, st.decls.Hits)
	if err != nil {
		return out, err
	}
	defer func() { lexF.Close(); _ = st.root.root.Remove(lexName) }()
	semName := ".building-semantic-" + rand.Text()
	semF, err := st.root.openRegular(semName, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return out, err
	}
	defer func() { semF.Close(); _ = st.root.root.Remove(semName) }()
	declarations, err := semanticBuildDeclarations(st.decls)
	if err != nil {
		return out, err
	}
	body := semanticBuildInput{
		SchemaVersion: SemanticIndexDBSchema, ManifestSHA256: st.decls.ManifestSHA256,
		MathlibRev: st.decls.MathlibRev, PreludeSHA256: st.decls.PreludeSHA256,
		DeclarationsSHA256: st.decls.DeclarationsSHA256, EmbedModelID: spec.ID,
		EmbedModelRev: spec.Revision, EmbedModelSHA256: spec.SHA256,
		Dims: spec.Dims, Quantization: spec.Quantization, Declarations: declarations,
	}
	input, err := novelty.Canonical(body)
	if err != nil {
		return out, err
	}
	summary, err := runBuildDomainAndVerify(ctx, rt, st, semName, semF, input)
	if err != nil {
		return out, err
	}
	if err = errors.Join(semF.Sync(), st.root.checkFile(semF, semName)); err != nil {
		return out, err
	}
	sqliteSHA, sqliteSize, err := hashOpenFile(semF)
	if err != nil {
		return out, err
	}
	if info, serr := semF.Stat(); serr != nil || info.Size() != sqliteSize || !checkPrivateMode(info) {
		return out, fmt.Errorf("%w: build output changed", ErrInvalid)
	}
	if err = verifyBuiltSemanticSQLite(ctx, semF, st, summary); err != nil {
		return out, err
	}
	receipt := SemanticIndexReceipt{
		ManifestSHA256: st.decls.ManifestSHA256, MathlibRev: st.decls.MathlibRev,
		PreludeSHA256: st.decls.PreludeSHA256, DeclarationsSHA256: st.decls.DeclarationsSHA256,
		EmbedModelID: spec.ID, EmbedModelRev: spec.Revision, EmbedModelSHA256: spec.SHA256,
		Dims: spec.Dims, Quantization: spec.Quantization, RowCount: summary.RowCount,
		VectorsSHA256: summary.VectorsSHA256, SQLiteSHA256: sqliteSHA, LoogleSQLiteSHA256: lexSHA,
	}
	if err = receipt.Validate(); err != nil {
		return out, err
	}
	if err = publishSemanticBuildRP(ctx, trustDir, st, lexName, semName, lexF, semF, receipt); err != nil {
		return out, err
	}
	return receipt, nil
}

func publishSemanticBuildRP(ctx context.Context, trustDir string, st *semanticBuildState, lexName, semName string,
	lexF, semF *os.File, receipt SemanticIndexReceipt) error {
	if err := verifyPinnedClean(ctx, st.lean.path, st.pin); err != nil {
		return err
	}
	if err := st.root.root.Rename(lexName, st.lexFinal); err != nil {
		return err
	}
	if err := st.root.root.Rename(semName, st.semFinal); err != nil {
		return err
	}
	if err := st.root.dir.Sync(); err != nil {
		return err
	}
	if err := errors.Join(st.root.checkFile(lexF, st.lexFinal), st.root.checkFile(semF, st.semFinal)); err != nil {
		return err
	}
	policy, err := loadSemanticPolicy(trustDir)
	if err != nil {
		return err
	}
	envelope := SemanticIndexEnvelope{SchemaVersion: SemanticIndexEnvelopeSchema, Receipt: receipt, Signature: []byte{}}
	envelope.Signature, err = novelty.SignV3(trustDir, policy, novelty.V4SemanticIndex, envelope)
	if err != nil {
		return ErrInvalid
	}
	if err = envelope.Verify(policy); err != nil {
		return err
	}
	rawEnv, err := novelty.Canonical(envelope)
	if err != nil {
		return err
	}
	return st.root.WriteAtomic(st.receiptName, rawEnv)
}

type semanticQueryState struct {
	pin     mathlibPin
	lean    *PinnedDir
	root    *PinnedDir
	receipt SemanticIndexReceipt
	model   *verifiedEmbedModel
	semF    *os.File
	semKey  openStat
	dbName  string
	semDB   *sql.DB
}

func (s *semanticQueryState) close() error {
	var errs []error
	if s.semDB != nil {
		errs = append(errs, s.semDB.Close())
	}
	if s.semF != nil {
		errs = append(errs, s.semF.Close())
	}
	if s.model != nil {
		errs = append(errs, s.model.close())
	}
	if s.root != nil {
		errs = append(errs, s.root.Close())
	}
	if s.lean != nil {
		errs = append(errs, s.lean.Close())
	}
	return errors.Join(errs...)
}

func validateSemanticQuery(ctx context.Context, query string, limit int, spec embedModelSpec) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if !nonempty(strings.TrimSpace(query)) || !utf8.ValidString(query) || len(query) > semanticQueryMaxBytes ||
		limit < 1 || limit > 50 || spec.SHA256 != spec.manifestSHA256() {
		return ErrInvalid
	}
	return nil
}

func loadVerifiedSemanticReceipt(trustDir string, d *PinnedDir, lean *PinnedDir, pin mathlibPin, spec embedModelSpec, policy novelty.Policy) (SemanticIndexReceipt, error) {
	receiptName := pin.hash + "-" + spec.SHA256 + semanticReceiptSuffix
	rf, _, err := openPrivate(d, receiptName)
	if err != nil {
		return SemanticIndexReceipt{}, err
	}
	rawReceipt, err := d.readOpen(rf, receiptName, 1<<20)
	rf.Close()
	if err != nil {
		return SemanticIndexReceipt{}, err
	}
	var envelope SemanticIndexEnvelope
	if err = novelty.Decode(rawReceipt, &envelope); err != nil || envelope.Verify(policy) != nil {
		return SemanticIndexReceipt{}, fmt.Errorf("%w: semantic receipt rejected", ErrInvalid)
	}
	receipt := envelope.Receipt
	if receipt.ManifestSHA256 != pin.hash || receipt.MathlibRev != pin.rev ||
		receipt.EmbedModelID != spec.ID || receipt.EmbedModelRev != spec.Revision ||
		receipt.EmbedModelSHA256 != spec.SHA256 || receipt.Dims != spec.Dims ||
		receipt.Quantization != spec.Quantization {
		return SemanticIndexReceipt{}, fmt.Errorf("%w: stale semantic receipt", ErrInvalid)
	}
	return receipt, nil
}

func verifySemanticDBCache(ctx context.Context, trustDir string, d *PinnedDir, semF *os.File, semKey openStat, dbName string,
	pin mathlibPin, spec embedModelSpec, receipt SemanticIndexReceipt) error {
	cacheKey := semanticCacheKey{
		trustDir: trustDir, dbName: dbName, dev: semKey.dev, ino: semKey.ino,
		ctimeSec: semKey.ctimeSec, ctimeNsec: semKey.ctimeNsec, size: semKey.size,
		manifest: pin.hash, model: spec.SHA256, sqliteSHA: receipt.SQLiteSHA256,
	}
	semanticDBCache.mu.Lock()
	cached := semanticDBCache.ok[cacheKey]
	semanticDBCache.mu.Unlock()
	if cached {
		return nil
	}
	semSHA, semSize, err := hashOpenFile(semF)
	if err != nil {
		return err
	}
	if semSize != semKey.size || semSHA != receipt.SQLiteSHA256 {
		return fmt.Errorf("%w: semantic sqlite digest rejected", ErrInvalid)
	}
	checkDB, err := openSQLite(semF, true)
	if err != nil {
		return err
	}
	err = verifySemanticMetadata(ctx, checkDB, pin, spec, receipt)
	checkDB.Close()
	if err != nil {
		return err
	}
	semanticDBCache.mu.Lock()
	semanticDBCache.ok[cacheKey] = true
	semanticDBCache.mu.Unlock()
	return nil
}

func openSemanticQueryState(ctx context.Context, trustDir, leanRoot string, spec embedModelSpec) (*semanticQueryState, error) {
	policy, err := loadSemanticPolicy(trustDir)
	if err != nil {
		return nil, err
	}
	lean, err := PinDir(leanRoot)
	if err != nil {
		return nil, err
	}
	pin, err := manifestPin(lean)
	if err != nil {
		lean.Close()
		return nil, err
	}
	d, err := indexRoot(trustDir, false)
	if err != nil {
		lean.Close()
		return nil, err
	}
	st := &semanticQueryState{pin: pin, lean: lean, root: d}
	receipt, err := loadVerifiedSemanticReceipt(trustDir, d, lean, pin, spec, policy)
	if err != nil {
		st.close()
		return nil, err
	}
	st.receipt = receipt
	model, err := openVerifiedEmbedModel(d, spec)
	if err != nil {
		st.close()
		return nil, err
	}
	st.model = model
	dbName := pin.hash + "-" + spec.SHA256 + semanticSQLiteSuffix
	semF, semKey, err := openPrivate(d, dbName)
	if err != nil {
		st.close()
		return nil, err
	}
	st.semF, st.semKey, st.dbName = semF, semKey, dbName
	if err = verifySemanticDBCache(ctx, trustDir, d, semF, semKey, dbName, pin, spec, receipt); err != nil {
		st.close()
		return nil, err
	}
	semDB, err := openSQLite(semF, true)
	if err != nil {
		st.close()
		return nil, err
	}
	st.semDB = semDB
	return st, nil
}

func lexicalSemanticHits(ctx context.Context, st *semanticQueryState, query string, limit int) ([]LoogleHit, bool, error) {
	lexName := st.pin.hash + semanticSQLiteSuffix
	lf, lexKey, err := openPrivate(st.root, lexName)
	if err != nil {
		return nil, false, err
	}
	defer lf.Close()
	lexSHA, lexSize, err := hashOpenFile(lf)
	if err != nil {
		return nil, false, err
	}
	if lexSize != lexKey.size || lexSHA != st.receipt.LoogleSQLiteSHA256 {
		return nil, false, fmt.Errorf("%w: lexical inventory digest rejected", ErrInvalid)
	}
	q, parseErr := parseType(query, true)
	lexIneligible := false
	var hits []LoogleHit
	if parseErr != nil {
		if !errors.Is(parseErr, ErrLoogleSyntaxIneligible) {
			return nil, false, fmt.Errorf("%w: invalid lexical query", ErrInvalid)
		}
		lexIneligible = true
	} else {
		lexDB, err := openSQLite(lf, true)
		if err != nil {
			return nil, false, err
		}
		hits, err = searchIndex(ctx, lexDB, st.pin, q, limit)
		lexDB.Close()
		if err != nil {
			return nil, false, err
		}
		for _, hit := range hits {
			ok, err := semanticEntryExists(ctx, st.semDB, hit.Name, hit.Module, hit.Signature, hit.Line)
			if err != nil || !ok {
				return nil, false, fmt.Errorf("%w: lexical row not authenticated by signed semantic index", ErrInvalid)
			}
		}
	}
	if err = st.root.checkFile(lf, lexName); err != nil {
		return nil, false, err
	}
	if info, serr := lf.Stat(); serr != nil || !lexKey.matches(info) {
		return nil, false, ErrUnsafePath
	}
	return hits, lexIneligible, nil
}

func runSemanticQueryCandidates(ctx context.Context, rt ToolRuntime, st *semanticQueryState, query string, limit int) ([]semanticCandidate, error) {
	if semanticModelHook != nil {
		semanticModelHook()
	}
	candidates, err := semanticQueryFunc(ctx, semanticQueryDeps{
		Runtime: rt, DB: st.root, DBName: st.dbName, Model: st.model,
		Receipt: st.receipt, Query: query, Limit: limit,
	})
	if verifyErr := st.model.verify(); verifyErr != nil {
		return nil, verifyErr
	}
	if err != nil {
		return nil, err
	}
	want := min(limit, st.receipt.RowCount)
	if len(candidates) != want {
		return nil, fmt.Errorf("%w: incomplete semantic candidate inventory", ErrInvalid)
	}
	seen := make(map[semanticDeclKey]bool, len(candidates))
	for _, c := range candidates {
		if !c.valid() {
			return nil, fmt.Errorf("%w: invalid semantic candidate", ErrInvalid)
		}
		key := semanticDeclKey{c.Name, c.Module, c.Line, c.Signature}
		if seen[key] {
			return nil, fmt.Errorf("%w: duplicate semantic candidate identity", ErrInvalid)
		}
		seen[key] = true
		ok, err := semanticEntryExists(ctx, st.semDB, c.Name, c.Module, c.Signature, c.Line)
		if err != nil || !ok {
			return nil, fmt.Errorf("%w: semantic candidate not in signed entries", ErrInvalid)
		}
	}
	return candidates, nil
}

func verifySemanticQueryPost(st *semanticQueryState) error {
	if err := st.root.checkFile(st.semF, st.dbName); err != nil {
		return err
	}
	if info, err := st.semF.Stat(); err != nil || !st.semKey.matches(info) {
		return ErrUnsafePath
	}
	if err := st.model.verify(); err != nil {
		return err
	}
	if err := st.root.Verify(); err != nil {
		return err
	}
	if current, err := manifestPin(st.lean); err != nil || current != st.pin {
		return fmt.Errorf("%w: changed manifest", ErrInvalid)
	}
	return st.lean.Verify()
}

func QuerySemanticMathlib(ctx context.Context, rt ToolRuntime, trustDir, leanRoot, query string, limit int, hybrid bool) ([]SemanticHit, error) {
	return querySemanticMathlib(ctx, rt, trustDir, leanRoot, query, limit, hybrid, pinnedEmbeddedModel)
}

func querySemanticMathlib(ctx context.Context, rt ToolRuntime, trustDir, leanRoot, query string, limit int, hybrid bool, spec embedModelSpec) ([]SemanticHit, error) {
	if err := validateSemanticQuery(ctx, query, limit, spec); err != nil {
		return nil, err
	}
	st, err := openSemanticQueryState(ctx, trustDir, leanRoot, spec)
	if err != nil {
		return nil, err
	}
	defer st.close()
	var lexHits []LoogleHit
	lexIneligible := false
	if hybrid {
		if st.receipt.LoogleSQLiteSHA256 == "" {
			return nil, fmt.Errorf("%w: hybrid query requires authenticated lexical inventory", ErrInvalid)
		}
		lexHits, lexIneligible, err = lexicalSemanticHits(ctx, st, query, limit)
		if err != nil {
			return nil, err
		}
	}
	candidates, err := runSemanticQueryCandidates(ctx, rt, st, query, limit)
	if err != nil {
		return nil, err
	}
	want := min(limit, st.receipt.RowCount)
	var out []SemanticHit
	if !hybrid || lexIneligible || len(lexHits) == 0 {
		out = denseSemanticHits(candidates, limit)
		if len(out) != want {
			return nil, fmt.Errorf("%w: incomplete semantic result inventory", ErrInvalid)
		}
	} else {
		out = hybridSemanticHits(candidates, lexHits, limit)
		if len(out) < want || len(out) > limit {
			return nil, fmt.Errorf("%w: incomplete semantic result inventory", ErrInvalid)
		}
	}
	if out == nil {
		out = []SemanticHit{}
	}
	if err = validateSemanticHits(out); err != nil {
		return nil, err
	}
	if err = verifySemanticQueryPost(st); err != nil {
		return nil, err
	}
	return out, nil
}
