package proof

import (
	"context"
	"crypto/rand"
	"crypto/sha256"
	"database/sql"
	"encoding/json"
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

func verifyEmbedModelFile(d *PinnedDir, file embedModelFile) error {
	f, key, err := openPrivate(d, file.Name)
	if err != nil {
		return err
	}
	defer f.Close()
	if key.size != file.Size {
		return fmt.Errorf("%w: embedding model size mismatch", ErrInvalid)
	}
	h := sha256.New()
	n, err := io.Copy(h, f)
	if err != nil || n != file.Size || fmt.Sprintf("%x", h.Sum(nil)) != file.SHA256 {
		return fmt.Errorf("%w: embedding model digest mismatch", ErrInvalid)
	}
	return d.checkFile(f, file.Name)
}

func verifyEmbedModelFiles(d *PinnedDir, spec embedModelSpec) (*PinnedDir, error) {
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
	for _, file := range spec.Files {
		if err = verifyEmbedModelFile(modelDir, file); err != nil {
			modelDir.Close()
			return nil, err
		}
	}
	if err = modelDir.Verify(); err != nil {
		modelDir.Close()
		return nil, err
	}
	return modelDir, nil
}

func ProvisionEmbedModel(ctx context.Context, trustDir string, transport http.RoundTripper) error {
	return provisionEmbedModel(ctx, trustDir, pinnedEmbeddedModel, transport)
}

func provisionEmbedModel(ctx context.Context, trustDir string, spec embedModelSpec, transport http.RoundTripper) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if spec.SHA256 != spec.manifestSHA256() || len(spec.Files) == 0 {
		return ErrInvalid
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
	modelDir, err := models.subdir(spec.SHA256, true)
	if err != nil {
		return err
	}
	defer modelDir.Close()
	st, err := modelDir.dir.Stat()
	if err != nil || !st.IsDir() || st.Mode().Perm() != 0700 {
		return ErrUnsafePath
	}
	present := 0
	for _, file := range spec.Files {
		_, lerr := modelDir.root.Lstat(file.Name)
		if lerr == nil {
			if err := verifyEmbedModelFile(modelDir, file); err != nil {
				return err
			}
			present++
		} else if !errors.Is(lerr, fs.ErrNotExist) {
			return ErrUnsafePath
		}
	}
	if present == len(spec.Files) {
		return errors.Join(modelDir.Verify(), models.dir.Sync())
	}
	if present != 0 {
		return fmt.Errorf("%w: partial embedding model directory", ErrInvalid)
	}
	base := transport
	if base == nil {
		base = http.DefaultTransport
	}
	client := &http.Client{
		Transport: base,
		CheckRedirect: func(req *http.Request, via []*http.Request) error {
			if len(via) >= 5 || req.URL.Scheme != "https" {
				return errors.New("non-HTTPS or excessive redirect rejected")
			}
			return nil
		},
	}
	for _, file := range spec.Files {
		if err := ctx.Err(); err != nil {
			return err
		}
		url := spec.URLs[file.Name]
		if !strings.HasPrefix(url, "https://") {
			return fmt.Errorf("%w: provisioning URL must be HTTPS", ErrInvalid)
		}
		tmp := ".provision-" + rand.Text()
		f, err := models.openRegular(tmp, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0600)
		if err != nil {
			return err
		}
		cleanup := func() {
			f.Close()
			_ = models.root.Remove(tmp)
		}
		req, err := http.NewRequestWithContext(ctx, http.MethodGet, url, nil)
		if err != nil {
			cleanup()
			return ErrInvalid
		}
		resp, err := client.Do(req)
		if err != nil {
			cleanup()
			if ctx.Err() != nil {
				return ctx.Err()
			}
			return fmt.Errorf("%w: model download failed", ErrInvalid)
		}
		if resp.StatusCode != http.StatusOK {
			resp.Body.Close()
			cleanup()
			return fmt.Errorf("%w: model download status", ErrInvalid)
		}
		h := sha256.New()
		var count int64
		buf := make([]byte, 64<<10)
		failed := false
		for {
			n, rerr := resp.Body.Read(buf)
			if n > 0 {
				count += int64(n)
				if count > file.Size {
					failed = true
					break
				}
				if _, werr := f.Write(buf[:n]); werr != nil {
					failed = true
					break
				}
				h.Write(buf[:n])
			}
			if rerr == io.EOF {
				break
			}
			if rerr != nil {
				failed = true
				break
			}
		}
		resp.Body.Close()
		if failed || count != file.Size || fmt.Sprintf("%x", h.Sum(nil)) != file.SHA256 {
			cleanup()
			return fmt.Errorf("%w: model size or digest mismatch", ErrInvalid)
		}
		if err = errors.Join(f.Sync(), models.checkFile(f, tmp)); err != nil {
			cleanup()
			return err
		}
		if err = f.Close(); err != nil {
			_ = models.root.Remove(tmp)
			return err
		}
		dest := spec.SHA256 + "/" + file.Name
		if _, lerr := models.root.Lstat(dest); lerr == nil {
			_ = models.root.Remove(tmp)
			return ErrUnsafePath
		} else if !errors.Is(lerr, fs.ErrNotExist) {
			_ = models.root.Remove(tmp)
			return ErrUnsafePath
		}
		if err = models.root.Rename(tmp, dest); err != nil {
			_ = models.root.Remove(tmp)
			return err
		}
		if err = models.dir.Sync(); err != nil {
			return err
		}
	}
	if err = modelDir.Verify(); err != nil {
		return err
	}
	return models.dir.Sync()
}

type semanticBuildInput struct {
	SchemaVersion      string      `json:"schema_version"`
	ManifestSHA256     string      `json:"manifest_sha256"`
	MathlibRev         string      `json:"mathlib_rev"`
	PreludeSHA256      string      `json:"prelude_sha256"`
	DeclarationsSHA256 string      `json:"declarations_sha256"`
	EmbedModelID       string      `json:"embed_model_id"`
	EmbedModelRev      string      `json:"embed_model_rev"`
	EmbedModelSHA256   string      `json:"embed_model_sha256"`
	Dims               int         `json:"dims"`
	Quantization       string      `json:"quantization"`
	Declarations       []LoogleHit `json:"declarations"`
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

func runSemanticBuildDomain(ctx context.Context, rt ToolRuntime, out *os.File, modelDir *PinnedDir, input []byte) ([]byte, error) {
	var binds domainBinds
	defer binds.close()
	mounts, err := pinSemanticScript(rt, &binds)
	if err != nil {
		return nil, err
	}
	modelFD, err := binds.directory(modelDir)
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
	args = append(args, "--ro-bind-fd", modelFD, "/opt/model", "--bind-fd", outFD, "/opt/index.sqlite",
		"--setenv", "PYTHONPATH", "/opt/venv-site", "--setenv", "OPENBLAS_NUM_THREADS", "1",
		"--setenv", "OMP_NUM_THREADS", "1", "--setenv", "MKL_NUM_THREADS", "1",
		"--setenv", "TOKENIZERS_PARALLELISM", "false", "--chdir", "/opt", "--",
		"/usr/bin/prlimit", "--cpu=3600:3600", "--as=4294967296:4294967296", "--",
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
	Runtime  ToolRuntime
	DB       *PinnedDir
	DBName   string
	ModelDir *PinnedDir
	Receipt  SemanticIndexReceipt
	Query    string
	Limit    int
}

var semanticQueryFunc = runSemanticQueryDomain

func validSemanticScore(score float64) bool {
	return !math.IsNaN(score) && !math.IsInf(score, 0) && score >= -1.0 && score <= 2.0
}

func runSemanticQueryDomain(ctx context.Context, deps semanticQueryDeps) ([]semanticCandidate, error) {
	var binds domainBinds
	defer binds.close()
	mounts, err := pinSemanticScript(deps.Runtime, &binds)
	if err != nil {
		return nil, err
	}
	modelFD, err := binds.directory(deps.ModelDir)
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
	args = append(args, "--ro-bind-fd", modelFD, "/opt/model", "--ro-bind-fd", dbFD, "/opt/index.sqlite",
		"--setenv", "PYTHONPATH", "/opt/venv-site", "--setenv", "OPENBLAS_NUM_THREADS", "1",
		"--setenv", "OMP_NUM_THREADS", "1", "--setenv", "MKL_NUM_THREADS", "1",
		"--setenv", "TOKENIZERS_PARALLELISM", "false", "--chdir", "/opt", "--",
		"/usr/bin/prlimit", "--cpu=10:10", "--as=2147483648:2147483648", "--",
		"/usr/bin/python3", "-B", "-s", "/opt/semantic_mathlib.py", "query", "/opt/index.sqlite", "/opt/model")
	raw, err := runDomain(ctx, &binds, args, input)
	if err != nil {
		return nil, err
	}
	var out []semanticCandidate
	if err := json.Unmarshal(raw, &out); err != nil || len(out) > deps.Limit {
		return nil, fmt.Errorf("%w: malformed semantic query response", ErrInvalid)
	}
	for _, hit := range out {
		if !nonempty(hit.Name) || !nonempty(hit.Module) || hit.Line < 1 || !validSemanticScore(hit.Score) {
			return nil, fmt.Errorf("%w: invalid semantic candidate", ErrInvalid)
		}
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
	for _, hit := range hits {
		if !nonempty(hit.Name) || !nonempty(hit.Module) || hit.Line < 1 || !validSemanticScore(hit.Score) ||
			len(hit.Sources) == 0 || len(hit.Sources) > 2 {
			return ErrInvalid
		}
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

func BuildSemanticMathlib(ctx context.Context, rt ToolRuntime, trustDir, leanRoot string) (SemanticIndexReceipt, error) {
	return buildSemanticMathlib(ctx, rt, trustDir, leanRoot, pinnedEmbeddedModel)
}

func buildSemanticMathlib(ctx context.Context, rt ToolRuntime, trustDir, leanRoot string, spec embedModelSpec) (SemanticIndexReceipt, error) {
	var out SemanticIndexReceipt
	if err := ctx.Err(); err != nil {
		return out, err
	}
	if spec.SHA256 != spec.manifestSHA256() {
		return out, ErrInvalid
	}
	policy, err := loadSemanticPolicy(trustDir)
	if err != nil {
		return out, err
	}
	decls, err := ReadPinnedDeclarations(ctx, leanRoot)
	if err != nil {
		return out, err
	}
	pin := mathlibPin{decls.ManifestSHA256, decls.MathlibRev}
	lean, err := PinDir(leanRoot)
	if err != nil {
		return out, err
	}
	defer lean.Close()
	if current, err := manifestPin(lean); err != nil || current != pin {
		return out, fmt.Errorf("%w: changed manifest", ErrInvalid)
	}
	d, err := indexRoot(trustDir, true)
	if err != nil {
		return out, err
	}
	defer d.Close()
	modelDir, err := verifyEmbedModelFiles(d, spec)
	if err != nil {
		return out, err
	}
	defer modelDir.Close()
	lexFinal := pin.hash + semanticSQLiteSuffix
	semFinal := pin.hash + "-" + spec.SHA256 + semanticSQLiteSuffix
	receiptName := pin.hash + "-" + spec.SHA256 + semanticReceiptSuffix
	for _, final := range []string{lexFinal, semFinal, receiptName} {
		st, lerr := d.root.Lstat(final)
		if lerr == nil && !regular(st) || lerr != nil && !errors.Is(lerr, fs.ErrNotExist) {
			return out, ErrUnsafePath
		}
	}
	lexTmp := ".building-loogle-" + rand.Text()
	lf, err := d.openRegular(lexTmp, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return out, err
	}
	lexRenamed := false
	defer func() {
		lf.Close()
		if !lexRenamed {
			_ = d.root.Remove(lexTmp)
		}
	}()
	if _, err = populateIndexFromHits(ctx, lf, pin, decls.Hits); err != nil {
		return out, err
	}
	if err = lf.Sync(); err != nil {
		return out, err
	}
	if err = d.checkFile(lf, lexTmp); err != nil {
		return out, err
	}
	lexSHA, lexSize, err := hashOpenFile(lf)
	if err != nil {
		return out, err
	}
	if st, serr := lf.Stat(); serr != nil || st.Size() != lexSize || !checkPrivateMode(st) {
		return out, fmt.Errorf("%w: build output changed", ErrInvalid)
	}

	semTmp := ".building-semantic-" + rand.Text()
	sf, err := d.openRegular(semTmp, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return out, err
	}
	semRenamed := false
	defer func() {
		sf.Close()
		if !semRenamed {
			_ = d.root.Remove(semTmp)
		}
	}()
	body := semanticBuildInput{
		SchemaVersion: SemanticIndexDBSchema, ManifestSHA256: decls.ManifestSHA256,
		MathlibRev: decls.MathlibRev, PreludeSHA256: decls.PreludeSHA256,
		DeclarationsSHA256: decls.DeclarationsSHA256, EmbedModelID: spec.ID,
		EmbedModelRev: spec.Revision, EmbedModelSHA256: spec.SHA256,
		Dims: spec.Dims, Quantization: spec.Quantization, Declarations: decls.Hits,
	}
	input, err := novelty.Canonical(body)
	if err != nil {
		return out, err
	}
	summaryRaw, err := runSemanticBuildDomain(ctx, rt, sf, modelDir, input)
	if err != nil {
		return out, err
	}
	var summary semanticBuildSummary
	if err := json.Unmarshal(summaryRaw, &summary); err != nil || summary.RowCount != len(decls.Hits) ||
		!hash64Pattern.MatchString(summary.VectorsSHA256) {
		return out, fmt.Errorf("%w: malformed semantic build summary", ErrInvalid)
	}
	for _, side := range []string{semTmp + "-wal", semTmp + "-shm", semTmp + "-journal"} {
		if _, lerr := d.root.Lstat(side); !errors.Is(lerr, fs.ErrNotExist) {
			return out, fmt.Errorf("%w: sqlite sidecar published", ErrInvalid)
		}
	}
	if err = sf.Sync(); err != nil {
		return out, err
	}
	if err = d.checkFile(sf, semTmp); err != nil {
		return out, err
	}
	sqliteSHA, sqliteSize, err := hashOpenFile(sf)
	if err != nil {
		return out, err
	}
	if st, serr := sf.Stat(); serr != nil || st.Size() != sqliteSize || !checkPrivateMode(st) {
		return out, fmt.Errorf("%w: build output changed", ErrInvalid)
	}
	receipt := SemanticIndexReceipt{
		ManifestSHA256: decls.ManifestSHA256, MathlibRev: decls.MathlibRev,
		PreludeSHA256: decls.PreludeSHA256, DeclarationsSHA256: decls.DeclarationsSHA256,
		EmbedModelID: spec.ID, EmbedModelRev: spec.Revision, EmbedModelSHA256: spec.SHA256,
		Dims: spec.Dims, Quantization: spec.Quantization, RowCount: summary.RowCount,
		VectorsSHA256: summary.VectorsSHA256, SQLiteSHA256: sqliteSHA, LoogleSQLiteSHA256: lexSHA,
	}
	if err = receipt.Validate(); err != nil {
		return out, err
	}
	dbCheck, err := openSQLite(sf, true)
	if err != nil {
		return out, err
	}
	err = verifySemanticMetadata(ctx, dbCheck, pin, spec, receipt)
	dbCheck.Close()
	if err != nil {
		return out, err
	}
	if err = verifyPinnedClean(ctx, leanRoot, pin); err != nil {
		return out, err
	}
	if err = d.root.Rename(lexTmp, lexFinal); err != nil {
		return out, err
	}
	lexRenamed = true
	if err = d.root.Rename(semTmp, semFinal); err != nil {
		return out, err
	}
	semRenamed = true
	if err = d.dir.Sync(); err != nil {
		return out, err
	}
	if err = errors.Join(d.checkFile(lf, lexFinal), d.checkFile(sf, semFinal)); err != nil {
		return out, err
	}
	envelope := SemanticIndexEnvelope{SchemaVersion: SemanticIndexEnvelopeSchema, Receipt: receipt, Signature: []byte{}}
	envelope.Signature, err = novelty.SignV3(trustDir, policy, novelty.V4SemanticIndex, envelope)
	if err != nil {
		return out, ErrInvalid
	}
	if err = envelope.Verify(policy); err != nil {
		return out, err
	}
	rawEnv, err := novelty.Canonical(envelope)
	if err != nil {
		return out, err
	}
	if err = d.WriteAtomic(receiptName, rawEnv); err != nil {
		return out, err
	}
	return receipt, nil
}

func QuerySemanticMathlib(ctx context.Context, rt ToolRuntime, trustDir, leanRoot, query string, limit int, hybrid bool) ([]SemanticHit, error) {
	return querySemanticMathlib(ctx, rt, trustDir, leanRoot, query, limit, hybrid, pinnedEmbeddedModel)
}

func querySemanticMathlib(ctx context.Context, rt ToolRuntime, trustDir, leanRoot, query string, limit int, hybrid bool, spec embedModelSpec) ([]SemanticHit, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if !nonempty(strings.TrimSpace(query)) || !utf8.ValidString(query) || len(query) > semanticQueryMaxBytes ||
		limit < 1 || limit > 50 || spec.SHA256 != spec.manifestSHA256() {
		return nil, ErrInvalid
	}
	policy, err := loadSemanticPolicy(trustDir)
	if err != nil {
		return nil, err
	}
	lean, err := PinDir(leanRoot)
	if err != nil {
		return nil, err
	}
	defer lean.Close()
	pin, err := manifestPin(lean)
	if err != nil {
		return nil, err
	}
	d, err := indexRoot(trustDir, false)
	if err != nil {
		return nil, err
	}
	defer d.Close()
	receiptName := pin.hash + "-" + spec.SHA256 + semanticReceiptSuffix
	rf, _, err := openPrivate(d, receiptName)
	if err != nil {
		return nil, err
	}
	rawReceipt, err := d.readOpen(rf, receiptName, 1<<20)
	rf.Close()
	if err != nil {
		return nil, err
	}
	var envelope SemanticIndexEnvelope
	if err = novelty.Decode(rawReceipt, &envelope); err != nil || envelope.Verify(policy) != nil {
		return nil, fmt.Errorf("%w: semantic receipt rejected", ErrInvalid)
	}
	receipt := envelope.Receipt
	if receipt.ManifestSHA256 != pin.hash || receipt.MathlibRev != pin.rev ||
		receipt.EmbedModelID != spec.ID || receipt.EmbedModelRev != spec.Revision ||
		receipt.EmbedModelSHA256 != spec.SHA256 || receipt.Dims != spec.Dims ||
		receipt.Quantization != spec.Quantization {
		return nil, fmt.Errorf("%w: stale semantic receipt", ErrInvalid)
	}
	modelDir, err := verifyEmbedModelFiles(d, spec)
	if err != nil {
		return nil, err
	}
	defer modelDir.Close()
	dbName := pin.hash + "-" + spec.SHA256 + semanticSQLiteSuffix
	semF, semKey, err := openPrivate(d, dbName)
	if err != nil {
		return nil, err
	}
	defer semF.Close()
	cacheKey := semanticCacheKey{
		trustDir: trustDir, dbName: dbName, dev: semKey.dev, ino: semKey.ino,
		ctimeSec: semKey.ctimeSec, ctimeNsec: semKey.ctimeNsec, size: semKey.size,
		manifest: pin.hash, model: spec.SHA256, sqliteSHA: receipt.SQLiteSHA256,
	}
	semanticDBCache.mu.Lock()
	cached := semanticDBCache.ok[cacheKey]
	semanticDBCache.mu.Unlock()
	if !cached {
		semSHA, semSize, err := hashOpenFile(semF)
		if err != nil {
			return nil, err
		}
		if semSize != semKey.size || semSHA != receipt.SQLiteSHA256 {
			return nil, fmt.Errorf("%w: semantic sqlite digest rejected", ErrInvalid)
		}
		checkDB, err := openSQLite(semF, true)
		if err != nil {
			return nil, err
		}
		err = verifySemanticMetadata(ctx, checkDB, pin, spec, receipt)
		checkDB.Close()
		if err != nil {
			return nil, err
		}
		semanticDBCache.mu.Lock()
		semanticDBCache.ok[cacheKey] = true
		semanticDBCache.mu.Unlock()
	}
	semDB, err := openSQLite(semF, true)
	if err != nil {
		return nil, err
	}
	defer semDB.Close()

	var lexHits []LoogleHit
	lexIneligible := false
	if hybrid && receipt.LoogleSQLiteSHA256 == "" {
		return nil, fmt.Errorf("%w: hybrid query requires authenticated lexical inventory", ErrInvalid)
	}
	if hybrid {
		lexName := pin.hash + semanticSQLiteSuffix
		lf, lexKey, err := openPrivate(d, lexName)
		if err != nil {
			return nil, err
		}
		lexSHA, lexSize, err := hashOpenFile(lf)
		if err != nil {
			lf.Close()
			return nil, err
		}
		if lexSize != lexKey.size || lexSHA != receipt.LoogleSQLiteSHA256 {
			lf.Close()
			return nil, fmt.Errorf("%w: lexical inventory digest rejected", ErrInvalid)
		}
		q, parseErr := parseType(query, true)
		if parseErr != nil {
			if errors.Is(parseErr, ErrLoogleSyntaxIneligible) {
				lexIneligible = true
			} else {
				lf.Close()
				return nil, fmt.Errorf("%w: invalid lexical query", ErrInvalid)
			}
		} else {
			lexDB, err := openSQLite(lf, true)
			if err != nil {
				lf.Close()
				return nil, err
			}
			hits, err := searchIndex(ctx, lexDB, pin, q, limit)
			lexDB.Close()
			if err != nil {
				lf.Close()
				return nil, err
			}
			for _, hit := range hits {
				ok, err := semanticEntryExists(ctx, semDB, hit.Name, hit.Module, hit.Signature, hit.Line)
				if err != nil || !ok {
					lf.Close()
					return nil, fmt.Errorf("%w: lexical row not authenticated by signed semantic index", ErrInvalid)
				}
			}
			lexHits = hits
		}
		if err = d.checkFile(lf, lexName); err != nil {
			lf.Close()
			return nil, err
		}
		if st, serr := lf.Stat(); serr != nil || !lexKey.matches(st) {
			lf.Close()
			return nil, ErrUnsafePath
		}
		lf.Close()
	}

	candidates, err := semanticQueryFunc(ctx, semanticQueryDeps{
		Runtime: rt, DB: d, DBName: dbName, ModelDir: modelDir,
		Receipt: receipt, Query: query, Limit: limit,
	})
	if err != nil {
		return nil, err
	}
	if len(candidates) > limit {
		return nil, fmt.Errorf("%w: excessive semantic candidates", ErrInvalid)
	}
	for _, c := range candidates {
		if !nonempty(c.Name) || !nonempty(c.Module) || c.Line < 1 || !validSemanticScore(c.Score) {
			return nil, fmt.Errorf("%w: invalid semantic candidate", ErrInvalid)
		}
		ok, err := semanticEntryExists(ctx, semDB, c.Name, c.Module, c.Signature, c.Line)
		if err != nil || !ok {
			return nil, fmt.Errorf("%w: semantic candidate not in signed entries", ErrInvalid)
		}
	}
	var out []SemanticHit
	if !hybrid || lexIneligible || len(lexHits) == 0 {
		out = denseSemanticHits(candidates, limit)
	} else {
		out = hybridSemanticHits(candidates, lexHits, limit)
	}
	if out == nil {
		out = []SemanticHit{}
	}
	if err = validateSemanticHits(out); err != nil {
		return nil, err
	}
	if err = d.checkFile(semF, dbName); err != nil {
		return nil, err
	}
	if st, serr := semF.Stat(); serr != nil || !semKey.matches(st) {
		return nil, ErrUnsafePath
	}
	if err = modelDir.Verify(); err != nil {
		return nil, err
	}
	if err = d.Verify(); err != nil {
		return nil, err
	}
	if current, err := manifestPin(lean); err != nil || current != pin {
		return nil, fmt.Errorf("%w: changed manifest", ErrInvalid)
	}
	if err = lean.Verify(); err != nil {
		return nil, err
	}
	return out, nil
}
