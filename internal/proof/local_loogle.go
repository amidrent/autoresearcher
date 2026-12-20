package proof

import (
	"bufio"
	"bytes"
	"context"
	"crypto/rand"
	"crypto/sha1"
	"database/sql"
	json "encoding/json/v2"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strconv"
	"strings"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
	_ "modernc.org/sqlite"
)

const (
	loogleSchema = "ar.loogle_local.v1"
	indexDir     = "mathlib-index"
)

type LoogleHit struct {
	Name      string `json:"name"`
	Module    string `json:"module"`
	Signature string `json:"signature"`
	Line      int    `json:"line"`
}

var (
	declHeader  = regexp.MustCompile(`^(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable|public|nonrec|unsafe|partial)\s+)*(?:theorem|lemma|def|abbrev|opaque|axiom)\s+([\pL_][\pL\pM\pN_']*(?:\.[\pL_][\pL\pM\pN_']*)*)`)
	leanScope   = regexp.MustCompile(`^(?:(?:public|noncomputable)\s+)*(namespace|section|end)(?:\s+([\pL_][\pL\pM\pN_'.]*))?\s*$`)
	gitRevision = regexp.MustCompile(`^[0-9a-f]{40}$`)
	ftsWord     = regexp.MustCompile(`[\pL\pN]+`)
)

// ErrLoogleSyntaxIneligible marks a pattern that parseType cannot interpret as
// a Lean type (including natural-language queries). Hybrid retrieval may fall
// back to dense-only results only after authenticating the lexical inventory.
var ErrLoogleSyntaxIneligible = errType

// Turn `(x : A) (y : B x) : C x y` into the dependent function type.
// Never put proof text or comments into the type index.
func declarationType(header string) string {
	if strings.HasPrefix(header, ".{") {
		_, rest, ok := strings.Cut(header, "}")
		if !ok {
			return ""
		}
		header = rest
	}
	tokens := typeTokens(header)
	var parts []string
	depth, start := 0, 0
	for i, t := range tokens {
		switch t {
		case "(", "{", "[":
			depth++
		case ")", "}", "]":
			depth--
			if depth < 0 {
				return ""
			}
			if depth == 0 {
				parts = append(parts, strings.Join(tokens[start:i+1], " "))
				start = i + 1
			}
		case ":":
			if depth == 0 {
				if i != start || i == len(tokens)-1 {
					return ""
				}
				parts = append(parts, strings.Join(tokens[i+1:], " "))
				return strings.Join(parts, " → ")
			}
		default:
			if depth == 0 {
				return ""
			}
		}
	}
	return ""
}

func readHeader(lines []string, i, start int) string {
	var b strings.Builder
	for j := i; j < len(lines) && j < i+48; j++ {
		line := strings.TrimSpace(lines[j])
		if j == i {
			line = line[start:]
		} else if line == "" || strings.HasPrefix(line, "|") || leanScope.MatchString(line) || declHeader.MatchString(line) {
			break
		}
		part, _, end := strings.Cut(line, ":=")
		b.WriteString(part)
		if end || strings.HasSuffix(part, " where") {
			break
		}
		b.WriteByte(' ')
		if b.Len() > 16384 {
			return ""
		}
	}
	return declarationType(strings.TrimSuffix(strings.TrimSpace(b.String()), " where"))
}

func declarations(module string, src []byte) []LoogleHit {
	lines := strings.Split(verifier.StripLeanCommentsAndStrings(string(src)), "\n")
	var scopes []string
	var out []LoogleHit
	for i, raw := range lines {
		line := strings.TrimSpace(raw)
		if scope := leanScope.FindStringSubmatch(line); scope != nil {
			switch scope[1] {
			case "namespace":
				scopes = append(scopes, scope[2])
			case "section":
				scopes = append(scopes, "")
			case "end":
				if len(scopes) > 0 {
					scopes = scopes[:len(scopes)-1]
				}
			}
			continue
		}
		match := declHeader.FindStringSubmatch(line)
		if match == nil {
			continue
		}
		sig := readHeader(lines, i, len(match[0]))
		if sig == "" {
			continue
		}
		name, global := strings.CutPrefix(match[1], "_root_.")
		if !global {
			for j := len(scopes) - 1; j >= 0; j-- {
				if scopes[j] != "" {
					name = scopes[j] + "." + name
				}
			}
		}
		out = append(out, LoogleHit{Name: name, Module: module, Signature: sig, Line: i + 1})
	}
	return out
}

type mathlibPin struct{ hash, rev string }

func manifestPin(root *PinnedDir) (mathlibPin, error) {
	data, err := root.ReadFile("lake-manifest.json", 4<<20)
	if err != nil {
		return mathlibPin{}, err
	}
	var m struct {
		Packages []struct {
			Name string `json:"name"`
			Rev  string `json:"rev"`
		} `json:"packages"`
	}
	if err = json.Unmarshal(data, &m); err != nil {
		return mathlibPin{}, err
	}
	var rev string
	for _, pkg := range m.Packages {
		if pkg.Name == "mathlib" {
			if rev != "" || !gitRevision.MatchString(pkg.Rev) {
				return mathlibPin{}, ErrInvalid
			}
			rev = pkg.Rev
		}
	}
	if rev == "" {
		return mathlibPin{}, fmt.Errorf("%w: no pinned Mathlib", ErrInvalid)
	}
	return mathlibPin{digest(data), rev}, nil
}

func checkRevision(pkg *PinnedDir, want string) error {
	data, err := pkg.ReadFile(".git/HEAD", 1024)
	if err != nil {
		return err
	}
	if ref, ok := strings.CutPrefix(strings.TrimSpace(string(data)), "ref: "); ok {
		if !strings.HasPrefix(ref, "refs/") || !local(ref) {
			return ErrUnsafePath
		}
		data, err = pkg.ReadFile(".git/"+ref, 1024)
		if err != nil {
			return err
		}
	}
	if strings.TrimSpace(string(data)) != want {
		return fmt.Errorf("%w: Mathlib revision mismatch", ErrInvalid)
	}
	return nil
}

// List.map and other primitives re-exported by Mathlib actually live in the
// pinned Lean toolchain. Index that source rather than synthesizing signatures.
func prelude(root *PinnedDir) ([]byte, error) {
	raw, err := root.ReadFile("lean-toolchain", 1024)
	if err != nil {
		return nil, err
	}
	tc := strings.NewReplacer("/", "--", ":", "---").Replace(strings.TrimSpace(string(raw)))
	if !local(tc) {
		return nil, ErrUnsafePath
	}
	elan := os.Getenv("ELAN_HOME")
	if elan == "" {
		home, err := os.UserHomeDir()
		if err != nil {
			return nil, err
		}
		elan = filepath.Join(home, ".elan")
	}
	path := filepath.Join(elan, "toolchains", tc)
	d, err := PinRuntimeRoot(path, path)
	if err != nil {
		return nil, err
	}
	defer d.Close()
	return d.ReadFile("src/lean/Init/Prelude.lean", maxArtifact)
}

func openSQLite(f *os.File, readonly bool) (*sql.DB, error) {
	mode := "rw"
	if readonly {
		mode = "ro&immutable=1"
	}
	dsn := fmt.Sprintf("file:/proc/self/fd/%d?mode=%s&_pragma=temp_store(MEMORY)&_pragma=trusted_schema(OFF)", f.Fd(), mode)
	db, err := sql.Open("sqlite", dsn)
	if err != nil {
		return nil, err
	}
	db.SetMaxOpenConns(1)
	return db, nil
}

// PinnedDeclarations is the source-authenticated declaration inventory read
// directly from the pinned Mathlib commit tree and the pinned Lean Prelude.
type PinnedDeclarations struct {
	ManifestSHA256     string
	MathlibRev         string
	PreludeSHA256      string
	DeclarationsSHA256 string
	Hits               []LoogleHit
}

type canonicalDeclaration struct {
	Line      int    `json:"line"`
	Module    string `json:"module"`
	Name      string `json:"name"`
	Signature string `json:"signature"`
}

func declarationsSHA256(hits []LoogleHit) (string, error) {
	items := make([]canonicalDeclaration, len(hits))
	for i, h := range hits {
		items[i] = canonicalDeclaration{h.Line, h.Module, h.Name, h.Signature}
	}
	sort.Slice(items, func(i, j int) bool {
		a, b := items[i], items[j]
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
	raw, err := novelty.Canonical(items)
	if err != nil {
		return "", err
	}
	return digest(raw), nil
}

func safeGitEnv() []string {
	env := make([]string, 0, len(os.Environ())+4)
	for _, kv := range os.Environ() {
		name, _, _ := strings.Cut(kv, "=")
		if strings.HasPrefix(name, "GIT_") {
			continue
		}
		env = append(env, kv)
	}
	return append(env, "GIT_CONFIG_NOSYSTEM=1", "GIT_CONFIG_GLOBAL=/dev/null", "GIT_TERMINAL_PROMPT=0", "GIT_OPTIONAL_LOCKS=0")
}

func gitCmd(ctx context.Context, dir string, args ...string) *exec.Cmd {
	argv := append([]string{"-C", dir}, args...)
	cmd := exec.CommandContext(ctx, "git", argv...)
	cmd.Env = safeGitEnv()
	return cmd
}

func gitCombined(ctx context.Context, dir string, args ...string) ([]byte, error) {
	cmd := gitCmd(ctx, dir, args...)
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if ctx.Err() != nil {
		return nil, ctx.Err()
	}
	if err != nil {
		return nil, fmt.Errorf("%w: git command rejected", ErrInvalid)
	}
	return out, nil
}

func verifyGitCommit(ctx context.Context, dir, rev string) error {
	out, err := gitCombined(ctx, dir, "rev-parse", "--verify", rev+"^{commit}")
	if err != nil {
		return err
	}
	if strings.TrimSpace(string(out)) != rev {
		return fmt.Errorf("%w: pinned Mathlib commit mismatch", ErrInvalid)
	}
	return nil
}

func verifyMathlibStatusClean(ctx context.Context, dir string) error {
	out, err := gitCombined(ctx, dir, "status", "--porcelain", "--untracked-files=all", "--", "Mathlib")
	if err != nil {
		return err
	}
	if len(out) != 0 {
		return fmt.Errorf("%w: dirty or untracked Mathlib working tree", ErrInvalid)
	}
	return nil
}

func verifyMathlibClean(ctx context.Context, lean *PinnedDir, pkg *PinnedDir, pin mathlibPin) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	current, err := manifestPin(lean)
	if err != nil || current != pin {
		return fmt.Errorf("%w: changed manifest", ErrInvalid)
	}
	if err = checkRevision(pkg, pin.rev); err != nil {
		return err
	}
	if err = verifyGitCommit(ctx, pkg.path, pin.rev); err != nil {
		return err
	}
	return verifyMathlibStatusClean(ctx, pkg.path)
}

func gitBlobOID(content []byte) string {
	h := sha1.New()
	fmt.Fprintf(h, "blob %d\x00", len(content))
	h.Write(content)
	return fmt.Sprintf("%x", h.Sum(nil))
}

type gitTreeEntry struct {
	mode, oid, path string
}

func parseTreeEntries(raw []byte) ([]gitTreeEntry, error) {
	var entries []gitTreeEntry
	for len(raw) > 0 {
		record, rest, found := bytes.Cut(raw, []byte{0})
		if !found {
			return nil, fmt.Errorf("%w: malformed git tree", ErrInvalid)
		}
		raw = rest
		if len(record) == 0 {
			continue
		}
		meta, path, ok := bytes.Cut(record, []byte{'\t'})
		fields := strings.Fields(string(meta))
		if !ok || len(fields) != 3 {
			return nil, fmt.Errorf("%w: malformed git tree entry", ErrInvalid)
		}
		mode, kind, oid := fields[0], fields[1], fields[2]
		rel := string(path)
		if !local(rel) || !strings.HasPrefix(rel, "Mathlib/") || !strings.HasSuffix(rel, ".lean") {
			continue
		}
		if kind != "blob" || (mode != "100644" && mode != "100755") || !gitRevision.MatchString(oid) {
			return nil, fmt.Errorf("%w: unsafe Mathlib tree entry", ErrInvalid)
		}
		entries = append(entries, gitTreeEntry{mode, oid, rel})
	}
	sort.Slice(entries, func(i, j int) bool { return entries[i].path < entries[j].path })
	return entries, nil
}

// ReadPinnedDeclarations authenticates the pinned manifest, commit object and
// clean Mathlib working tree, then extracts every Mathlib/**/*.lean blob
// directly from the pinned git commit tree and verifies each git blob SHA-1.
func ReadPinnedDeclarations(ctx context.Context, leanRoot string) (PinnedDeclarations, error) {
	var out PinnedDeclarations
	if err := ctx.Err(); err != nil {
		return out, err
	}
	lean, err := PinDir(leanRoot)
	if err != nil {
		return out, err
	}
	defer lean.Close()
	pin, err := manifestPin(lean)
	if err != nil {
		return out, err
	}
	preludeRaw, err := prelude(lean)
	if err != nil {
		return out, err
	}
	lake := filepath.Join(lean.path, ".lake")
	pkg, err := PinRuntimeRoot(filepath.Join(lake, "packages/mathlib"), lake)
	if err != nil {
		return out, err
	}
	defer pkg.Close()
	if err = verifyMathlibClean(ctx, lean, pkg, pin); err != nil {
		return out, err
	}
	treeRaw, err := gitCombined(ctx, pkg.path, "ls-tree", "-r", "-z", pin.rev, "--", "Mathlib")
	if err != nil {
		return out, err
	}
	entries, err := parseTreeEntries(treeRaw)
	if err != nil {
		return out, err
	}
	var hits []LoogleHit
	for _, hit := range declarations("Init.Prelude", preludeRaw) {
		hits = append(hits, hit)
	}
	preludeCount := len(hits)
	if len(entries) > 0 {
		var oids strings.Builder
		for _, entry := range entries {
			oids.WriteString(entry.oid)
			oids.WriteByte('\n')
		}
		cat := gitCmd(ctx, pkg.path, "cat-file", "--batch")
		cat.Stdin = strings.NewReader(oids.String())
		var stderr bytes.Buffer
		cat.Stderr = &stderr
		stdout, err := cat.StdoutPipe()
		if err != nil {
			return out, err
		}
		if err = cat.Start(); err != nil {
			return out, fmt.Errorf("%w: git cat-file unavailable", ErrInvalid)
		}
		reader := bufio.NewReaderSize(stdout, 1<<20)
		for _, entry := range entries {
			if err = ctx.Err(); err != nil {
				_ = cat.Process.Kill()
				return out, err
			}
			header, err := reader.ReadString('\n')
			if err != nil {
				_ = cat.Process.Kill()
				return out, fmt.Errorf("%w: truncated git batch", ErrInvalid)
			}
			fields := strings.Fields(header)
			if len(fields) != 3 || fields[0] != entry.oid || fields[1] != "blob" {
				_ = cat.Process.Kill()
				return out, fmt.Errorf("%w: git blob header mismatch", ErrInvalid)
			}
			size, err := strconv.ParseInt(fields[2], 10, 64)
			if err != nil || size < 0 || size > maxArtifact {
				_ = cat.Process.Kill()
				return out, fmt.Errorf("%w: invalid git blob size", ErrInvalid)
			}
			content := make([]byte, size)
			if _, err = io.ReadFull(reader, content); err != nil {
				_ = cat.Process.Kill()
				return out, fmt.Errorf("%w: truncated git blob", ErrInvalid)
			}
			if sep, err := reader.ReadByte(); err != nil || sep != '\n' {
				_ = cat.Process.Kill()
				return out, fmt.Errorf("%w: malformed git blob terminator", ErrInvalid)
			}
			if gitBlobOID(content) != entry.oid {
				_ = cat.Process.Kill()
				return out, fmt.Errorf("%w: git blob SHA-1 mismatch", ErrInvalid)
			}
			module := strings.ReplaceAll(strings.TrimSuffix(entry.path, ".lean"), "/", ".")
			for _, hit := range declarations(module, content) {
				hits = append(hits, hit)
			}
		}
		waitErr := cat.Wait()
		if ctx.Err() != nil {
			return out, ctx.Err()
		}
		if waitErr != nil {
			return out, fmt.Errorf("%w: git cat-file failed", ErrInvalid)
		}
		if err = pkg.Verify(); err != nil {
			return out, err
		}
	}
	if err = verifyMathlibClean(ctx, lean, pkg, pin); err != nil {
		return out, err
	}
	if len(hits) == preludeCount {
		return out, fmt.Errorf("%w: empty Mathlib index", ErrInvalid)
	}
	declHash, err := declarationsSHA256(hits)
	if err != nil {
		return out, err
	}
	return PinnedDeclarations{
		ManifestSHA256:     pin.hash,
		MathlibRev:         pin.rev,
		PreludeSHA256:      digest(preludeRaw),
		DeclarationsSHA256: declHash,
		Hits:               hits,
	}, nil
}

func populateIndexFromHits(ctx context.Context, f *os.File, pin mathlibPin, hits []LoogleHit) (int, error) {
	if len(hits) == 0 {
		return 0, fmt.Errorf("%w: empty type index", ErrInvalid)
	}
	db, err := openSQLite(f, false)
	if err != nil {
		return 0, err
	}
	defer db.Close()
	// Only a newly created, disposable file is modified. The published index
	// is immutable and never has WAL/journal sidecars.
	if _, err = db.ExecContext(ctx, `PRAGMA journal_mode=OFF; CREATE TABLE metadata(schema_version,manifest_sha256,mathlib_rev);
		CREATE VIRTUAL TABLE declarations USING fts5(name,module,signature,line UNINDEXED,marker);`); err != nil {
		return 0, err
	}
	tx, err := db.BeginTx(ctx, nil)
	if err != nil {
		return 0, err
	}
	defer tx.Rollback()
	if _, err = tx.ExecContext(ctx, `INSERT INTO metadata VALUES(?,?,?)`, loogleSchema, pin.hash, pin.rev); err != nil {
		return 0, err
	}
	stmt, err := tx.PrepareContext(ctx, `INSERT INTO declarations VALUES(?,?,?,?,'alltypes')`)
	if err != nil {
		return 0, err
	}
	defer stmt.Close()
	for _, hit := range hits {
		if err = ctx.Err(); err != nil {
			return 0, err
		}
		if _, err = stmt.ExecContext(ctx, hit.Name, hit.Module, hit.Signature, hit.Line); err != nil {
			return 0, err
		}
	}
	if err = tx.Commit(); err != nil {
		return 0, err
	}
	return len(hits), nil
}

func indexRoot(trustDir string, create bool) (*PinnedDir, error) {
	trust, err := PinDir(trustDir)
	if err != nil {
		return nil, err
	}
	defer trust.Close()
	return trust.subdir(indexDir, create)
}

func indexSources(ctx context.Context, lean *PinnedDir, pin mathlibPin, insert *sql.Stmt) (int, error) {
	count := 0
	add := func(module string, raw []byte) error {
		for _, hit := range declarations(module, raw) {
			if _, err := insert.ExecContext(ctx, hit.Name, hit.Module, hit.Signature, hit.Line); err != nil {
				return err
			}
			count++
		}
		return nil
	}
	raw, err := prelude(lean)
	if err != nil {
		return 0, err
	}
	if err = add("Init.Prelude", raw); err != nil {
		return 0, err
	}
	coreCount := count
	lake := filepath.Join(lean.path, ".lake")
	pkg, err := PinRuntimeRoot(filepath.Join(lake, "packages/mathlib"), lake)
	if err != nil {
		return 0, err
	}
	defer pkg.Close()
	if err = checkRevision(pkg, pin.rev); err != nil {
		return 0, err
	}
	err = fs.WalkDir(pkg.root.FS(), "Mathlib", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if err = ctx.Err(); err != nil {
			return err
		}
		if d.Type()&fs.ModeSymlink != 0 {
			return ErrUnsafePath
		}
		if d.IsDir() || !strings.HasSuffix(path, ".lean") {
			return nil
		}
		data, err := pkg.ReadFile(path, maxArtifact)
		if err != nil {
			return err
		}
		return add(strings.ReplaceAll(strings.TrimSuffix(path, ".lean"), "/", "."), data)
	})
	if err != nil {
		return 0, err
	}
	if count == coreCount {
		return 0, fmt.Errorf("%w: empty Mathlib index", ErrInvalid)
	}
	return count, checkRevision(pkg, pin.rev)
}

func populateIndex(ctx context.Context, f *os.File, lean *PinnedDir, pin mathlibPin) (int, error) {
	db, err := openSQLite(f, false)
	if err != nil {
		return 0, err
	}
	defer db.Close()
	if _, err = db.ExecContext(ctx, `PRAGMA journal_mode=OFF; CREATE TABLE metadata(schema_version,manifest_sha256,mathlib_rev);
		CREATE VIRTUAL TABLE declarations USING fts5(name,module,signature,line UNINDEXED,marker);`); err != nil {
		return 0, err
	}
	tx, err := db.BeginTx(ctx, nil)
	if err != nil {
		return 0, err
	}
	defer tx.Rollback()
	if _, err = tx.ExecContext(ctx, `INSERT INTO metadata VALUES(?,?,?)`, loogleSchema, pin.hash, pin.rev); err != nil {
		return 0, err
	}
	stmt, err := tx.PrepareContext(ctx, `INSERT INTO declarations VALUES(?,?,?,?,'alltypes')`)
	if err != nil {
		return 0, err
	}
	defer stmt.Close()
	n, err := indexSources(ctx, lean, pin, stmt)
	if err != nil {
		return 0, err
	}
	return n, tx.Commit()
}

// BuildLocalLoogle only reads the pinned local checkout and toolchain. The
// manifest digest selects the index; a changed pin cannot reuse an old one.
func BuildLocalLoogle(ctx context.Context, trustDir, leanRoot string) (int, error) {
	lean, err := PinDir(leanRoot)
	if err != nil {
		return 0, err
	}
	defer lean.Close()
	pin, err := manifestPin(lean)
	if err != nil {
		return 0, err
	}
	d, err := indexRoot(trustDir, true)
	if err != nil {
		return 0, err
	}
	defer d.Close()
	name := ".building-" + rand.Text()
	f, err := d.openRegular(name, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return 0, err
	}
	defer f.Close()
	defer d.root.Remove(name)
	n, err := populateIndex(ctx, f, lean, pin)
	if err != nil {
		return 0, err
	}
	if current, err := manifestPin(lean); err != nil || current != pin {
		return 0, fmt.Errorf("%w: changed manifest", ErrInvalid)
	}
	if err = errors.Join(ctx.Err(), f.Sync(), d.checkFile(f, name)); err != nil {
		return 0, err
	}
	final := pin.hash + ".sqlite"
	st, err := d.root.Lstat(final)
	if err == nil && !regular(st) || err != nil && !errors.Is(err, fs.ErrNotExist) {
		return 0, ErrUnsafePath
	}
	if err = d.root.Rename(name, final); err != nil {
		return 0, err
	}
	return n, errors.Join(d.dir.Sync(), d.checkFile(f, final))
}

// Generate FTS syntax solely from rigid identifier tokens. Metavariables,
// wildcard-only patterns and alpha-renamed binders must not lose candidates.
func prefilter(q *typeExpr) string {
	var terms []string
	seen := map[*typeExpr]bool{}
	var visit func(*typeExpr)
	visit = func(e *typeExpr) {
		if e == nil || seen[e] || len(terms) >= 16 {
			return
		}
		seen[e] = true
		if e.left == nil && !strings.HasPrefix(e.op, "?") && !strings.HasPrefix(e.op, "#") {
			for _, word := range ftsWord.FindAllString(e.op, 16) {
				terms = append(terms, `signature:"`+word+`"`)
			}
		}
		visit(e.left)
		visit(e.right)
	}
	visit(q)
	if len(terms) == 0 {
		return "marker:alltypes"
	}
	slices.Sort(terms)
	return strings.Join(slices.Compact(terms), " AND ")
}

func searchIndex(ctx context.Context, db *sql.DB, pin mathlibPin, q *typeExpr, limit int) ([]LoogleHit, error) {
	var schema, hash, rev string
	if err := db.QueryRowContext(ctx, `SELECT schema_version,manifest_sha256,mathlib_rev FROM metadata`).Scan(&schema, &hash, &rev); err != nil {
		return nil, err
	}
	if schema != loogleSchema || hash != pin.hash || rev != pin.rev {
		return nil, fmt.Errorf("%w: stale type index", ErrInvalid)
	}
	rows, err := db.QueryContext(ctx, `SELECT name,module,signature,line FROM declarations WHERE declarations MATCH ? ORDER BY rowid`, prefilter(q))
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	hits := []LoogleHit{}
	for rows.Next() {
		var hit LoogleHit
		if err = rows.Scan(&hit.Name, &hit.Module, &hit.Signature, &hit.Line); err != nil {
			return nil, err
		}
		candidate, err := parseType(hit.Signature, false)
		if err != nil || !matchType(q, candidate) {
			continue
		}
		hits = append(hits, hit)
		if len(hits) == limit {
			break
		}
	}
	return hits, rows.Err()
}

// LoogleLocal performs an immutable read-only FTS5 search followed by exact
// directional structural matching. The result limit applies after unification.
func LoogleLocal(ctx context.Context, trustDir, leanRoot, pattern string, limit int) ([]LoogleHit, error) {
	if limit < 1 || limit > 100 {
		return nil, ErrInvalid
	}
	q, err := parseType(pattern, true)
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
	name := pin.hash + ".sqlite"
	f, err := d.openRegular(name, os.O_RDONLY, 0)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	db, err := openSQLite(f, true)
	if err != nil {
		return nil, err
	}
	defer db.Close()
	hits, err := searchIndex(ctx, db, pin, q, limit)
	if err != nil {
		return nil, err
	}
	if err = d.checkFile(f, name); err != nil {
		return nil, err
	}
	if current, err := manifestPin(lean); err != nil || current != pin {
		return nil, fmt.Errorf("%w: changed manifest", ErrInvalid)
	}
	return hits, nil
}
