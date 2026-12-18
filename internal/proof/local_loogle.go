package proof

import (
	"context"
	"crypto/rand"
	"database/sql"
	json "encoding/json/v2"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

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
	n, err := indexSources(ctx, lean, pin, stmt)
	if err != nil {
		return 0, err
	}
	return n, tx.Commit()
}

func indexRoot(trustDir string, create bool) (*PinnedDir, error) {
	trust, err := PinDir(trustDir)
	if err != nil {
		return nil, err
	}
	defer trust.Close()
	return trust.subdir(indexDir, create)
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
