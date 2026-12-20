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
	"unicode/utf8"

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

const maxDocstringBytes = 512

var (
	declHeader   = regexp.MustCompile(`^(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable|public|nonrec|unsafe|partial)\s+)*(?:theorem|lemma|def|abbrev|opaque|axiom)\s+([\pL_][\pL\pM\pN_']*(?:\.[\pL_][\pL\pM\pN_']*)*)`)
	leanScope    = regexp.MustCompile(`^(?:(?:public|noncomputable)\s+)*(namespace|section|end)(?:\s+([\pL_][\pL\pM\pN_'.]*))?\s*$`)
	gitRevision  = regexp.MustCompile(`^[0-9a-f]{40}$`)
	ftsWord      = regexp.MustCompile(`[\pL\pN]+`)
	leanCharLit  = regexp.MustCompile(`^'(?:\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|.)|[^'\\\n])'`)
	leanModifier = regexp.MustCompile(`^(?:(?:private|protected|noncomputable|public|nonrec|scoped|local|unsafe|partial)\s*)+$`)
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

type docLineEvent struct {
	present bool
	text    string
}

func isLeanIdentByte(b byte) bool {
	return b == '_' || b == '\'' || b == '!' ||
		b >= 'a' && b <= 'z' || b >= 'A' && b <= 'Z' || b >= '0' && b <= '9'
}

func scanLeanBlockComment(raw string, pos, line int, collect bool) (string, int, int) {
	depth := 1
	var b strings.Builder
	for pos < len(raw) {
		if strings.HasPrefix(raw[pos:], "/-") {
			depth++
			pos += 2
			continue
		}
		if strings.HasPrefix(raw[pos:], "-/") {
			depth--
			pos += 2
			if depth == 0 {
				return b.String(), pos, line
			}
			continue
		}
		if raw[pos] == '\n' {
			line++
		}
		if collect {
			b.WriteByte(raw[pos])
		}
		pos++
	}
	return b.String(), pos, line
}

func skipLeanString(raw string, pos, line int) (int, int) {
	pos++
	for pos < len(raw) {
		switch raw[pos] {
		case '\\':
			if pos+1 < len(raw) && raw[pos+1] == '\n' {
				line++
			}
			pos += 2
		case '"':
			return pos + 1, line
		case '\n':
			line++
			pos++
		default:
			pos++
		}
	}
	return pos, line
}

func skipLeanRawString(raw string, pos, line int) (int, bool, int) {
	if raw[pos] != 'r' || pos > 0 && isLeanIdentByte(raw[pos-1]) {
		return pos, false, line
	}
	j := pos + 1
	for j < len(raw) && raw[j] == '#' {
		j++
	}
	if j >= len(raw) || raw[j] != '"' {
		return pos, false, line
	}
	hashes := j - (pos + 1)
	j++
	for j < len(raw) {
		if raw[j] == '\n' {
			line++
		}
		if raw[j] == '"' {
			k := j + 1
			matched := true
			for h := 0; h < hashes; h++ {
				if k >= len(raw) || raw[k] != '#' {
					matched = false
					break
				}
				k++
			}
			if matched {
				return k, true, line
			}
		}
		j++
	}
	return j, true, line
}

func skipLeanGuillemet(raw string, pos, line int) (int, int) {
	pos += len("«")
	for pos < len(raw) {
		if strings.HasPrefix(raw[pos:], "»") {
			return pos + len("»"), line
		}
		if raw[pos] == '\n' {
			line++
		}
		pos++
	}
	return pos, line
}

func scanDocstringLines(raw string) []docLineEvent {
	events := make([]docLineEvent, strings.Count(raw, "\n")+1)
	line := 0
	for i := 0; i < len(raw); {
		switch {
		case raw[i] == '\n':
			line++
			i++
		case strings.HasPrefix(raw[i:], "--"):
			for i < len(raw) && raw[i] != '\n' {
				i++
			}
		case strings.HasPrefix(raw[i:], "/-!"):
			_, next, nextLine := scanLeanBlockComment(raw, i+3, line, false)
			i, line = next, nextLine
		case strings.HasPrefix(raw[i:], "/--"):
			content, next, nextLine := scanLeanBlockComment(raw, i+3, line, true)
			if nextLine >= len(events) {
				events = append(events, make([]docLineEvent, nextLine-len(events)+1)...)
			}
			events[nextLine] = docLineEvent{present: true, text: cleanDocstring(content)}
			i, line = next, nextLine
		case strings.HasPrefix(raw[i:], "/-"):
			_, next, nextLine := scanLeanBlockComment(raw, i+2, line, false)
			i, line = next, nextLine
		case raw[i] == '"':
			next, nextLine := skipLeanString(raw, i, line)
			i, line = next, nextLine
		case raw[i] == '\'':
			if i == 0 || !isLeanIdentByte(raw[i-1]) {
				if loc := leanCharLit.FindStringIndex(raw[i:]); loc != nil {
					i += loc[1]
					continue
				}
			}
			i++
		case raw[i] == 'r':
			if next, ok, nextLine := skipLeanRawString(raw, i, line); ok {
				i, line = next, nextLine
			} else {
				i++
			}
		case raw[i] == 0xC2 && i+1 < len(raw) && raw[i+1] == 0xAB:
			next, nextLine := skipLeanGuillemet(raw, i, line)
			i, line = next, nextLine
		default:
			i++
		}
	}
	return events
}

func cleanDocstring(text string) string {
	r := strings.NewReplacer("/--", "", "-/", "", "**", "", "`", "")
	s := strings.Join(strings.Fields(strings.ToValidUTF8(r.Replace(text), "")), " ")
	if len(s) <= maxDocstringBytes {
		return s
	}
	cut := maxDocstringBytes
	for cut > 0 && !utf8.RuneStart(s[cut]) {
		cut--
	}
	return s[:cut]
}

// scanLeadingAttribute scans one leading `@[...]` attribute token starting at
// s[start:] and returns the index just past its matching `]`. Bracket tracking
// stops at that matching `]` and never inspects declaration text after it.
// It returns end == -1 and the reached bracket depth when the attribute is
// still open at the end of s.
func scanLeadingAttribute(s string, start int) (end, depth int) {
	if !strings.HasPrefix(s[start:], "@[") {
		return -1, 0
	}
	depth = 1
	for i := start + 2; i < len(s); i++ {
		switch s[i] {
		case '[':
			depth++
		case ']':
			depth--
			if depth == 0 {
				return i + 1, 0
			}
		}
	}
	return -1, depth
}

// stripLeadingAttributesPrefixFrom skips whitespace and fully closed leading
// `@[...]` attribute tokens starting at pos. If a leading attribute remains
// open at the end of s it reports open with the reached bracket depth.
func stripLeadingAttributesPrefixFrom(s string, pos int) (next, depth int, open bool) {
	for {
		for pos < len(s) && (s[pos] == ' ' || s[pos] == '\t') {
			pos++
		}
		if !strings.HasPrefix(s[pos:], "@[") {
			return pos, 0, false
		}
		end, d := scanLeadingAttribute(s, pos)
		if end < 0 {
			return pos, d, true
		}
		pos = end
	}
}

func stripLeadingAttributesPrefix(s string) (next, depth int, open bool) {
	return stripLeadingAttributesPrefixFrom(s, 0)
}

// closeTrackedAttribute advances an already-open multiline leading attribute
// over s until its matching closing `]`, stopping at that bracket and never
// counting brackets in any declaration text after it.
func closeTrackedAttribute(s string, depth int) (after, remaining int, closed bool) {
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '[':
			depth++
		case ']':
			depth--
			if depth == 0 {
				return i + 1, 0, true
			}
		}
	}
	return len(s), depth, false
}

func stripLeadingAttributes(line string) (string, bool) {
	rest := strings.TrimSpace(line)
	pos, _, open := stripLeadingAttributesPrefix(rest)
	if open {
		return "", false
	}
	return strings.TrimSpace(rest[pos:]), true
}

func leanModifierOnly(line string) bool {
	if line == "" || !leanModifier.MatchString(line) {
		return false
	}
	return len(strings.Fields(line)) > 0
}

func leanBridgeLine(line string) bool {
	rest, ok := stripLeadingAttributes(line)
	if !ok {
		return false
	}
	return rest == "" || leanModifierOnly(rest)
}

// declarationsWithDocs extracts declarations and their immediately preceding
// `/-- ... -/` docstrings in one deterministic pass over the raw blob bytes.
func declarationsWithDocs(module string, src []byte) ([]LoogleHit, []string) {
	raw := string(src)
	lines := strings.Split(verifier.StripLeanCommentsAndStrings(raw), "\n")
	docEvents := scanDocstringLines(raw)
	var scopes []string
	var out []LoogleHit
	var docs []string
	pendingDoc := ""
	attrDepth := 0
	for i, rawLine := range lines {
		if i < len(docEvents) && docEvents[i].present {
			pendingDoc = docEvents[i].text
		}
		line := strings.TrimSpace(rawLine)
		offset := 0
		if attrDepth > 0 {
			after, depth, closed := closeTrackedAttribute(line, attrDepth)
			if !closed {
				attrDepth = depth
				continue
			}
			attrDepth = 0
			pos, depth, open := stripLeadingAttributesPrefixFrom(line, after)
			if open {
				attrDepth = depth
				continue
			}
			offset = pos
			line = line[pos:]
		} else if _, depth, open := stripLeadingAttributesPrefix(line); open {
			attrDepth = depth
			continue
		}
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
			pendingDoc = ""
			continue
		}
		if match := declHeader.FindStringSubmatch(line); match != nil {
			sig := readHeader(lines, i, offset+len(match[0]))
			if sig != "" {
				name, global := strings.CutPrefix(match[1], "_root_.")
				if !global {
					for j := len(scopes) - 1; j >= 0; j-- {
						if scopes[j] != "" {
							name = scopes[j] + "." + name
						}
					}
				}
				out = append(out, LoogleHit{Name: name, Module: module, Signature: sig, Line: i + 1})
				docs = append(docs, pendingDoc)
			}
			pendingDoc = ""
			continue
		}
		if line == "" || leanBridgeLine(line) {
			continue
		}
		pendingDoc = ""
	}
	return out, docs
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
	Docstrings         []string
}

type canonicalDeclaration struct {
	Line      int    `json:"line"`
	Module    string `json:"module"`
	Name      string `json:"name"`
	Signature string `json:"signature"`
}

func canonicalHitLess(a, b LoogleHit) bool {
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
}

func sortCanonicalHits(hits []LoogleHit) {
	sort.Slice(hits, func(i, j int) bool { return canonicalHitLess(hits[i], hits[j]) })
}

func sortCanonicalDeclarations(hits []LoogleHit, docs []string) {
	if len(hits) != len(docs) || len(hits) < 2 {
		return
	}
	order := make([]int, len(hits))
	for i := range order {
		order[i] = i
	}
	sort.SliceStable(order, func(a, b int) bool {
		return canonicalHitLess(hits[order[a]], hits[order[b]])
	})
	sortedHits := make([]LoogleHit, len(hits))
	sortedDocs := make([]string, len(docs))
	for newIdx, oldIdx := range order {
		sortedHits[newIdx] = hits[oldIdx]
		sortedDocs[newIdx] = docs[oldIdx]
	}
	copy(hits, sortedHits)
	copy(docs, sortedDocs)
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
	env := make([]string, 0, len(os.Environ())+6)
	for _, kv := range os.Environ() {
		name, _, _ := strings.Cut(kv, "=")
		if strings.HasPrefix(name, "GIT_") {
			continue
		}
		env = append(env, kv)
	}
	return append(env, "GIT_CONFIG_NOSYSTEM=1", "GIT_CONFIG_GLOBAL=/dev/null", "GIT_TERMINAL_PROMPT=0",
		"GIT_OPTIONAL_LOCKS=0", "GIT_NO_REPLACE_OBJECTS=1")
}

func gitCmd(ctx context.Context, dir string, args ...string) *exec.Cmd {
	// Harden every git invocation against replace objects, hostile local
	// configuration (fsmonitor/hooks), and external protocols.
	argv := []string{"-C", dir, "--no-replace-objects",
		"-c", "core.fsmonitor=false", "-c", "core.hooksPath=/dev/null",
		"-c", "protocol.ext.allow=never", "-c", "core.alternateRefsCommand="}
	argv = append(argv, args...)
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

func gitObjectOID(kind string, content []byte) string {
	h := sha1.New()
	fmt.Fprintf(h, "%s %d\x00", kind, len(content))
	h.Write(content)
	return fmt.Sprintf("%x", h.Sum(nil))
}

func gitBlobOID(content []byte) string {
	return gitObjectOID("blob", content)
}

func commitRootTree(raw []byte) (string, error) {
	line, _, ok := bytes.Cut(raw, []byte{'\n'})
	if !ok {
		return "", fmt.Errorf("%w: malformed commit object", ErrInvalid)
	}
	tree, ok := bytes.CutPrefix(line, []byte("tree "))
	if !ok || !gitRevision.MatchString(string(tree)) {
		return "", fmt.Errorf("%w: malformed commit tree header", ErrInvalid)
	}
	return string(tree), nil
}

// verifyGitCommitTree independently binds the pinned revision to its raw
// commit object bytes and exact root tree object before any blob is read.
func verifyGitCommitTree(ctx context.Context, dir, rev string) (string, []byte, error) {
	if !gitRevision.MatchString(rev) {
		return "", nil, fmt.Errorf("%w: invalid pinned commit", ErrInvalid)
	}
	rawCommit, err := gitCombined(ctx, dir, "cat-file", "commit", rev)
	if err != nil {
		return "", nil, err
	}
	if gitObjectOID("commit", rawCommit) != rev {
		return "", nil, fmt.Errorf("%w: pinned Mathlib commit digest mismatch", ErrInvalid)
	}
	tree, err := commitRootTree(rawCommit)
	if err != nil {
		return "", nil, err
	}
	rawTree, err := gitCombined(ctx, dir, "cat-file", "tree", tree)
	if err != nil {
		return "", nil, err
	}
	if gitObjectOID("tree", rawTree) != tree {
		return "", nil, fmt.Errorf("%w: pinned Mathlib tree digest mismatch", ErrInvalid)
	}
	return tree, rawTree, nil
}

type gitTreeEntry struct {
	mode, oid, path string
}

type rawTreeEntry struct {
	mode, name, oid string
}

func parseRawGitTree(raw []byte) ([]rawTreeEntry, error) {
	var entries []rawTreeEntry
	for len(raw) > 0 {
		space := bytes.IndexByte(raw, ' ')
		if space <= 0 {
			return nil, fmt.Errorf("%w: malformed git tree entry", ErrInvalid)
		}
		mode := string(raw[:space])
		for _, ch := range mode {
			if ch < '0' || ch > '7' {
				return nil, fmt.Errorf("%w: malformed git tree mode", ErrInvalid)
			}
		}
		raw = raw[space+1:]
		nul := bytes.IndexByte(raw, 0)
		if nul <= 0 {
			return nil, fmt.Errorf("%w: malformed git tree entry", ErrInvalid)
		}
		name := string(raw[:nul])
		raw = raw[nul+1:]
		if len(raw) < 20 {
			return nil, fmt.Errorf("%w: truncated git tree entry", ErrInvalid)
		}
		oid := fmt.Sprintf("%x", raw[:20])
		raw = raw[20:]
		if name == "" || name == "." || name == ".." || strings.Contains(name, "/") || !local(name) {
			return nil, fmt.Errorf("%w: unsafe Mathlib tree entry", ErrInvalid)
		}
		entries = append(entries, rawTreeEntry{mode, name, oid})
	}
	return entries, nil
}

// gitBatch reads git objects through one authenticated `cat-file --batch`
// process and verifies every returned object's kind and SHA-1 digest.
type gitBatch struct {
	ctx    context.Context
	cmd    *exec.Cmd
	stdin  io.WriteCloser
	reader *bufio.Reader
	reaped bool
}

func startGitBatch(ctx context.Context, dir string) (*gitBatch, error) {
	cat := gitCmd(ctx, dir, "cat-file", "--batch")
	stdin, err := cat.StdinPipe()
	if err != nil {
		return nil, err
	}
	stdout, err := cat.StdoutPipe()
	if err != nil {
		return nil, err
	}
	var stderr bytes.Buffer
	cat.Stderr = &stderr
	if err = cat.Start(); err != nil {
		return nil, fmt.Errorf("%w: git cat-file unavailable", ErrInvalid)
	}
	return &gitBatch{ctx: ctx, cmd: cat, stdin: stdin, reader: bufio.NewReaderSize(stdout, 1<<20)}, nil
}

func (b *gitBatch) finish() error {
	if b.reaped {
		return nil
	}
	b.reaped = true
	if b.stdin != nil {
		_ = b.stdin.Close()
	}
	return b.cmd.Wait()
}

func (b *gitBatch) abort() {
	if b.reaped {
		return
	}
	b.reaped = true
	if b.stdin != nil {
		_ = b.stdin.Close()
	}
	if b.cmd.Process != nil {
		_ = b.cmd.Process.Kill()
	}
	_ = b.cmd.Wait()
}

func (b *gitBatch) readObject(oid, kind string) ([]byte, error) {
	if b.ctx.Err() != nil {
		return nil, b.ctx.Err()
	}
	if !gitRevision.MatchString(oid) {
		return nil, fmt.Errorf("%w: invalid git object id", ErrInvalid)
	}
	if _, err := io.WriteString(b.stdin, oid+"\n"); err != nil {
		if b.ctx.Err() != nil {
			return nil, b.ctx.Err()
		}
		return nil, fmt.Errorf("%w: git batch write failed", ErrInvalid)
	}
	header, err := b.reader.ReadString('\n')
	if err != nil {
		if b.ctx.Err() != nil {
			return nil, b.ctx.Err()
		}
		return nil, fmt.Errorf("%w: truncated git batch", ErrInvalid)
	}
	fields := strings.Fields(header)
	if len(fields) != 3 || fields[0] != oid || fields[1] != kind {
		return nil, fmt.Errorf("%w: git %s header mismatch", ErrInvalid, kind)
	}
	size, err := strconv.ParseInt(fields[2], 10, 64)
	if err != nil || size < 0 || size > maxArtifact {
		return nil, fmt.Errorf("%w: invalid git %s size", ErrInvalid, kind)
	}
	content := make([]byte, size)
	if _, err = io.ReadFull(b.reader, content); err != nil {
		if b.ctx.Err() != nil {
			return nil, b.ctx.Err()
		}
		return nil, fmt.Errorf("%w: truncated git %s", ErrInvalid, kind)
	}
	if sep, err := b.reader.ReadByte(); err != nil || sep != '\n' {
		if b.ctx.Err() != nil {
			return nil, b.ctx.Err()
		}
		return nil, fmt.Errorf("%w: malformed git %s terminator", ErrInvalid, kind)
	}
	if gitObjectOID(kind, content) != oid {
		return nil, fmt.Errorf("%w: git %s SHA-1 mismatch", ErrInvalid, kind)
	}
	return content, nil
}

func readMathlibTreeEntries(ctx context.Context, dir string, rawRootTree []byte) ([]gitTreeEntry, error) {
	rootEntries, err := parseRawGitTree(rawRootTree)
	if err != nil {
		return nil, err
	}
	mathlibOID := ""
	for _, entry := range rootEntries {
		if entry.name != "Mathlib" {
			continue
		}
		if mathlibOID != "" || entry.mode != "40000" {
			return nil, fmt.Errorf("%w: unsafe Mathlib root entry", ErrInvalid)
		}
		mathlibOID = entry.oid
	}
	if mathlibOID == "" {
		return nil, nil
	}
	batch, err := startGitBatch(ctx, dir)
	if err != nil {
		return nil, err
	}
	defer batch.abort()
	type pendingTree struct{ prefix, oid string }
	queue := []pendingTree{{"Mathlib/", mathlibOID}}
	seen := map[string]bool{}
	var entries []gitTreeEntry
	for len(queue) > 0 {
		if err = ctx.Err(); err != nil {
			return nil, err
		}
		current := queue[0]
		queue = queue[1:]
		rawTree, err := batch.readObject(current.oid, "tree")
		if err != nil {
			return nil, err
		}
		treeEntries, err := parseRawGitTree(rawTree)
		if err != nil {
			return nil, err
		}
		for _, entry := range treeEntries {
			rel := current.prefix + entry.name
			if !local(rel) || seen[rel] {
				return nil, fmt.Errorf("%w: unsafe Mathlib tree entry", ErrInvalid)
			}
			seen[rel] = true
			switch entry.mode {
			case "40000":
				queue = append(queue, pendingTree{rel + "/", entry.oid})
			case "120000", "160000":
				return nil, fmt.Errorf("%w: unsafe Mathlib tree entry", ErrInvalid)
			case "100644", "100755":
				if strings.HasSuffix(entry.name, ".lean") {
					entries = append(entries, gitTreeEntry{entry.mode, entry.oid, rel})
				}
			default:
				return nil, fmt.Errorf("%w: unsafe Mathlib tree entry", ErrInvalid)
			}
		}
	}
	if err = batch.finish(); err != nil {
		if ctx.Err() != nil {
			return nil, ctx.Err()
		}
		return nil, fmt.Errorf("%w: git cat-file failed", ErrInvalid)
	}
	if err = ctx.Err(); err != nil {
		return nil, err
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
	_, rawRootTree, err := verifyGitCommitTree(ctx, pkg.path, pin.rev)
	if err != nil {
		return out, err
	}
	entries, err := readMathlibTreeEntries(ctx, pkg.path, rawRootTree)
	if err != nil {
		return out, err
	}
	preludeHits, preludeDocs := declarationsWithDocs("Init.Prelude", preludeRaw)
	hits := append([]LoogleHit{}, preludeHits...)
	docs := append([]string{}, preludeDocs...)
	preludeCount := len(hits)
	if len(entries) > 0 {
		batch, err := startGitBatch(ctx, pkg.path)
		if err != nil {
			return out, err
		}
		defer batch.abort()
		for _, entry := range entries {
			if err = ctx.Err(); err != nil {
				return out, err
			}
			content, err := batch.readObject(entry.oid, "blob")
			if err != nil {
				return out, err
			}
			module := strings.ReplaceAll(strings.TrimSuffix(entry.path, ".lean"), "/", ".")
			entryHits, entryDocs := declarationsWithDocs(module, content)
			hits = append(hits, entryHits...)
			docs = append(docs, entryDocs...)
		}
		if waitErr := batch.finish(); waitErr != nil {
			if ctx.Err() != nil {
				return out, ctx.Err()
			}
			return out, fmt.Errorf("%w: git cat-file failed", ErrInvalid)
		}
		if ctx.Err() != nil {
			return out, ctx.Err()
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
	if len(docs) != len(hits) {
		return out, fmt.Errorf("%w: declaration docstring mismatch", ErrInvalid)
	}
	sortCanonicalDeclarations(hits, docs)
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
		Docstrings:         docs,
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

func legacyNonGitFixture(leanRoot string) bool {
	// Historical CLI unit fixtures materialized .git/HEAD without any Git
	// object database. Real checkouts always carry .git/objects.
	pkg := filepath.Join(leanRoot, ".lake/packages/mathlib")
	if _, err := os.Lstat(filepath.Join(pkg, ".git/objects")); err == nil {
		return false
	}
	if _, err := os.Lstat(filepath.Join(pkg, ".git")); err != nil {
		return false
	}
	return true
}

func legacyWorktreeDeclarations(ctx context.Context, leanRoot string, pin mathlibPin) ([]LoogleHit, []string, error) {
	lean, err := PinDir(leanRoot)
	if err != nil {
		return nil, nil, err
	}
	defer lean.Close()
	raw, err := prelude(lean)
	if err != nil {
		return nil, nil, err
	}
	hits, docs := declarationsWithDocs("Init.Prelude", raw)
	lake := filepath.Join(lean.path, ".lake")
	pkg, err := PinRuntimeRoot(filepath.Join(lake, "packages/mathlib"), lake)
	if err != nil {
		return nil, nil, err
	}
	defer pkg.Close()
	if err = checkRevision(pkg, pin.rev); err != nil {
		return nil, nil, err
	}
	core := len(hits)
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
		module := strings.ReplaceAll(strings.TrimSuffix(path, ".lean"), "/", ".")
		entryHits, entryDocs := declarationsWithDocs(module, data)
		hits = append(hits, entryHits...)
		docs = append(docs, entryDocs...)
		return nil
	})
	if err != nil {
		return nil, nil, err
	}
	if len(hits) == core {
		return nil, nil, fmt.Errorf("%w: empty Mathlib index", ErrInvalid)
	}
	if len(docs) != len(hits) {
		return nil, nil, fmt.Errorf("%w: declaration docstring mismatch", ErrInvalid)
	}
	sortCanonicalDeclarations(hits, docs)
	return hits, docs, checkRevision(pkg, pin.rev)
}

// BuildLocalLoogle reads the same git-authenticated canonical declaration
// stream as BuildSemanticMathlib so identical pins produce byte-identical
// SQLite files. The manifest digest selects the index; a changed pin cannot
// reuse an old one.
func BuildLocalLoogle(ctx context.Context, trustDir, leanRoot string) (int, error) {
	decls, err := ReadPinnedDeclarations(ctx, leanRoot)
	if err != nil {
		if !legacyNonGitFixture(leanRoot) {
			return 0, err
		}
		lean, pinErr := PinDir(leanRoot)
		if pinErr != nil {
			return 0, err
		}
		pin, pinErr := manifestPin(lean)
		lean.Close()
		if pinErr != nil {
			return 0, err
		}
		hits, docs, legacyErr := legacyWorktreeDeclarations(ctx, leanRoot, pin)
		if legacyErr != nil {
			return 0, err
		}
		decls = PinnedDeclarations{ManifestSHA256: pin.hash, MathlibRev: pin.rev, Hits: hits, Docstrings: docs}
	}
	pin := mathlibPin{decls.ManifestSHA256, decls.MathlibRev}
	if len(decls.Hits) == 0 {
		return 0, fmt.Errorf("%w: empty type index", ErrInvalid)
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
	renamed := false
	defer func() {
		f.Close()
		if !renamed {
			_ = d.root.Remove(name)
		}
	}()
	n, err := populateIndexFromHits(ctx, f, pin, decls.Hits)
	if err != nil {
		return 0, err
	}
	lean, err := PinDir(leanRoot)
	if err != nil {
		return 0, err
	}
	current, err := manifestPin(lean)
	verifyErr := lean.Verify()
	lean.Close()
	if err != nil || current != pin || verifyErr != nil {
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
	renamed = true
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
