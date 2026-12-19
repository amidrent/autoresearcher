package studio

import (
	"errors"
	"maps"
	"regexp"
	"slices"
	"strings"

	"autoresearcher/internal/pipeline"
)

// LeanNode describes explicit, locally resolvable references, not elaborator
// dependencies. Both endpoints are one-based physical lines (inclusive).
type LeanNode struct {
	ID       string   `json:"id"`
	Name     string   `json:"name"`
	Kind     string   `json:"kind"`
	File     string   `json:"file"`
	Start    int      `json:"start"`
	End      int      `json:"end"`
	Deps     []string `json:"deps"`
	HasSorry bool     `json:"has_sorry,omitempty"`
}

type PaperClaim struct {
	pipeline.Claim
	Title string `json:"title"`
	Start int    `json:"start"`
	End   int    `json:"end"`
}

type LeanIndex struct {
	Sources     map[string]string `json:"sources"`
	FileDigests map[string]string `json:"file_digests,omitempty"`
	Nodes       []LeanNode        `json:"nodes"`
	Claims      []PaperClaim      `json:"claims"`
}

var (
	leanHeader = regexp.MustCompile(`^(?:(?:private|protected|noncomputable|unsafe) )*(def|abbrev|theorem|lemma|structure|class) ([\p{L}\p{N}_'.]+)`)
	leanStop   = regexp.MustCompile(`^(?:(?:end|variable|namespace|section|open|example|instance|axiom|opaque|inductive)\b|#|@\[)`)
	leanImport = regexp.MustCompile(`^import (Challenge|Solution\.[\w.]+)`)
	leanToken  = regexp.MustCompile(`«[^»]*»|[\p{L}_][\p{L}\p{N}_'!?]*(?:\.[\p{L}_][\p{L}\p{N}_'!?]*)*`)
	statement  = regexp.MustCompile(`\\begin\{(theorem|proposition|lemma|corollary)\}(?:\[([^\]]*)\])?`)
	texLabel   = regexp.MustCompile(`\\(?:\\|%|label\{([^{}]+)\})|%`)
	errLean    = errors.New("incomplete Lean source graph")
)

type leanLexer struct {
	depth  int
	quoted bool
}

func (l *leanLexer) quotedByte(line string, i int) int {
	switch line[i] {
	case '\\':
		return i + 2
	case '"':
		l.quoted = false
	}
	return i + 1
}

func (l *leanLexer) strip(line string) string {
	var out strings.Builder
	for i := 0; i < len(line); {
		switch {
		case l.quoted:
			i = l.quotedByte(line, i)
		case strings.HasPrefix(line[i:], "/-"):
			l.depth++
			out.WriteByte(' ')
			i += 2
		case l.depth > 0 && strings.HasPrefix(line[i:], "-/"):
			l.depth--
			i += 2
		case l.depth > 0:
			i++
		case strings.HasPrefix(line[i:], "--"):
			return out.String()
		case line[i] == '"':
			out.WriteByte(' ')
			l.quoted = true
			i++
		default:
			out.WriteByte(line[i])
			i++
		}
	}
	return out.String()
}

type leanGraph struct {
	sources map[string]string
	scopes  map[string]map[string]bool
	seen    map[string]bool
	nodes   []LeanNode
}

func indexLean(sources map[string]string) ([]LeanNode, error) {
	g := leanGraph{sources, map[string]map[string]bool{}, map[string]bool{}, []LeanNode{}}
	for _, file := range slices.Sorted(maps.Keys(sources)) {
		if err := g.parse(file); err != nil {
			return nil, err
		}
	}
	return g.nodes, nil
}

func (g *leanGraph) parse(file string) error {
	if prior, ok := g.scopes[file]; ok {
		if prior == nil {
			return errLean
		} // cyclic import
		return nil
	}
	source, ok := g.sources[file]
	if !ok {
		return errLean
	}
	g.scopes[file] = nil
	lines := strings.Split(source, "\n")
	lexer := leanLexer{}
	scope := leanScope{visible: map[string]bool{}}
	for i, line := range lines {
		lines[i] = lexer.strip(line)
		if err := g.importLine(lines[i], scope.visible); err != nil {
			return err
		}
	}
	if lexer.depth != 0 || lexer.quoted {
		return errLean
	}
	if err := g.declarations(file, lines, &scope); err != nil {
		return err
	}
	g.scopes[file] = scope.visible
	return nil
}

func (g *leanGraph) importLine(line string, visible map[string]bool) error {
	match := leanImport.FindStringSubmatch(line)
	if match == nil {
		return nil
	}
	file := strings.ReplaceAll(match[1], ".", "/") + ".lean"
	if err := g.parse(file); err != nil {
		return err
	}
	maps.Copy(visible, g.scopes[file])
	return nil
}

type leanScope struct {
	visible            map[string]bool
	namespaces, opened []string
}

func (s *leanScope) directive(line string) {
	parts := strings.Fields(line)
	if len(parts) < 2 {
		return
	}
	switch parts[0] {
	case "namespace":
		s.namespaces = append(s.namespaces, parts[1])
	case "end":
		if n := len(s.namespaces); n > 0 && parts[1] == s.namespaces[n-1] {
			s.namespaces = s.namespaces[:n-1]
		}
	case "open":
		s.opened = append(s.opened, parts[1:]...)
	}
}

func (s *leanScope) prefixes() []string {
	prefixes := []string{""}
	for i := len(s.namespaces); i > 0; i-- {
		prefixes = append(prefixes, strings.Join(s.namespaces[:i], ".")+".")
	}
	ns := strings.Join(s.namespaces, ".")
	for _, opened := range s.opened {
		prefixes = append(prefixes, ns+"."+opened+".", opened+".")
	}
	return prefixes
}

func (s *leanScope) dependencies(tokens []string) []string {
	deps, seen := []string{}, map[string]bool{}
	prefixes := s.prefixes()
	for _, ref := range tokens {
		for _, prefix := range prefixes {
			id := prefix + ref
			if !s.visible[id] {
				continue
			}
			if !seen[id] {
				deps = append(deps, id)
				seen[id] = true
			}
			break
		}
	}
	return deps
}

func declarationEnd(lines []string, start int) int {
	end := start + 1
	for end < len(lines) && !leanStop.MatchString(lines[end]) && !leanHeader.MatchString(lines[end]) {
		end++
	}
	for end > start+1 && strings.TrimSpace(lines[end-1]) == "" {
		end--
	}
	return end
}

func (g *leanGraph) declarations(file string, lines []string, s *leanScope) error {
	for i, line := range lines {
		s.directive(line)
		h := leanHeader.FindStringSubmatch(line)
		if h == nil {
			continue
		}
		id := strings.TrimPrefix(strings.Join(s.namespaces, ".")+"."+h[2], ".")
		if g.seen[id] {
			return errLean
		}
		end := declarationEnd(lines, i)
		body := strings.Join(lines[i:end], "\n")[len(h[0]):]
		tokens := leanToken.FindAllString(body, -1)
		g.nodes = append(g.nodes, LeanNode{
			ID: id, Name: h[2], Kind: h[1], File: file, Start: i + 1, End: end,
			Deps: s.dependencies(tokens), HasSorry: slices.Contains(tokens, "sorry") || slices.Contains(tokens, "admit"),
		})
		g.seen[id], s.visible[id] = true, true
	}
	return nil
}

func (idx LeanIndex) has(id string) bool {
	return slices.ContainsFunc(idx.Nodes, func(n LeanNode) bool { return n.ID == id })
}

func texAnchors(lines []string) map[string]int {
	anchors := map[string]int{}
	for i, line := range lines {
		for _, token := range texLabel.FindAllStringSubmatchIndex(line, -1) {
			if line[token[0]] == '%' {
				lines[i] = line[:token[0]]
				break
			}
			if token[2] < 0 {
				continue
			}
			label := line[token[2]:token[3]]
			if _, ok := anchors[label]; ok {
				anchors[label] = -1
			} else {
				anchors[label] = i
			}
		}
	}
	return anchors
}

func locateClaim(c pipeline.Claim, lines []string, anchor int) (PaperClaim, error) {
	first := anchor
	for first > 0 && !statement.MatchString(lines[first]) {
		first--
	}
	m := statement.FindStringSubmatch(lines[first])
	if m == nil {
		return PaperClaim{}, ErrInvalidRecord
	}
	end := first
	for end < len(lines) && !strings.Contains(lines[end], `\end{`+m[1]+`}`) {
		end++
	}
	if end < anchor || end == len(lines) {
		return PaperClaim{}, ErrInvalidRecord
	}
	title := m[2]
	if title == "" {
		title = c.PaperClaimID
	}
	return PaperClaim{c, title, first + 1, end + 1}, nil
}

func (idx *LeanIndex) matchClaims(claims []pipeline.Claim, tex, receipt string) error {
	lines := strings.Split(tex, "\n")
	anchors := texAnchors(lines)
	matched := []PaperClaim{}
	for _, c := range claims {
		i, ok := anchors[c.TeXLabel]
		if !ok || i < 0 || !idx.has(c.LeanDecl) || c.AuditReceiptSHA256 != receipt {
			return ErrInvalidRecord
		}
		claim, err := locateClaim(c, lines, i)
		if err != nil {
			return err
		}
		matched = append(matched, claim)
	}
	idx.Claims = matched
	return nil
}
