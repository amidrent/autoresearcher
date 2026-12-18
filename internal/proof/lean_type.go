package proof

import (
	"errors"
	"regexp"
	"strconv"
	"strings"
)

// This is a structural search language, not an elaborator. Unsupported syntax
// is a miss, never a positive textual fallback. Applications associate left;
// arrows and dependent binders associate right.
type typeExpr struct {
	op          string
	binder      string
	left, right *typeExpr
}

var (
	errType   = errors.New("unsupported Lean type pattern")
	typeToken = regexp.MustCompile(`->|<->|[?]?[\pL_][\pL\pM\pN_'.]*|[0-9]+|\S`)
	typeIdent = regexp.MustCompile(`^[\pL_][\pL\pM\pN_'.]*$`)
)

func typeTokens(s string) []string {
	if len(s) > 16384 {
		return nil
	}
	tokens := typeToken.FindAllString(s, 1025)
	if len(tokens) > 1024 {
		return nil
	}
	for i, t := range tokens {
		switch t {
		case "->":
			tokens[i] = "→"
		case "<->":
			tokens[i] = "↔"
		case "forall":
			tokens[i] = "∀"
		}
	}
	return tokens
}

type typeParser struct {
	tokens   []string
	pos      int
	pattern  bool
	bindings map[string]string
	fresh    int
}

func parseType(s string, pattern bool) (*typeExpr, error) {
	p := typeParser{tokens: typeTokens(s), pattern: pattern, bindings: map[string]string{}}
	tree := p.expr(0)
	if tree == nil || p.pos != len(p.tokens) {
		return nil, errType
	}
	return tree, nil
}
func (p *typeParser) peek() string {
	if p.pos >= len(p.tokens) {
		return ""
	}
	return p.tokens[p.pos]
}
func (p *typeParser) take(t string) bool {
	if p.peek() != t {
		return false
	}
	p.pos++
	return true
}

var precedence = map[string]int{"→": 1, "↔": 2, "∨": 3, "∧": 4, "=": 5, "≠": 5, "≤": 5, "<": 5, "≥": 5, ">": 5, "∈": 5, "⊆": 5, "+": 6, "-": 6, "×": 7, "*": 7, "/": 7, "^": 8}

func (p *typeParser) expr(min int) *typeExpr {
	if min == 0 && p.take("∀") {
		return p.binders(true)
	}
	if min == 0 && p.binderStart() {
		return p.binders(false)
	}
	left := p.application()
	if left == nil {
		return nil
	}
	for {
		op := p.peek()
		prec := precedence[op]
		if prec == 0 || prec < min {
			return left
		}
		p.pos++
		next := prec + 1
		if op == "→" {
			next = 0
		}
		right := p.expr(next)
		if right == nil {
			return nil
		}
		left = &typeExpr{op: op, left: left, right: right}
	}
}

func (p *typeParser) application() *typeExpr {
	var head *typeExpr
	for {
		t := p.peek()
		var arg *typeExpr
		switch {
		case p.take("("):
			arg = p.expr(0)
			if arg == nil || !p.take(")") {
				return nil
			}
		case typeIdent.MatchString(t) || p.pattern && strings.HasPrefix(t, "?") && len(t) > 1 || len(t) > 0 && t[0] >= '0' && t[0] <= '9':
			if !p.pattern && t == "_" || oneOf(t, "by", "fun", "where", "match", "let", "in", "do") {
				return nil
			}
			p.pos++
			if bound := p.bindings[t]; bound != "" {
				t = bound
			}
			arg = &typeExpr{op: t}
		default:
			return head
		}
		if head == nil {
			head = arg
		} else {
			head = &typeExpr{op: "@", left: head, right: arg}
		}
	}
}

func (p *typeParser) binderStart() bool {
	if oneOf(p.peek(), "{", "[") {
		return true
	}
	if p.peek() != "(" {
		return false
	}
	i := p.pos + 1
	for i < len(p.tokens) && typeIdent.MatchString(p.tokens[i]) {
		i++
	}
	return i > p.pos+1 && i < len(p.tokens) && p.tokens[i] == ":"
}

type typeBinder struct {
	kind, name, prior, id string
	domain                *typeExpr
}

func (p *typeParser) binderGroup() ([]string, string, *typeExpr) {
	kind, close := "→", ""
	switch {
	case p.take("("):
		close = ")"
	case p.take("{"):
		kind, close = "implicit", "}"
	case p.take("["):
		kind, close = "instance", "]"
	}
	start := p.pos
	for typeIdent.MatchString(p.peek()) {
		p.pos++
	}
	names := p.tokens[start:p.pos]
	if !p.take(":") {
		if kind != "instance" {
			return nil, "", nil
		}
		names = []string{"_"}
		p.pos = start
	}
	domain := p.expr(0)
	if domain == nil || len(names) == 0 || close != "" && !p.take(close) {
		return nil, "", nil
	}
	return names, kind, domain
}

func (p *typeParser) binders(forall bool) *typeExpr {
	var bound []typeBinder
	for {
		names, kind, domain := p.binderGroup()
		if domain == nil {
			return nil
		}
		for _, name := range names {
			p.fresh++
			id := "#" + strconv.Itoa(p.fresh)
			bound = append(bound, typeBinder{kind, name, p.bindings[name], id, domain})
			if name != "_" {
				p.bindings[name] = id
			}
		}
		if !p.binderStart() {
			break
		}
	}
	if forall && !p.take(",") || !forall && !p.take("→") {
		return nil
	}
	body := p.expr(0)
	if body == nil {
		return nil
	}
	for i := len(bound) - 1; i >= 0; i-- {
		b := bound[i]
		p.bindings[b.name] = b.prior
		body = &typeExpr{op: b.kind, binder: b.id, left: b.domain, right: body}
	}
	return body
}

// Bound references use parser-local IDs. Pair the IDs while descending so
// display names can differ but repeated references and binder order cannot.
type unifier struct {
	metas map[string]*typeExpr
	bound map[string]string
	steps *int
}

func (u unifier) match(q, c *typeExpr) bool {
	if q == nil || c == nil {
		return q == c
	}
	// Grouped binders share their domain subtree. Bound expansion work
	// even on a deeply nested pattern built from repeated groups.
	*u.steps--
	if *u.steps < 0 {
		return false
	}
	if q.op == "_" {
		return true
	}
	if strings.HasPrefix(q.op, "?") {
		if prior, ok := u.metas[q.op]; ok {
			return (unifier{bound: map[string]string{}, steps: u.steps}).match(prior, c)
		}
		u.metas[q.op] = c
		return true
	}
	if id, paired := u.bound[q.op]; paired {
		return id != "" && id == c.op
	}
	if q.op != c.op {
		return false
	}
	if q.binder != "" {
		u.bound[q.binder] = c.binder
	}
	return u.match(q.left, c.left) && u.match(q.right, c.right)
}

func matchType(query, candidate *typeExpr) bool {
	// As with an ordinary Lean application, omitted leading implicit and
	// instance arguments are inferred. Explicitly requested binders remain.
	if !oneOf(query.op, "implicit", "instance") {
		for oneOf(candidate.op, "implicit", "instance") {
			candidate = candidate.right
		}
	}
	steps := 16384
	u := unifier{metas: map[string]*typeExpr{}, bound: map[string]string{}, steps: &steps}
	return u.match(query, candidate)
}

// MatchLeanType compares type expressions, never declaration/proof text.
func MatchLeanType(pattern, signature string) (bool, error) {
	q, err := parseType(pattern, true)
	if err != nil {
		return false, err
	}
	c, err := parseType(signature, false)
	if err != nil {
		return false, err
	}
	return matchType(q, c), nil
}
