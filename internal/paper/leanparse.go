package paper

import (
	"errors"
	"fmt"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"
)

type leanModule struct {
	file    string
	tokens  []leanToken
	imports []string
	decls   []*leanSyntax
}

type openNamespace struct {
	name         string
	only, hiding []string
}

type leanScope struct {
	namespace string
	opens     []openNamespace
	variables []string
	mutual    int
}

type leanSyntax struct {
	LeanDecl
	module *leanModule
	scope  leanScope
	// Token intervals [params,typ), [typ,value), [value+1,stop).
	params, typ, value, stop int
}

type scopeFrame struct {
	kind, name string
	saved      leanScope
}

type moduleParser struct {
	*leanModule
	src   string
	scope leanScope
	stack []scopeFrame
	local *leanScope // open ... in / set_option ... in
}

func parseLean(file, src string) (*leanModule, error) {
	tokens, err := lexLean(src)
	if err != nil {
		return nil, err
	}
	p := moduleParser{leanModule: &leanModule{file: file, tokens: tokens}, src: src}
	for i := 0; i < len(tokens); {
		next, err := p.command(i)
		if err != nil {
			return nil, fmt.Errorf("line %d: %w", tokens[i].line, err)
		}
		i = next
	}
	if p.local != nil || p.scope.mutual != 0 {
		return nil, errors.New("unterminated local or mutual command")
	}
	// Lean permits a section or namespace to extend to the end of a module.
	return p.leanModule, nil
}

func declKind(word string) bool {
	switch word {
	case "def", "abbrev", "opaque", "theorem", "lemma", "structure", "class", "inductive", "instance":
		return true
	}
	return false
}

func modifier(s string) bool {
	switch s {
	case "private", "public", "protected", "noncomputable", "unsafe", "partial", "nonrec", "local", "scoped":
		return true
	}
	return false
}

func commandWord(word string) bool {
	switch word {
	case "namespace", "section", "end", "mutual", "open", "import", "prelude", "module", "universe", "universes", "variable", "variables", "set_option", "attribute", "include", "omit":
		return true
	// Recognize unsupported declarations as boundaries too. They must fail
	// in directive, not disappear inside an indented proof body.
	case "example", "axiom", "constant", "syntax", "macro", "notation", "elab", "export", "#":
		return true
	}
	return declKind(word) || modifier(word)
}

func validName(t leanToken) bool {
	if !t.ident || commandWord(t.text) {
		return false
	}
	switch t.text {
	case "_", "by", "where", "with", "in", "let", "have", "fun", "match", "if", "then", "else", "do", "return", "forall", "exists", "example", "axiom", "syntax", "macro":
		return false
	}
	return true
}

// Command layout is considered only outside delimiters. An unknown command
// at the enclosing indentation must not be swallowed by the preceding proof.
func commandEnd(ts []leanToken, from, column int) int {
	for i := from; i < len(ts); i++ {
		t := ts[i]
		if !t.first || t.depth != 0 || t.mate >= 0 && t.mate < i {
			continue
		}
		if t.text == "module" && t.column > column { // also an algebra tactic
			continue
		}
		if commandWord(t.text) || t.text == "@" && i+1 < len(ts) && ts[i+1].text == "[" {
			return i
		}
		if t.column > column {
			continue
		}
		switch t.text {
		case ":", ":=", "|", "where", "deriving", "termination_by", "decreasing_by":
			continue
		}
		return i
	}
	return len(ts)
}

func (p *moduleParser) command(start int) (int, error) {
	ts := p.tokens
	i, visibility := start, ""
	for i < len(ts) {
		word := ts[i].text
		if word == "@" && i+1 < len(ts) && ts[i+1].text == "[" {
			if ts[i+1].mate == i+2 {
				return 0, errors.New("empty attribute")
			}
			i = ts[i+1].mate + 1
			continue
		}
		if !modifier(word) {
			break
		}
		if word == "private" || word == "protected" || word == "public" {
			if visibility != "" {
				return 0, errors.New("conflicting visibility modifiers")
			}
			visibility = word
		}
		i++
	}
	if i == len(ts) {
		return 0, errors.New("missing declaration after modifiers")
	}
	stop := commandEnd(ts, i+1, ts[start].column)
	if declKind(ts[i].text) {
		if visibility == "" {
			visibility = "public"
		}
		if err := p.declaration(start, i, stop, visibility); err != nil {
			return 0, err
		}
		if p.local != nil {
			p.scope = *p.local
			p.local = nil
		}
		return stop, nil
	}
	if i != start && !(i == start+1 && ((ts[start].text == "noncomputable" && ts[i].text == "section") || (ts[start].text == "public" && ts[i].text == "import"))) {
		return 0, errors.New("expected a declaration after modifiers")
	}
	return stop, p.directive(i, stop)
}

func qualify(ns, name string) string {
	if strings.HasPrefix(name, "_root_.") {
		return strings.TrimPrefix(name, "_root_.")
	}
	if ns == "" {
		return name
	}
	return ns + "." + name
}

func (p *moduleParser) directive(i, stop int) error {
	cmd, args := p.tokens[i].text, p.tokens[i+1:stop]
	bad := fmt.Errorf("invalid or unsupported top-level command %q", cmd)
	if p.scope.mutual != 0 && cmd != "end" {
		return bad
	}
	if p.local != nil && cmd != "open" && cmd != "set_option" {
		return bad
	}
	if len(args) > 0 && args[len(args)-1].text == "in" && (cmd == "open" || cmd == "set_option") {
		if p.local == nil {
			saved := p.scope
			p.local = &saved
		}
		args = args[:len(args)-1]
	}
	switch cmd {
	case "namespace", "section", "mutual", "end":
		if len(args) > 1 || len(args) == 1 && !validName(args[0]) {
			return bad
		}
		name := ""
		if len(args) == 1 {
			name = args[0].text
		}
		if cmd == "end" {
			if len(p.stack) == 0 {
				return errors.New("unmatched end")
			}
			f := p.stack[len(p.stack)-1]
			if name != "" && name != f.name {
				return fmt.Errorf("end %s does not match %s %s", name, f.kind, f.name)
			}
			if f.kind == "mutual" && (len(p.decls) == 0 || p.decls[len(p.decls)-1].scope.mutual != p.scope.mutual) {
				return errors.New("empty mutual block")
			}
			p.stack = p.stack[:len(p.stack)-1]
			p.scope = f.saved
			return nil
		}
		if cmd == "namespace" && name == "" || cmd == "mutual" && name != "" {
			return bad
		}
		p.stack = append(p.stack, scopeFrame{cmd, name, p.scope})
		if cmd == "namespace" {
			p.scope.namespace = qualify(p.scope.namespace, name)
		}
		if cmd == "mutual" {
			p.scope.mutual = i + 1
		}
	case "open":
		return p.open(args)
	case "variable", "variables":
		if len(args) == 0 {
			return bad
		}
		for j := i + 1; j < stop; {
			if !binderGroup(p.tokens[j].text) || !validBinder(p.tokens, j) {
				return bad
			}
			end := p.tokens[j].mate
			for _, k := range binderNames(p.tokens, j+1, end, p.tokens[j].text == "[") {
				p.scope.variables = append(slices.Clip(p.scope.variables), p.tokens[k].text)
			}
			j = end + 1
		}
	case "import", "universe", "universes", "include", "omit":
		if len(args) == 0 {
			return bad
		}
		for _, arg := range args {
			if !validName(arg) {
				return bad
			}
			if cmd == "import" {
				p.imports = append(p.imports, arg.text)
			}
		}
	case "module", "prelude":
		if len(args) != 0 {
			return bad
		}
	case "set_option":
		if len(args) != 2 || !args[0].ident {
			return bad
		}
	case "attribute":
		if len(args) < 4 || args[0].text != "[" || args[0].mate >= stop-1 {
			return bad
		}
	default:
		return bad
	}
	return nil
}

func (p *moduleParser) open(args []leanToken) error {
	if len(args) == 0 {
		return errors.New("missing open name")
	}
	scoped := args[0].text == "scoped"
	if scoped {
		args = args[1:]
	}
	if len(args) == 0 {
		return errors.New("missing scoped name")
	}
	for len(args) > 0 {
		if !validName(args[0]) {
			return errors.New("invalid open name")
		}
		o := openNamespace{name: args[0].text}
		args = args[1:]
		if len(args) > 0 && (args[0].text == "(" || args[0].text == "hiding") {
			hide := args[0].text == "hiding"
			args = args[1:]
			if !hide {
				if len(args) == 0 || args[len(args)-1].text != ")" {
					return errors.New("invalid selective open")
				}
				args = args[:len(args)-1]
			}
			if len(args) == 0 {
				return errors.New("empty selective open")
			}
			for _, name := range args {
				if !validName(name) {
					return errors.New("invalid selective open name")
				}
				if hide {
					o.hiding = append(o.hiding, name.text)
				} else {
					o.only = append(o.only, name.text)
				}
			}
			args = nil
		}
		if !scoped {
			p.scope.opens = append(slices.Clip(p.scope.opens), o)
		}
	}
	return nil
}

func (p *moduleParser) declaration(start, keyword, stop int, visibility string) error {
	ts := p.tokens
	kind := ts[keyword].text
	i := keyword + 1
	if i >= stop || !validName(ts[i]) {
		return fmt.Errorf("missing or invalid %s name", kind)
	}
	name := qualify(p.scope.namespace, ts[i].text)
	scope := p.scope
	i++
	if i+1 < stop && ts[i].text == "." && ts[i+1].text == "{" {
		end := ts[i+1].mate
		if end == i+2 || !validName(ts[end-1]) {
			return errors.New("invalid universe binder")
		}
		for j := i + 2; j < end; j++ {
			if ts[j].text == "," && j > i+2 && ts[j-1].text != "," {
				continue
			}
			if !validName(ts[j]) {
				return errors.New("invalid universe binder")
			}
			scope.variables = append(slices.Clip(scope.variables), ts[j].text)
		}
		i = end + 1
	}
	d := &leanSyntax{module: p.leanModule, scope: scope, params: i}
	d.Name, d.Kind, d.Visibility, d.File = name, kind, visibility, p.file
	if err := d.header(stop); err != nil {
		return fmt.Errorf("%s: %w", name, err)
	}
	d.Signature = p.src[ts[start].start:ts[d.value-1].end]
	d.LineStart, d.LineEnd = ts[start].line, ts[stop-1].lastLine
	p.decls = append(p.decls, d)
	return nil
}

func validBinder(ts []leanToken, i int) bool {
	end := ts[i].mate
	if end <= i+1 || ts[end-1].text == ":" || ts[i+1].text == ":" {
		return false
	}
	// [Group α] is an anonymous instance, not a list of binder names.
	if ts[i].text == "[" {
		return true
	}
	for j := i + 1; j < end; j++ {
		if ts[j].text == ":" {
			return true
		}
		if !ts[j].ident {
			return false
		}
	}
	return true
}

func (d *leanSyntax) header(stop int) error {
	ts := d.module.tokens
	i := d.params
	for i < stop && binderGroup(ts[i].text) {
		if !validBinder(ts, i) {
			return errors.New("malformed binder")
		}
		i = ts[i].mate + 1
	}
	d.typ = i
	proof := d.Kind == "theorem" || d.Kind == "lemma"
	if proof && (i == stop || ts[i].text != ":") {
		return errors.New("missing theorem type")
	}
	if i < stop && (ts[i].text == ":" || ts[i].text == "extends") {
		i++
		for i < stop && !valueStartAt(ts, i, stop, d.Kind) {
			if ts[i].depth == 0 && (declKind(ts[i].text) || ts[i].text == "by") {
				return errors.New("malformed declaration type")
			}
			i++
		}
		if i == d.typ+1 {
			return errors.New("empty type")
		}
	}
	if i >= stop || !valueStartAt(ts, i, stop, d.Kind) || proof && ts[i].text == "where" {
		return errors.New("missing or unsupported declaration body")
	}
	if i+1 == stop || ts[i+1].text == ":=" || ts[stop-1].text == "by" || ts[stop-1].text == ":=" {
		return errors.New("empty declaration body")
	}
	equations := ts[i].text == "|" && d.Kind != "inductive"
	for j := i + 1; j < stop; j++ {
		t := ts[j]
		if t.depth != 0 {
			continue
		}
		if equations && (t.text == "=>" || t.text == "by") && (j+1 == stop || valueStartAt(ts, j+1, stop, d.Kind)) {
			if t.text == "by" {
				return errors.New("empty declaration body")
			}
			return errors.New("empty equation body")
		}
		if declKind(t.text) || t.text == "namespace" || t.text == "end" {
			return fmt.Errorf("unexpected %s in declaration", t.text)
		}
	}
	d.value, d.stop = i, stop
	return nil
}

func valueStartAt(ts []leanToken, i, stop int, kind string) bool {
	t := ts[i]
	if t.depth != 0 {
		return false
	}
	if t.text != "|" {
		return t.text == ":=" || t.text == "where"
	}
	switch kind {
	case "inductive":
		return true
	case "theorem", "lemma", "def", "instance":
	default:
		return false
	}

	// A bar can open an absolute value in either a type or an arm body.
	// Only scan through pattern syntax; balanced groups count as one atom.
	pattern := false
	for j := i + 1; j < stop; j++ {
		u := ts[j]
		if u.mate > j {
			j = u.mate
			pattern = true
			continue
		}
		switch u.text {
		case "=>":
			return pattern && j+1 < stop
		case "|":
			// Do not cross the closing bar of |x| or pick up a later
			// equation as an alternative of a differently laid out bar.
			if !pattern || ts[j-1].end == u.start || u.first && (!t.first || u.column != t.column) {
				return false
			}
			pattern = false
		case ",", "::", "+":
			if !pattern {
				return false
			}
			pattern = false
		case ".", "@":
			pattern = false
		case "-":
			if pattern || j+1 == stop || !patternNumeral(ts[j+1]) {
				return false
			}
		default:
			if !patternAtom(u) {
				return false
			}
			pattern = true
		}
	}
	return false
}

func patternNumeral(t leanToken) bool {
	r, _ := utf8.DecodeRuneInString(t.text)
	return unicode.IsDigit(r)
}

func patternAtom(t leanToken) bool {
	if !t.ident {
		// The lexer keeps string, raw string and character literals intact.
		return patternNumeral(t) || t.text[0] == '"' || t.text[0] == 'r' || t.text[0] == '\''
	}
	switch t.text {
	case "λ", "show", "from", "calc", "for":
		return false
	}
	return t.text == "_" || validName(t)
}
