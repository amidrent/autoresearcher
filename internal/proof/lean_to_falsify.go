package proof

import (
	"errors"
	"fmt"
	"regexp"
	"slices"
	"strings"
	"unicode/utf8"

	"autoresearcher/internal/novelty"
)

// The sandbox independently parses the same Lean bytes in lean_to_falsify.py.
// Only a matching canonical digest can authorize a solver result.
const SubLemmaIRSchema = "ar.sublemma_ir.v1"

var (
	ErrUnsupportedStatement = errors.New("unsupported Lean arithmetic proposition")
	ErrTranslationMismatch  = errors.New("solver formula does not match Lean statement")
)

type IRVariable struct {
	Name string `json:"name"`
	Sort string `json:"sort"`
}

type IRTerm struct {
	Op    string    `json:"op"`
	Sort  string    `json:"sort"`
	Value string    `json:"value,omitzero"`
	Args  []*IRTerm `json:"args,omitzero"`
}

type SubLemmaIR struct {
	SchemaVersion string       `json:"schema_version"`
	Variables     []IRVariable `json:"variables"`
	Assumptions   []*IRTerm    `json:"assumptions"`
	Conclusion    *IRTerm      `json:"conclusion"`
}

func (ir SubLemmaIR) SHA256() string {
	b, err := novelty.Canonical(ir)
	if err != nil {
		return ""
	}
	return digest(b)
}

const arithName = `[A-Za-zα-ωΑ-Ω][A-Za-z0-9_α-ωΑ-Ω₀-₉']*`

var (
	arithToken      = regexp.MustCompile(`->|<=|>=|!=|/\\|\\/|\*\*|==|Real\.sqrt[A-Za-z0-9_α-ωΑ-Ω₀-₉']*|` + arithName + `|[0-9]+|[^ \t\r\n]`)
	arithIdent      = regexp.MustCompile(`^` + arithName + `$`)
	arithLiteral    = regexp.MustCompile(`^(0|[1-9][0-9]{0,63})$`)
	arithSort       = map[string]string{"ℝ": "Real", "ℤ": "Int", "ℕ": "Nat", "Real": "Real", "Int": "Int", "Nat": "Nat"}
	arithAliases    = map[string]string{"forall": "∀", "->": "→", "<=": "≤", ">=": "≥", "!=": "≠", `/\`: "∧", `\/`: "∨"}
	arithPrecedence = map[string]int{"∨": 30, "∧": 35, "=": 50, "≠": 50, "<": 50, "≤": 50, ">": 50, "≥": 50, "+": 65, "-": 65, "*": 70, "/": 70, "^": 80}
)

type arithParser struct {
	tokens   []string
	names    map[string]string
	symbolic bool
}

func newArithmetic(text string, names map[string]string) *arithParser {
	p := &arithParser{names: names, symbolic: names != nil}
	if names == nil {
		p.names = make(map[string]string)
	}
	if len(text) > 16384 || !utf8.ValidString(text) || strings.Contains(text, "--") || strings.Contains(text, "/-") {
		return p
	}
	p.tokens = arithToken.FindAllString(text, 513)
	if len(p.tokens) > 512 {
		p.tokens = nil
		return p
	}
	for i, t := range p.tokens {
		if replacement, ok := arithAliases[t]; ok {
			p.tokens[i] = replacement
		} else if p.symbolic {
			switch t {
			case "**":
				p.tokens[i] = "^"
			case "==":
				p.tokens[i] = "="
			case "sqrt":
				p.tokens[i] = "√"
			}
		}
	}
	return p
}

func (p *arithParser) peek() string {
	if len(p.tokens) == 0 {
		return ""
	}
	return p.tokens[0]
}
func (p *arithParser) take(t string) bool {
	if len(p.tokens) == 0 || p.tokens[0] != t {
		return false
	}
	p.tokens = p.tokens[1:]
	return true
}
func (p *arithParser) binders(ir *SubLemmaIR) bool {
	for p.take("∀") {
		for {
			grouped := p.take("(")
			var names []string
			for arithIdent.MatchString(p.peek()) {
				name := p.peek()
				if arithSort[name] != "" || oneOf(name, "min", "max", "abs", "sqrt", "Sum", "Function", "True", "False") {
					return false
				}
				names = append(names, name)
				p.tokens = p.tokens[1:]
			}
			if !p.take(":") || len(names) == 0 {
				return false
			}
			sort := arithSort[p.peek()]
			if sort == "" {
				return false
			}
			p.tokens = p.tokens[1:]
			for _, name := range names {
				if p.names[name] != "" || len(p.names) >= 16 {
					return false
				}
				p.names[name] = sort
				ir.Variables = append(ir.Variables, IRVariable{name, sort})
			}
			if grouped && !p.take(")") {
				return false
			}
			if p.peek() != "(" {
				break
			}
		}
		if !p.take(",") {
			return false
		}
	}
	return true
}

// Propagate literal sorts from their operands, not from a global default:
// n - 1 : Nat and x - 1 : Real have different semantics even in one formula.
func (t *IRTerm) assign(sort string) bool {
	if t.Sort != "" {
		return t.Sort == sort
	}
	if sort == "Nat" && oneOf(t.Op, "neg", "abs") {
		return false
	}
	t.Sort = sort
	for _, child := range t.Args {
		if child.Sort == "" && !child.assign(sort) {
			return false
		}
	}
	return true
}

func arithTerm(op string, args ...*IRTerm) *IRTerm {
	if slices.Contains(args, nil) {
		return nil
	}
	t := &IRTerm{Op: op, Args: args}
	if oneOf(op, "∧", "∨", "¬") {
		for _, child := range args {
			if child.Sort != "Prop" {
				return nil
			}
		}
		t.Sort = "Prop"
		return t
	}
	if op == "^" {
		if !args[1].assign("Nat") {
			return nil
		}
		args = args[:1]
	}
	sort := ""
	if op == "sqrt" {
		sort = "Real"
	}
	for _, child := range args {
		if child.Sort == "Prop" || child.Sort != "" && sort != "" && sort != child.Sort {
			return nil
		}
		if child.Sort != "" {
			sort = child.Sort
		}
	}
	if arithPrecedence[op] == 50 {
		if sort == "" {
			sort = "Nat"
		}
		for _, child := range args {
			if !child.assign(sort) {
				return nil
			}
		}
		t.Sort = "Prop"
	} else if sort != "" && !t.assign(sort) {
		return nil
	}
	return t
}

func (p *arithParser) atom(depth int) *IRTerm {
	op := p.peek()
	if !p.take(op) {
		return nil
	}
	switch op {
	case "(", "|":
		x := p.expr(0, depth)
		if op == "|" && p.take("|") {
			return arithTerm("abs", x)
		}
		if op == "(" && p.take(")") {
			return x
		}
	case "¬":
		return arithTerm(op, p.expr(40, depth))
	case "-":
		return arithTerm("neg", p.expr(75, depth))
	case "√", "Real.sqrt":
		return arithTerm("sqrt", p.expr(100, depth))
	case "abs":
		return arithTerm(op, p.expr(100, depth))
	case "min", "max":
		if p.symbolic && p.take("(") {
			a := p.expr(0, depth)
			if p.take(",") {
				b := p.expr(0, depth)
				if !p.take(")") {
					return nil
				}
				return arithTerm(op, a, b)
			}
			if !p.take(")") {
				return nil
			}
			return arithTerm(op, a, p.expr(100, depth))
		}
		return arithTerm(op, p.expr(100, depth), p.expr(100, depth))
	case "True", "False":
		return &IRTerm{Op: op, Sort: "Prop"}
	default:
		if sort, ok := p.names[op]; ok {
			return &IRTerm{Op: "var", Sort: sort, Value: op}
		}
		if arithLiteral.MatchString(op) {
			return &IRTerm{Op: "num", Value: op}
		}
	}
	return nil
}
func (p *arithParser) expr(floor, depth int) *IRTerm {
	if depth >= 64 {
		return nil
	}
	left := p.atom(depth + 1)
	for left != nil {
		op := p.peek()
		prec := arithPrecedence[op]
		if prec == 0 || prec < floor {
			break
		}
		p.tokens = p.tokens[1:]
		if !oneOf(op, "∧", "∨", "^") {
			prec++
		}
		left = arithTerm(op, left, p.expr(prec, depth+1))
	}
	return left
}

// TranslateLeanStatement accepts only whole propositions. Unparsed suffixes,
// unknown constants, implicit mixed-sort casts and shadowed variables are misses.
func TranslateLeanStatement(statement string) (SubLemmaIR, error) {
	p := newArithmetic(statement, nil)
	ir := SubLemmaIR{SchemaVersion: SubLemmaIRSchema}
	if !p.binders(&ir) {
		return SubLemmaIR{}, ErrUnsupportedStatement
	}
	for {
		t := p.expr(0, 0)
		if t == nil || t.Sort != "Prop" {
			return SubLemmaIR{}, ErrUnsupportedStatement
		}
		if !p.take("→") {
			ir.Conclusion = t
			break
		}
		ir.Assumptions = append(ir.Assumptions, t)
	}
	if p.peek() != "" {
		return SubLemmaIR{}, ErrUnsupportedStatement
	}
	return ir, nil
}

var simpleSMTName = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)

// This renderer is only used to compare model metadata. The sandbox derives
// the actual solver program independently and never executes the supplied text.
func (t *IRTerm) smt() string {
	switch t.Op {
	case "True", "False":
		return strings.ToLower(t.Op)
	case "num":
		return t.Value
	case "var":
		if simpleSMTName.MatchString(t.Value) && !oneOf(t.Value, "true", "false", "let", "and", "or", "not", "div", "ite", "distinct", "xor", "assert", "exists", "as") {
			return t.Value
		}
		return "|" + t.Value + "|"
	}
	args := make([]string, len(t.Args))
	for i, c := range t.Args {
		args[i] = c.smt()
		if args[i] == "" {
			return ""
		}
	}
	a, b := args[0], args[len(args)-1]
	text := ""
	switch {
	case t.Op == "/":
		div := "div"
		if t.Sort == "Real" {
			div = "/"
		}
		text = fmt.Sprintf("(ite (= %s 0) 0 (%s %s %s))", b, div, a, b)
	case t.Op == "-" && t.Sort == "Nat":
		text = fmt.Sprintf("(ite (< %s %s) 0 (- %s %s))", a, b, a, b)
	case t.Op == "abs":
		text = fmt.Sprintf("(ite (< %s 0) (- %s) %s)", a, a, a)
	case t.Op == "sqrt":
		text = fmt.Sprintf("(ite (<= %s 0) 0.0 (^ %s 0.5))", a, a)
	case oneOf(t.Op, "min", "max"):
		op := "<"
		if t.Op == "max" {
			op = ">"
		}
		text = fmt.Sprintf("(ite (%s %s %s) %s %s)", op, a, b, a, b)
	default:
		op := map[string]string{"≤": "<=", "≥": ">=", "≠": "distinct", "∧": "and", "∨": "or", "¬": "not", "neg": "-"}[t.Op]
		if op == "" {
			op = t.Op
		}
		text = "(" + op + " " + strings.Join(args, " ") + ")"
	}
	if len(text) > 65536 {
		return ""
	}
	return text
}
func smtEqual(text string, term *IRTerm) bool {
	space := strings.NewReplacer("(", " ( ", ")", " ) ")
	expected := term.smt()
	return expected != "" && slices.Equal(strings.Fields(space.Replace(text)), strings.Fields(space.Replace(expected)))
}
func sameIR(a, b *IRTerm) bool {
	return a != nil && b != nil && a.Op == b.Op && a.Sort == b.Sort && a.Value == b.Value && slices.EqualFunc(a.Args, b.Args, sameIR)
}
func (ir SubLemmaIR) equivalent(s SubLemmaCheckSpec) bool {
	if s.Kind == "unsupported_abstract" || (len(s.Variables) > 0 || s.Kind == "finite_grid") && len(s.Variables) != len(ir.Variables) {
		return false
	}
	names := map[string]string{}
	for i, v := range ir.Variables {
		names[v.Name] = v.Sort
		if len(s.Variables) > 0 && (v.Name != s.Variables[i].Name || v.Sort != arithSort[s.Variables[i].Sort]) {
			return false
		}
	}
	if len(s.Assumptions) == 0 && s.Conclusion == "" && s.SMT2Conclusion == "" {
		return true
	}
	if len(s.Assumptions) != len(ir.Assumptions) {
		return false
	}
	matches := func(text string, term *IRTerm) bool {
		if s.Kind == "smt2_structured" && smtEqual(text, term) {
			return true
		}
		p := newArithmetic(text, names)
		return sameIR(p.expr(0, 0), term) && p.peek() == ""
	}
	for i, text := range s.Assumptions {
		if !matches(text, ir.Assumptions[i]) {
			return false
		}
	}
	return (s.Conclusion == "" || matches(s.Conclusion, ir.Conclusion)) && (s.SMT2Conclusion == "" || smtEqual(s.SMT2Conclusion, ir.Conclusion))
}

func TranslateSubLemma(s SubLemmaCheckSpec) (SubLemmaIR, error) {
	if err := s.Validate(); err != nil {
		return SubLemmaIR{}, err
	}
	ir, err := TranslateLeanStatement(s.LeanStatement)
	if err == nil && !ir.equivalent(s) {
		return ir, ErrTranslationMismatch
	}
	return ir, err
}
