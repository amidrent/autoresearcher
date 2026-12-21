package proof

import (
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"math/big"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"

	"autoresearcher/internal/novelty"
)

// The sandbox independently parses the same Lean bytes in lean_to_falsify.py.
// Only a matching canonical digest can authorize a solver result.
const (
	SubLemmaIRSchema   = "ar.sublemma_ir.v1"
	SubLemmaIRSchemaV2 = "ar.sublemma_ir.v2"
)

var (
	ErrUnsupportedStatement = errors.New("unsupported Lean arithmetic proposition")
	ErrTranslationMismatch  = errors.New("solver formula does not match Lean statement")
)

type IRVariable struct {
	Name string `json:"name"`
	Sort string `json:"sort"`
	DimM string `json:"dim_m,omitzero"`
	DimN string `json:"dim_n,omitzero"`
}

type IRTerm struct {
	Op    string    `json:"op"`
	Sort  string    `json:"sort"`
	Value string    `json:"value,omitzero"`
	Args  []*IRTerm `json:"args,omitzero"`
}

type SubLemmaIR struct {
	SchemaVersion   string       `json:"schema_version"`
	Variables       []IRVariable `json:"variables"`
	Assumptions     []*IRTerm    `json:"assumptions"`
	Conclusion      *IRTerm      `json:"conclusion"`
	Dimensions      []string     `json:"dimensions,omitzero"`
	QuantifierClass string       `json:"quantifier_class,omitzero"`
	HardPrunable    *bool        `json:"hard_prunable,omitzero"`
	DomainTags      []string     `json:"domain_tags,omitzero"`
}

func (ir SubLemmaIR) SHA256() string {
	b, err := novelty.Canonical(ir)
	if err != nil {
		return ""
	}
	return digest(b)
}

func (ir SubLemmaIR) IsDiscrete() bool {
	if ir.SchemaVersion == SubLemmaIRSchemaV2 {
		return slices.Contains(ir.DomainTags, "discrete")
	}
	for _, v := range ir.Variables {
		if !oneOf(v.Sort, "Int", "Nat") {
			return false
		}
	}
	var discrete func(*IRTerm) bool
	discrete = func(t *IRTerm) bool {
		if t == nil || t.Sort == "Real" || t.Op == "sqrt" {
			return false
		}
		for _, a := range t.Args {
			if !discrete(a) {
				return false
			}
		}
		return true
	}
	for _, a := range ir.Assumptions {
		if !discrete(a) {
			return false
		}
	}
	return len(ir.Variables) > 0 && discrete(ir.Conclusion)
}

func (ir SubLemmaIR) IsHardPrunable() bool {
	return ir.SchemaVersion == SubLemmaIRSchema || ir.HardPrunable != nil && *ir.HardPrunable
}

func (ir SubLemmaIR) EffectiveDomainTags() []string {
	if ir.SchemaVersion == SubLemmaIRSchemaV2 {
		return ir.DomainTags
	}
	if ir.IsDiscrete() {
		return []string{"discrete"}
	}
	return nil
}

const arithName = `[A-Za-zα-ωΑ-Ω][A-Za-z0-9_α-ωΑ-Ω₀-₉']*`

var (
	arithToken      = regexp.MustCompile(`->|<=|>=|!=|/\\|\\/|\*\*|\*ᵥ|==|Real\.sqrt[A-Za-z0-9_α-ωΑ-Ω₀-₉']*|` + arithName + `|[0-9]+|[^ \t\r\n]`)
	arithIdent      = regexp.MustCompile(`^` + arithName + `$`)
	arithLiteral    = regexp.MustCompile(`^(0|[1-9][0-9]{0,63})$`)
	arithSort       = map[string]string{"ℝ": "Real", "ℤ": "Int", "ℕ": "Nat", "Real": "Real", "Int": "Int", "Nat": "Nat"}
	arithAliases    = map[string]string{"forall": "∀", "->": "→", "<=": "≤", ">=": "≥", "!=": "≠", `/\`: "∧", `\/`: "∨"}
	arithPrecedence = map[string]int{"∨": 30, "∧": 35, "=": 50, "≠": 50, "<": 50, "≤": 50, ">": 50, "≥": 50, "+": 65, "-": 65, "*": 70, "/": 70, "^": 80, "•": 73, "*ᵥ": 73, "⬝ᵥ": 72}
	convexOps       = map[string]string{"ConvexOn": "convex_on", "ConcaveOn": "concave_on", "IsLinearMap": "is_linear_map"}
	matrixOps       = map[string]string{"PosSemidef": "pos_semidef", "PosDef": "pos_def", "IsSymm": "is_symmetric", "transpose": "transpose", "trace": "trace", "mulVec": "mul_vec"}
)

// Shapes are local to parsing. Only outer variables and scoped binder values
// carry dimensions on the wire.
type irType struct{ sort, m, n string }

func (s irType) binder(name string) string {
	return strings.TrimRight(strings.Join([]string{name, s.sort, s.m, s.n}, ":"), ":")
}
func (s irType) vector() bool   { return oneOf(s.sort, "PiVec", "EuclidVec") }
func (s irType) function() bool { return oneOf(s.sort, "RealFun", "VecFun") }

type arithParser struct {
	tokens             []string
	names              map[string]irType
	shapes             map[*IRTerm]irType
	constrained        map[string]bool
	inferred           map[string]map[string]bool
	ir                 SubLemmaIR
	types              []irType
	scoped             int
	symbolic, extended bool
}

func newArithmetic(text string, names map[string]string) *arithParser {
	p := &arithParser{names: map[string]irType{}, symbolic: names != nil, shapes: map[*IRTerm]irType{},
		constrained: map[string]bool{}, inferred: map[string]map[string]bool{}, ir: SubLemmaIR{SchemaVersion: SubLemmaIRSchema}}
	for name, sort := range names {
		p.names[name] = irType{sort: sort}
	}
	if len(text) > 16384 || !utf8.ValidString(text) || strings.Contains(text, "--") || strings.Contains(text, "/-") {
		return p
	}
	p.tokens = arithToken.FindAllString(text, 1025)
	if len(p.tokens) > 1024 {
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

// Abort the current recursive descent on the first mismatch. Only the two
// parser entry points catch this sentinel; unrelated panics propagate.
func requireIR(ok bool) {
	if !ok {
		panic(ErrUnsupportedStatement)
	}
}
func (p *arithParser) pop() string {
	t := p.peek()
	requireIR(p.take(t))
	return t
}
func (p *arithParser) dimension(limit int) string {
	d := p.pop()
	for _, v := range p.ir.Variables {
		if v.Name == d && v.Sort == "Nat" {
			return d
		}
	}
	n, err := strconv.Atoi(d)
	requireIR(err == nil && n >= 1 && n <= limit && strconv.Itoa(n) == d)
	return d
}
func (p *arithParser) finArg(limit int) string {
	requireIR(p.take("(") && p.take("Fin"))
	d := p.dimension(limit)
	requireIR(p.take(")"))
	return d
}
func (p *arithParser) real() { requireIR(arithSort[p.pop()] == "Real") }
func (p *arithParser) annotation() irType {
	if sort := arithSort[p.peek()]; sort != "" {
		p.pop()
		if sort == "Real" && p.take("→") {
			p.real()
			return irType{sort: "RealFun"}
		}
		return irType{sort: sort}
	}
	switch p.pop() {
	case "Bool":
		return irType{sort: "Bool"}
	case "Fin":
		d := p.dimension(16)
		if p.take("→") {
			p.real()
			return irType{"PiVec", d, ""}
		}
		return irType{"Fin", d, ""}
	case "EuclideanSpace":
		p.real()
		return irType{"EuclidVec", p.finArg(16), ""}
	case "Matrix":
		m, n := p.finArg(8), p.finArg(8)
		p.real()
		return irType{"Mat", m, n}
	case "(":
		requireIR(p.take("Fin"))
		d := p.dimension(16)
		requireIR(p.take("→"))
		p.real()
		requireIR(p.take(")") && p.take("→"))
		p.real()
		return irType{"VecFun", d, ""}
	}
	panic(ErrUnsupportedStatement)
}
func (p *arithParser) bind(name string, typ irType) {
	requireIR(arithIdent.MatchString(name) && arithSort[name] == "" && p.names[name].sort == "" && !oneOf(name, "min", "max", "abs", "sqrt", "Sum", "Function", "True", "False"))
	p.names[name] = typ
	p.extended = p.extended || !oneOf(typ.sort, "Int", "Nat", "Real")
}
func (p *arithParser) binders() {
	for p.peek() == "∀" && !(len(p.tokens) > 2 && p.tokens[2] == ",") {
		p.pop()
		for {
			grouped := p.take("(")
			var names []string
			for arithIdent.MatchString(p.peek()) {
				names = append(names, p.pop())
			}
			requireIR(len(names) > 0 && p.take(":"))
			// Matrix.PosSemidef A is a proposition, not a Matrix annotation.
			pair := len(p.tokens) > 1 && (p.peek() == "(" && p.tokens[1] == "Fin" || p.peek() == "Matrix" && p.tokens[1] == "(")
			if arithSort[p.peek()] != "" || oneOf(p.peek(), "Bool", "Fin", "EuclideanSpace") || pair {
				typ := p.annotation()
				for _, name := range names {
					requireIR(len(p.ir.Variables) < 24)
					p.bind(name, typ)
					p.ir.Variables = append(p.ir.Variables, IRVariable{name, typ.sort, typ.m, typ.n})
					p.types = append(p.types, typ)
				}
			} else {
				requireIR(grouped && len(names) == 1 && p.scoped < 16)
				p.ir.Assumptions = append(p.ir.Assumptions, p.proposition())
				p.bind(names[0], irType{sort: "Prop"})
				p.scoped++
			}
			requireIR(!grouped || p.take(")"))
			if p.peek() != "(" {
				break
			}
		}
		requireIR(p.take(","))
	}
}
func (p *arithParser) checkFunction(name string) {
	if p.names[name].function() {
		requireIR(p.constrained[name])
		delete(p.constrained, name)
	}
}
func (p *arithParser) node(op string, typ irType, args ...*IRTerm) *IRTerm {
	t := &IRTerm{Op: op, Sort: typ.sort, Args: args}
	if typ.m != "" {
		p.shapes[t] = typ
	}
	return t
}
func (p *arithParser) shape(t *IRTerm) irType {
	if s, ok := p.shapes[t]; ok {
		return s
	}
	return irType{sort: t.Sort}
}
func (p *arithParser) scope(op string, depth int, domain irType) *IRTerm {
	grouped := p.take("(")
	name := p.pop()
	typ := domain
	if p.take(":") {
		typ = p.annotation()
	} else if typ.sort == "" {
		typ.sort = "Fin"
	}
	requireIR(!grouped || p.take(")"))
	if domain.sort != "" {
		requireIR(typ == domain && p.take("|"))
	} else {
		requireIR((op == "∃" || typ.sort == "Fin") && p.take(","))
	}
	requireIR(p.scoped < 16)
	p.scoped++
	p.bind(name, typ)
	p.extended = true
	if typ.sort == "Fin" && typ.m == "" {
		p.inferred[name] = map[string]bool{}
	}
	floor := 0
	if op == "∑" {
		floor = 51
	}
	body := p.expr(floor, depth)
	p.checkFunction(name)
	delete(p.names, name)
	p.scoped--
	if dims, ok := p.inferred[name]; ok {
		delete(p.inferred, name)
		if len(dims) == 0 {
			for _, v := range p.names {
				if v.vector() || v.sort == "Mat" && v.m == v.n {
					dims[v.m] = true
				}
			}
		}
		requireIR(len(dims) == 1)
		for d := range dims {
			typ.m = d
		}
	}
	p.types = append(p.types, typ)
	t := &IRTerm{Value: typ.binder(name), Args: []*IRTerm{body}, Sort: "Prop"}
	if op == "∑" {
		requireIR(oneOf(body.Sort, "Real", "Int", "Nat") || body.Sort == "" && body.assign("Nat"))
		t.Sort, t.Op = body.Sort, "fin_sum"
		return t
	}
	requireIR(body.Sort == "Prop")
	switch {
	case domain.sort != "":
		requireIR(p.take("}"))
		t.Op, t.Sort = "set_comp", "Set"
	case op == "∀":
		t.Op = "fin_forall"
	case typ.sort == "Fin":
		t.Op = "fin_exists"
	default:
		t.Op = "exists"
	}
	return t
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
		if !oneOf(child.Sort, "", "Nat", "Int", "Real") || child.Sort != "" && sort != "" && sort != child.Sort {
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

func checkFinLiteral(arg *IRTerm, dim string) {
	d, err := strconv.Atoi(dim)
	i, e := strconv.Atoi(arg.Value)
	requireIR((err != nil || e == nil && i < d) && arg.assign("Fin"))
}
func (p *arithParser) index(arg *IRTerm, dim string) {
	if arg.Op == "num" {
		checkFinLiteral(arg, dim)
		return
	}
	requireIR(arg.Op == "var" && arg.Sort == "Fin")
	if dims, ok := p.inferred[arg.Value]; ok {
		dims[dim] = true
	} else {
		requireIR(p.shape(arg).m == dim)
	}
}
func (p *arithParser) apply(head *IRTerm, depth int) *IRTerm {
	typ := p.shape(head)
	arg := p.expr(101, depth)
	real := irType{sort: "Real"}
	switch typ.sort {
	case "PiVec", "EuclidVec":
		p.index(arg, typ.m)
		return p.node("vec_get", real, head, arg)
	case "Mat":
		p.index(arg, typ.m)
		col := p.expr(101, depth)
		p.index(col, typ.n)
		return p.node("mat_get", real, head, arg, col)
	case "RealFun":
		requireIR(arg.assign("Real"))
	case "VecFun":
		requireIR(p.shape(arg) == (irType{"PiVec", typ.m, ""}))
	}
	return p.node("fun_apply", real, head, arg)
}
func (p *arithParser) matrix(op string, a *IRTerm, depth int) *IRTerm {
	typ := p.shape(a)
	requireIR(typ.sort == "Mat" && matrixOps[op] != "")
	switch op {
	case "mulVec":
		return p.binary("*ᵥ", a, p.expr(101, depth))
	case "transpose":
		return p.node("transpose", irType{"Mat", typ.n, typ.m}, a)
	}
	requireIR(typ.m == typ.n)
	if op == "trace" {
		return p.node("trace", irType{sort: "Real"}, a)
	}
	return p.node(matrixOps[op], irType{sort: "Prop"}, a)
}
func (p *arithParser) convex(op string, depth int) *IRTerm {
	p.real()
	var args []*IRTerm
	if op != "IsLinearMap" {
		grouped := p.take("(")
		if p.take("{") {
			// Infer the set binder from the following function's domain.
			end := slices.Index(p.tokens, "}")
			requireIR(end >= 0)
			end++
			if grouped {
				end++
			}
			requireIR(end < len(p.tokens))
			fn := p.names[p.tokens[end]]
			requireIR(fn.sort != "")
			domain := irType{sort: "Real"}
			if fn.sort == "VecFun" {
				domain = irType{"PiVec", fn.m, ""}
			}
			args = append(args, p.scope("{", depth, domain))
		} else {
			requireIR(p.take("Set") && p.take("."))
			kind := p.pop()
			requireIR(oneOf(kind, "univ", "Icc", "Ici"))
			set := &IRTerm{Op: "set_" + strings.ToLower(kind), Sort: "Set"}
			for range map[string]int{"Icc": 2, "Ici": 1}[kind] {
				set.Args = append(set.Args, p.expr(101, depth))
			}
			args = append(args, set)
		}
		requireIR(!grouped || p.take(")"))
	}
	f := p.expr(101, depth)
	requireIR(f.Op == "var" && p.shape(f).function())
	if len(args) > 0 && oneOf(args[0].Op, "set_icc", "set_ici") {
		for _, bound := range args[0].Args {
			if f.Sort == "RealFun" {
				requireIR(bound.assign("Real"))
			} else {
				requireIR(p.shape(bound) == (irType{"PiVec", p.shape(f).m, ""}))
			}
		}
	}
	p.constrained[f.Value] = true
	return p.node(convexOps[op], irType{sort: "Prop"}, append(args, f)...)
}
func (p *arithParser) binary(op string, a, b *IRTerm) *IRTerm {
	x, y := p.shape(a), p.shape(b)
	switch {
	case op == "•":
		requireIR((y.vector() || y.sort == "Mat") && a.assign("Real"))
		if y.vector() {
			return p.node("v_smul", y, a, b)
		}
		return p.node("m_smul", y, a, b)
	case op == "*ᵥ":
		requireIR(x.sort == "Mat" && y == (irType{"PiVec", x.n, ""}))
		return p.node("mul_vec", irType{"PiVec", x.m, ""}, a, b)
	case op == "*" && x.sort == "Mat":
		requireIR(y.sort == "Mat" && x.n == y.m)
		return p.node("mat_mul", irType{"Mat", x.m, y.n}, a, b)
	case op == "⬝ᵥ":
		requireIR(x == y && x.vector())
		return p.node("dot", irType{sort: "Real"}, a, b)
	case oneOf(op, "+", "-") && (x.vector() || x.sort == "Mat"):
		requireIR(x == y)
		prefix := "v_"
		if x.sort == "Mat" {
			prefix = "m_"
		}
		return p.node(prefix+map[string]string{"+": "add", "-": "sub"}[op], x, a, b)
	}
	typ := x
	if typ.sort == "" {
		typ = y
	}
	if arithPrecedence[op] == 50 && (typ.vector() || oneOf(typ.sort, "Mat", "Bool", "Fin")) {
		if typ.sort == "Fin" {
			requireIR((a.Sort == "Fin" || a.Op == "num") && (b.Sort == "Fin" || b.Op == "num"))
			requireIR(a.assign("Fin") && b.assign("Fin") && (x.m == "" || y.m == "" || x.m == y.m))
		} else {
			requireIR(oneOf(op, "=", "≠") || typ.sort == "PiVec")
			if x != y {
				// Zero has the expected vector/matrix type, never Bool.
				zero := b
				if x.sort == "" {
					zero = a
				}
				requireIR(typ.sort != "Bool" && zero.Op == "num" && zero.Value == "0" && zero.assign(typ.sort))
			}
		}
		return p.node(op, irType{sort: "Prop"}, a, b)
	}
	return arithTerm(op, a, b)
}
func (p *arithParser) atom(depth int) *IRTerm {
	op := p.pop()
	if typ, ok := p.names[op]; ok {
		requireIR(typ.sort != "Prop")
		t := p.node("var", typ)
		t.Value = op
		return t
	}
	if convexOps[op] != "" {
		return p.convex(op, depth)
	}
	if op == "Matrix" || matrixOps[op] != "" {
		if op == "Matrix" {
			requireIR(p.take("."))
			op = p.pop()
		}
		return p.matrix(op, p.expr(101, depth), depth)
	}
	switch op {
	case "∀", "∃", "∑":
		return p.scope(op, depth, irType{})
	case "true", "false":
		p.extended = true
		return &IRTerm{Op: op, Sort: "Bool"}
	case "dotProduct", "dot":
		return p.binary("⬝ᵥ", p.expr(101, depth), p.expr(101, depth))
	case "‖", "norm":
		floor := 100
		if op == "‖" {
			floor = 0
		}
		a := p.expr(floor, depth)
		requireIR((op != "‖" || p.take("‖")) && p.shape(a).vector())
		if a.Sort == "PiVec" {
			return p.node("pi_norm", irType{sort: "Real"}, a)
		}
		return p.node("euclid_norm", irType{sort: "Real"}, a)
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
		if arithLiteral.MatchString(op) {
			return &IRTerm{Op: "num", Value: op}
		}
	}
	return nil
}
func (p *arithParser) expr(floor, depth int) *IRTerm {
	requireIR(depth < 64)
	left := p.atom(depth + 1)
	requireIR(left != nil)
	for oneOf(p.peek(), ".", "ᵀ") {
		method := "transpose"
		if p.pop() == "." {
			method = p.pop()
		}
		left = p.matrix(method, left, depth+1)
	}
	typ := p.shape(left)
	if floor <= 100 && (typ.vector() || typ.function() || typ.sort == "Mat") && (p.names[p.peek()].sort != "" || p.peek() == "(" || arithLiteral.MatchString(p.peek())) {
		left = p.apply(left, depth+1)
	}
	for {
		op := p.peek()
		prec := arithPrecedence[op]
		if prec == 0 || prec < floor {
			break
		}
		p.tokens = p.tokens[1:]
		if !oneOf(op, "∧", "∨", "^") {
			prec++
		}
		left = p.binary(op, left, p.expr(prec, depth+1))
		requireIR(left != nil)
	}
	return left
}

// TranslateLeanStatement accepts only whole propositions. Unparsed suffixes,
// unknown constants, implicit mixed-sort casts and shadowed variables are misses.
func TranslateLeanStatement(statement string) (ir SubLemmaIR, err error) {
	defer func() {
		if r := recover(); r != nil {
			if r != ErrUnsupportedStatement {
				panic(r)
			}
			ir, err = SubLemmaIR{}, ErrUnsupportedStatement
		}
	}()
	p := newArithmetic(statement, nil)
	p.binders()
	t := p.proposition()
	for p.take("→") {
		p.ir.Assumptions = append(p.ir.Assumptions, t)
		t = p.proposition()
	}
	requireIR(p.peek() == "")
	for name := range p.names {
		p.checkFunction(name)
	}
	p.ir.Conclusion = t
	p.classify()
	return p.ir, nil
}
func (p *arithParser) proposition() *IRTerm {
	t := p.expr(0, 0)
	requireIR(t.Sort == "Prop")
	return t
}

func socTerm(t *IRTerm) bool {
	if t.Op == "euclid_norm" {
		return true
	}
	if t.Op != "sqrt" || t.Args[0].Op != "fin_sum" {
		return false
	}
	body := t.Args[0].Args[0]
	return body.Op == "^" && body.Args[1].Value == "2"
}

// Bottom-up facts used only for domain routing, not proof or feasibility.
type geometry struct{ linear, get, sum, mulVec bool }

// A left-associative chain can be much deeper than the parser call stack.
// Carry scoped indices down the tree and merge geometry on the way back up.
func inspectIR(ir *SubLemmaIR, tags, ops map[string]bool, indices map[string]string) {
	type frame struct {
		term    *IRTerm
		indices map[string]string
		bounded bool
		next    int
		facts   geometry
	}
	visited := 0
	enter := func(t *IRTerm, scope map[string]string, bounded bool) frame {
		visited++
		requireIR(visited <= 2048)
		ops[t.Op] = true
		if t.Sort == "Real" || oneOf(t.Op, "sqrt", "pi_norm", "euclid_norm") {
			delete(tags, "discrete")
		}
		return frame{term: t, indices: scopedIndices(t, scope), bounded: bounded,
			facts: geometry{true, t.Op == "vec_get", t.Op == "fin_sum", t.Op == "mul_vec"}}
	}
	var stack []frame
	for _, root := range append(slices.Clip(ir.Assumptions), ir.Conclusion) {
		stack = append(stack, enter(root, indices, false))
		for len(stack) > 0 {
			f := &stack[len(stack)-1]
			if f.next < len(f.term.Args) {
				child := f.term.Args[f.next]
				f.next++
				stack = append(stack, enter(child, f.indices, f.bounded || f.term.Op == "fin_forall"))
				continue
			}
			child := finishGeometry(f.term, f.facts, f.bounded, tags)
			stack = stack[:len(stack)-1]
			if len(stack) > 0 {
				g := &stack[len(stack)-1].facts
				g.linear = g.linear && child.linear
				g.get = g.get || child.get
				g.sum = g.sum || child.sum
				g.mulVec = g.mulVec || child.mulVec
			}
		}
	}
}

func scopedIndices(t *IRTerm, indices map[string]string) map[string]string {
	// A comparison can precede the indexing that resolves either operand.
	// Check it after inference, without treating equality as dimension evidence.
	if oneOf(t.Op, "fin_forall", "fin_exists", "fin_sum") {
		name, dim, _ := strings.Cut(t.Value, ":Fin:")
		indices = maps.Clone(indices)
		indices[name] = dim
	}
	if arithPrecedence[t.Op] == 50 && t.Args[0].Sort == "Fin" {
		a, b := t.Args[0], t.Args[1]
		if a.Op == "num" {
			a, b = b, a
		}
		dim := indices[a.Value]
		if b.Op == "num" {
			checkFinLiteral(b, dim)
		} else {
			requireIR(indices[b.Value] == dim)
		}
	}
	return indices
}

func finishGeometry(t *IRTerm, g geometry, bounded bool, tags map[string]bool) geometry {
	if arithPrecedence[t.Op] == 50 {
		if socTerm(t.Args[0]) || socTerm(t.Args[1]) {
			tags["soc"] = true
		}
		if g.sum && g.get || !oneOf(t.Op, "=", "≠") && (g.mulVec || bounded && g.get && g.linear) {
			tags["polyhedral"] = true
		}
	}
	switch t.Op {
	case "num", "var", "vec_get", "mat_get", "mul_vec":
		g.linear = true
	case "*", "v_smul":
		g.linear = g.linear && (t.Args[0].Op == "num" || t.Args[1].Op == "num")
	case "/":
		g.linear = g.linear && t.Args[1].Op == "num"
	case "+", "-", "neg", "v_add", "v_sub", "fin_sum":
	default:
		g.linear = false
	}
	return g
}
func (p *arithParser) classify() {
	ir := &p.ir
	tags, ops := map[string]bool{}, map[string]bool{}
	if len(ir.Variables) > 0 {
		tags["discrete"] = true
	}
	indices := map[string]string{}
	for _, v := range ir.Variables {
		if v.Sort == "Fin" {
			indices[v.Name] = v.DimM
		}
	}
	inspectIR(ir, tags, ops, indices)
	if !p.extended {
		return
	}
	ir.SchemaVersion = SubLemmaIRSchemaV2
	switch {
	case len(ir.Variables) == 0 && oneOf(ir.Conclusion.Op, "exists", "fin_exists"):
		ir.QuantifierClass = "exists"
	case ops["exists"] || ops["fin_exists"]:
		ir.QuantifierClass = "forall_exists"
		tags["recourse"] = true
	case ops["fin_forall"]:
		ir.QuantifierClass = "bounded_forall"
	default:
		ir.QuantifierClass = "universal"
	}
	if ops["pos_semidef"] || ops["pos_def"] {
		tags["psd"] = true
	}
	if ops["convex_on"] || ops["concave_on"] || ops["is_linear_map"] {
		tags["convex"] = true
	}
	hard := oneOf(ir.QuantifierClass, "universal", "bounded_forall") && !tags["convex"]
	dims := map[string]bool{}
	for _, typ := range p.types {
		dims[typ.m], dims[typ.n] = true, true
		if !oneOf(typ.sort, "Nat", "Int", "Bool", "Fin") {
			delete(tags, "discrete")
		}
		// All symbolic dimensions were checked against outer Nat bindings.
		m, _ := strconv.Atoi(typ.m)
		n, _ := strconv.Atoi(typ.n)
		switch {
		case typ.vector():
			tags["vector"] = true
			hard = hard && m <= 8
		case typ.sort == "Mat":
			tags["matrix"] = true
			hard = hard && m <= 4 && n <= 4
		case typ.function():
			hard = false
		}
	}
	for _, v := range ir.Variables {
		if v.Sort == "Nat" && dims[v.Name] {
			ir.Dimensions = append(ir.Dimensions, v.Name)
		}
	}
	for tag := range tags {
		ir.DomainTags = append(ir.DomainTags, tag)
	}
	slices.Sort(ir.DomainTags)
	ir.HardPrunable = &hard
}

var (
	irReal = regexp.MustCompile(`^-?[0-9]{1,256}(/[1-9][0-9]{0,255})?$`)
	irInt  = regexp.MustCompile(`^-?[0-9]{1,256}$`)
	irNat  = regexp.MustCompile(`^(0|[1-9][0-9]{0,255})$`)
)

func canonicalRational(s string) bool {
	if !irReal.MatchString(s) {
		return false
	}
	x, ok := new(big.Rat).SetString(s)
	return ok && x.RatString() == s
}
func compositeWitness(raw string, m, n int, matrix bool) bool {
	if m < 1 || n < 1 || len(raw) > 34000 {
		return false
	}
	var rows [][]string
	if matrix {
		if json.Unmarshal([]byte(raw), &rows) != nil || len(rows) != m {
			return false
		}
	} else {
		var row []string
		if json.Unmarshal([]byte(raw), &row) != nil {
			return false
		}
		rows = [][]string{row}
	}
	for _, row := range rows {
		if len(row) != n {
			return false
		}
		for _, s := range row {
			if !canonicalRational(s) {
				return false
			}
		}
	}
	// Re-encoding rejects whitespace, escapes and other alternate encodings.
	var data any = rows
	if !matrix {
		data = rows[0]
	}
	canonical, err := json.Marshal(data)
	return err == nil && string(canonical) == raw
}

// witnessTypedV2 checks the exact wire representation, not feasibility.
func witnessTypedV2(ir SubLemmaIR, w map[string]string) bool {
	if w == nil || len(w) != len(ir.Variables) {
		return false
	}
	dimension := func(d string, limit int) int {
		for _, v := range ir.Variables {
			if v.Name == d && v.Sort == "Nat" {
				d = w[d]
				break
			}
		}
		n, err := strconv.Atoi(d)
		if err != nil || n < 1 || n > limit || strconv.Itoa(n) != d {
			return 0
		}
		return n
	}
	for _, v := range ir.Variables {
		raw, ok := w[v.Name]
		if !ok {
			return false
		}
		switch v.Sort {
		case "Real":
			ok = canonicalRational(raw)
		case "Int":
			ok = irInt.MatchString(raw)
		case "Nat":
			ok = irNat.MatchString(raw)
		case "Bool":
			ok = oneOf(raw, "true", "false")
		case "Fin":
			i, err := strconv.Atoi(raw)
			ok = err == nil && irNat.MatchString(raw) && i < dimension(v.DimM, 16)
		case "PiVec", "EuclidVec":
			m := dimension(v.DimM, 16)
			ok = compositeWitness(raw, m, m, false)
		case "Mat":
			ok = compositeWitness(raw, dimension(v.DimM, 8), dimension(v.DimN, 8), true)
		default:
			return false
		}
		if !ok {
			return false
		}
	}
	return true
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
func (p *arithParser) matches(term *IRTerm) (matches bool) {
	defer func() {
		if r := recover(); r != nil && r != ErrUnsupportedStatement {
			panic(r)
		}
	}()
	return sameIR(p.proposition(), term) && p.peek() == ""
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
	if ir.SchemaVersion == SubLemmaIRSchemaV2 || len(s.Assumptions) != len(ir.Assumptions) {
		return false
	}
	matches := func(text string, term *IRTerm) bool {
		if s.Kind == "smt2_structured" && smtEqual(text, term) {
			return true
		}
		p := newArithmetic(text, names)
		return p.matches(term)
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
