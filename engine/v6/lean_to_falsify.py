"""Closed Lean arithmetic fragment. Keep the typed wire IR in sync with lean_to_falsify.go.

No Lean, Python, SymPy or SMT parser ever sees a model-supplied expression. Only
this bounded grammar can construct terms. In particular, Nat is not an Int alias.
"""

from __future__ import annotations

import hashlib
import json
import re
from fractions import Fraction
from typing import Any, NamedTuple

IR_SCHEMA = "ar.sublemma_ir.v1"
IR_SCHEMA_V2 = "ar.sublemma_ir.v2"
SORTS = {"ℝ": "Real", "ℤ": "Int", "ℕ": "Nat", "Real": "Real", "Int": "Int", "Nat": "Nat"}
ALIASES = {"forall": "∀", "->": "→", "<=": "≤", ">=": "≥", "!=": "≠", "/\\": "∧", "\\/": "∨"}
OPS = {
    "∨": 30,
    "∧": 35,
    "=": 50,
    "≠": 50,
    "<": 50,
    "≤": 50,
    ">": 50,
    "≥": 50,
    "+": 65,
    "-": 65,
    "•": 73,
    "*ᵥ": 73,
    "⬝ᵥ": 72,
    "*": 70,
    "/": 70,
    "^": 80,
}
IDENT = r"[A-Za-zα-ωΑ-Ω][A-Za-z0-9_α-ωΑ-Ω₀-₉']*"
TOKEN = re.compile(
    r"->|<=|>=|!=|/\\|\\/|\*\*|\*ᵥ|==|Real\.sqrt[A-Za-z0-9_α-ωΑ-Ω₀-₉']*|"
    + IDENT
    + r"|[0-9]+|[^ \t\r\n]"
)
RESERVED = frozenset((*SORTS, "min", "max", "abs", "sqrt", "Sum", "Function", "True", "False"))
Term = dict[str, Any]


class Unsupported(ValueError):
    """Not a closed proposition in the supported grammar."""


def canonical_hash(ir: Term) -> str:
    raw = json.dumps(ir, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(raw.encode()).hexdigest()


SCALARS = ("Real", "Int", "Nat")
VECTORS = ("PiVec", "EuclidVec")
FUNCTIONS = ("RealFun", "VecFun")
CONVEX = {"ConvexOn": "convex_on", "ConcaveOn": "concave_on", "IsLinearMap": "is_linear_map"}
MATRIX = {
    "PosSemidef": "pos_semidef",
    "PosDef": "pos_def",
    "IsSymm": "is_symmetric",
    "transpose": "transpose",
    "trace": "trace",
    "mulVec": "mul_vec",
}


def _require(ok: bool) -> None:
    if not ok:
        raise Unsupported("invalid type, dimension or scope")


def _walk(*roots: Term):
    # Left-associative chains can be much deeper than the parser call stack.
    stack = list(reversed(roots))
    visited = 0
    while stack:
        term = stack.pop()
        visited += 1
        _require(visited <= 2048)
        yield term
        stack.extend(reversed(term.get("args", ())))


def _terms(ir: Term):
    return _walk(*ir["assumptions"], ir["conclusion"])


def is_discrete(ir: Term) -> bool:
    if ir["schema_version"] == IR_SCHEMA_V2:
        return "discrete" in ir.get("domain_tags", ())
    return (
        bool(ir["variables"])
        and all(v["sort"] in ("Nat", "Int") for v in ir["variables"])
        and all(t["sort"] != "Real" and t["op"] != "sqrt" for t in _terms(ir))
    )


def is_hard_prunable(ir: Term) -> bool:
    return ir["schema_version"] == IR_SCHEMA or ir.get("hard_prunable") is True


def effective_domain_tags(ir: Term) -> list[str] | None:
    if ir["schema_version"] == IR_SCHEMA_V2:
        return ir.get("domain_tags")
    return ["discrete"] if is_discrete(ir) else None


class SubLemmaIR(dict):
    """Wire-compatible mapping; runtime helpers never add serialized fields."""

    IsDiscrete = is_discrete
    IsHardPrunable = is_hard_prunable
    EffectiveDomainTags = effective_domain_tags


class _Type(NamedTuple):
    sort: str
    m: str = ""
    n: str = ""

    def binder(self, name: str) -> str:
        return ":".join(filter(None, (name, *self)))

    def variable(self, name: str) -> Term:
        return {
            k: v
            for k, v in zip(("name", "sort", "dim_m", "dim_n"), (name, *self), strict=True)
            if v
        }


class _Node(dict):
    # Shape information is parser-local, not a second wire representation.
    def __init__(self, op: str, typ: _Type, *args: Term, value: str = ""):
        super().__init__(op=op, sort=typ.sort)
        self.typ = typ
        if value:
            self["value"] = value
        if args:
            self["args"] = list(args)


def _type(t: Term) -> _Type:
    return t.typ if isinstance(t, _Node) else _Type(t["sort"])


def _unify(args: list[Term], expected: str = "") -> str:
    sorts = {t["sort"] for t in args if t["sort"]}
    if expected:
        sorts.add(expected)
    if len(sorts) > 1 or not sorts.issubset(SCALARS):
        raise Unsupported("mixed or non-arithmetic sorts")
    return next(iter(sorts), "")


def _assign(t: Term, sort: str) -> None:
    if t["sort"]:
        if t["sort"] != sort:
            raise Unsupported("sort conflict")
        return
    if sort == "Nat" and t["op"] in ("neg", "abs"):
        raise Unsupported("no Nat negation/absolute value")
    t["sort"] = sort
    for child in t.get("args", []):
        if not child["sort"]:
            _assign(child, sort)


def _term(op: str, *children: Term) -> Term:
    args = list(children)
    if op in ("∧", "∨", "¬"):
        if any(t["sort"] != "Prop" for t in args):
            raise Unsupported("expected proposition")
        sort = "Prop"
    elif OPS.get(op) == 50:
        numeric = _unify(args) or "Nat"
        for child in args:
            _assign(child, numeric)
        sort = "Prop"
    else:
        operands = args
        if op == "^":
            _assign(args[1], "Nat")
            operands = args[:1]
        sort = _unify(operands, "Real" if op == "sqrt" else "")
        if sort == "Nat" and op in ("neg", "abs"):
            raise Unsupported("invalid Nat operation")
        if sort:
            for child in operands:
                _assign(child, sort)
    return {"op": op, "sort": sort, "args": args}


class _Parser:
    def __init__(self, text: str, names: dict[str, str] | None = None):
        if not isinstance(text, str) or len(text) > 16384 or "--" in text or "/-" in text:
            raise Unsupported("invalid source")
        try:
            _require(len(text.encode()) <= 16384)
        except UnicodeEncodeError as exc:
            raise Unsupported("invalid UTF-8") from exc
        aliases = ALIASES if names is None else {**ALIASES, "**": "^", "==": "=", "sqrt": "√"}
        self.tokens = [aliases.get(t, t) for t in TOKEN.findall(text)]
        if len(self.tokens) > 1024:
            raise Unsupported("expression too large")
        self.names = {k: _Type(v) for k, v in (names or {}).items()}
        self.variables: list[Term] = []
        self.assumptions: list[Term] = []
        self.types: list[_Type] = []
        self.constrained: set[str] = set()
        self.inferred: dict[str, set[str]] = {}
        self.scoped = 0
        self.extended = False
        self.symbolic = names is not None
        self.pos = 0

    def peek(self) -> str:
        return self.tokens[self.pos] if self.pos < len(self.tokens) else ""

    def take(self, token: str) -> bool:
        if self.peek() != token:
            return False
        self.pos += 1
        return True

    def require(self, token: str) -> None:
        if not self.take(token):
            raise Unsupported("unexpected token")

    def pop(self) -> str:
        t = self.peek()
        _require(bool(t))
        self.pos += 1
        return t

    def dimension(self, limit: int = 16) -> str:
        d = self.pop()
        _require(
            bool(re.fullmatch("[1-9][0-9]?", d) and int(d) <= limit)
            or any(v["name"] == d and v["sort"] == "Nat" for v in self.variables)
        )
        return d

    def fin_arg(self, limit: int = 16) -> str:
        self.require("(")
        self.require("Fin")
        d = self.dimension(limit)
        self.require(")")
        return d

    def real(self) -> None:
        _require(SORTS.get(self.pop()) == "Real")

    def annotation(self) -> _Type:
        if self.peek() in SORTS:
            sort = SORTS[self.pop()]
            if sort == "Real" and self.take("→"):
                self.real()
                return _Type("RealFun")
            return _Type(sort)
        if self.take("Bool"):
            return _Type("Bool")
        if self.take("Fin"):
            d = self.dimension()
            if self.take("→"):
                self.real()
                return _Type("PiVec", d)
            return _Type("Fin", d)
        if self.take("EuclideanSpace"):
            self.real()
            return _Type("EuclidVec", self.fin_arg())
        if self.take("Matrix"):
            m, n = self.fin_arg(8), self.fin_arg(8)
            self.real()
            return _Type("Mat", m, n)
        self.require("(")
        self.require("Fin")
        d = self.dimension()
        self.require("→")
        self.real()
        self.require(")")
        self.require("→")
        self.real()
        return _Type("VecFun", d)

    def bind(self, name: str, typ: _Type) -> None:
        _require(
            bool(re.fullmatch(IDENT, name)) and name not in RESERVED and name not in self.names
        )
        self.names[name] = typ
        self.extended |= typ.sort not in SCALARS

    def binders(self) -> None:
        while self.peek() == "∀" and self.tokens[self.pos + 2 : self.pos + 3] != [","]:
            self.pop()
            while True:
                grouped = self.take("(")
                names = []
                while re.fullmatch(IDENT, self.peek()):
                    names.append(self.pop())
                self.require(":")
                _require(bool(names))
                if (
                    self.peek() in SORTS
                    or self.peek() in ("Bool", "Fin", "EuclideanSpace")
                    or self.tokens[self.pos : self.pos + 2] in (["(", "Fin"], ["Matrix", "("])
                ):
                    typ = self.annotation()
                    for name in names:
                        _require(len(self.variables) < 24)
                        self.bind(name, typ)
                        self.variables.append(typ.variable(name))
                        self.types.append(typ)
                else:
                    _require(grouped and len(names) == 1 and self.scoped < 16)
                    self.assumptions.append(self.proposition())
                    self.bind(names[0], _Type("Prop"))
                    self.scoped += 1
                if grouped:
                    self.require(")")
                if self.peek() != "(":
                    break
            self.require(",")

    def check_function(self, name: str) -> None:
        if self.names[name].sort in FUNCTIONS:
            _require(name in self.constrained)
            self.constrained.remove(name)

    def scope(self, op: str, depth: int, domain: _Type | None = None) -> Term:
        grouped = self.take("(")
        name = self.pop()
        typ = self.annotation() if self.take(":") else domain or _Type("Fin")
        if grouped:
            self.require(")")
        if domain:
            _require(typ == domain)
        elif op != "∃":
            _require(typ.sort == "Fin")
        self.require("|" if domain else ",")
        _require(self.scoped < 16)
        self.scoped += 1
        self.bind(name, typ)
        self.extended = True
        if typ == _Type("Fin"):
            self.inferred[name] = set()
        body = self.expr(51 if op == "∑" else 0, depth)
        self.check_function(name)
        del self.names[name]
        self.scoped -= 1
        if name in self.inferred:
            dims = self.inferred.pop(name) or {
                v.m
                for v in self.names.values()
                if v.sort in VECTORS or (v.sort == "Mat" and v.m == v.n)
            }
            _require(len(dims) == 1)
            typ = _Type("Fin", dims.pop())
        self.types.append(typ)
        if op == "∑":
            _require(body["sort"] in (*SCALARS, ""))
            _assign(body, body["sort"] or "Nat")
            return _Node("fin_sum", _Type(body["sort"]), body, value=typ.binder(name))
        _require(body["sort"] == "Prop")
        if domain:
            self.require("}")
            return _Node("set_comp", _Type("Set"), body, value=typ.binder(name))
        tag = "fin_forall" if op == "∀" else "fin_exists" if typ.sort == "Fin" else "exists"
        return _Node(tag, _Type("Prop"), body, value=typ.binder(name))

    def index(self, arg: Term, dim: str) -> None:
        if arg["op"] == "num":
            _require(not dim.isdigit() or int(arg["value"]) < int(dim))
            _assign(arg, "Fin")
        else:
            _require(arg["op"] == "var" and arg["sort"] == "Fin")
            if arg["value"] in self.inferred:
                self.inferred[arg["value"]].add(dim)
            else:
                _require(_type(arg).m == dim)

    def apply(self, head: Term, depth: int) -> Term:
        typ = _type(head)
        arg = self.expr(101, depth)
        if typ.sort in VECTORS:
            self.index(arg, typ.m)
            return _Node("vec_get", _Type("Real"), head, arg)
        if typ.sort == "Mat":
            self.index(arg, typ.m)
            col = self.expr(101, depth)
            self.index(col, typ.n)
            return _Node("mat_get", _Type("Real"), head, arg, col)
        if typ.sort == "RealFun":
            _assign(arg, "Real")
        else:
            _require(_type(arg) == _Type("PiVec", typ.m))
        return _Node("fun_apply", _Type("Real"), head, arg)

    def matrix(self, op: str, a: Term, depth: int) -> Term:
        typ = _type(a)
        _require(typ.sort == "Mat" and op in MATRIX)
        if op == "mulVec":
            return self.binary("*ᵥ", a, self.expr(101, depth))
        if op == "transpose":
            return _Node("transpose", _Type("Mat", typ.n, typ.m), a)
        _require(typ.m == typ.n)
        return _Node(MATRIX[op], _Type("Real" if op == "trace" else "Prop"), a)

    def convex(self, op: str, depth: int) -> Term:
        self.real()
        args = []
        if op != "IsLinearMap":
            grouped = self.take("(")
            if self.take("{"):
                # The following function determines the domain of an untyped set binder.
                end = self.pos
                while end < len(self.tokens) and self.tokens[end] != "}":
                    end += 1
                end += 2 if grouped else 1
                _require(end < len(self.tokens) and self.tokens[end] in self.names)
                fn = self.names[self.tokens[end]]
                domain = _Type("PiVec", fn.m) if fn.sort == "VecFun" else _Type("Real")
                args.append(self.scope("{", depth, domain))
            else:
                self.require("Set")
                self.require(".")
                kind = self.pop()
                _require(kind in ("univ", "Icc", "Ici"))
                bounds = [self.expr(101, depth) for _ in range({"Icc": 2, "Ici": 1}.get(kind, 0))]
                args.append(_Node("set_" + kind.lower(), _Type("Set"), *bounds))
            if grouped:
                self.require(")")
        f = self.expr(101, depth)
        _require(f["op"] == "var" and f["sort"] in FUNCTIONS)
        if args and args[0]["op"] in ("set_icc", "set_ici"):
            for bound in args[0]["args"]:
                if f["sort"] == "RealFun":
                    _assign(bound, "Real")
                else:
                    _require(_type(bound) == _Type("PiVec", _type(f).m))
        self.constrained.add(f["value"])
        return _Node(CONVEX[op], _Type("Prop"), *args, f)

    def binary(self, op: str, a: Term, b: Term) -> Term:
        x, y = _type(a), _type(b)
        if op == "•":
            _require(y.sort in (*VECTORS, "Mat"))
            _assign(a, "Real")
            return _Node("m_smul" if y.sort == "Mat" else "v_smul", y, a, b)
        if op == "*ᵥ":
            _require(x.sort == "Mat" and y == _Type("PiVec", x.n))
            return _Node("mul_vec", _Type("PiVec", x.m), a, b)
        if op == "*" and x.sort == "Mat":
            _require(y.sort == "Mat" and x.n == y.m)
            return _Node("mat_mul", _Type("Mat", x.m, y.n), a, b)
        if op == "⬝ᵥ":
            _require(x == y and x.sort in VECTORS)
            return _Node("dot", _Type("Real"), a, b)
        if op in ("+", "-") and x.sort in (*VECTORS, "Mat"):
            _require(x == y)
            prefix = "m_" if x.sort == "Mat" else "v_"
            return _Node(prefix + ("add" if op == "+" else "sub"), x, a, b)
        if OPS[op] == 50 and (x.sort or y.sort) in (*VECTORS, "Mat", "Bool", "Fin"):
            typ = x if x.sort else y
            if typ.sort == "Fin":
                for t in (a, b):
                    _require(t["sort"] == "Fin" or t["op"] == "num")
                    _assign(t, "Fin")
                _require(not x.m or not y.m or x.m == y.m)
            else:
                _require(op in ("=", "≠") or typ.sort == "PiVec")
                if x != y:
                    zero = b if x.sort else a
                    _require(typ.sort != "Bool" and zero["op"] == "num" and zero["value"] == "0")
                    _assign(zero, typ.sort)
            return _Node(op, _Type("Prop"), a, b)
        return _term(op, a, b)

    def expr(self, floor: int = 0, depth: int = 0) -> Term:
        if depth >= 64:
            raise Unsupported("nesting limit")
        op = self.peek()
        self.pos += 1
        if op in self.names:
            _require(self.names[op].sort != "Prop")
            left = _Node("var", self.names[op], value=op)
        elif op in ("∀", "∃", "∑"):
            left = self.scope(op, depth + 1)
        elif op in ("true", "false"):
            self.extended = True
            left = _Node(op, _Type("Bool"))
        elif op in ("‖", "norm"):
            a = self.expr(0 if op == "‖" else 100, depth + 1)
            if op == "‖":
                self.require("‖")
            _require(a["sort"] in VECTORS)
            left = _Node("pi_norm" if a["sort"] == "PiVec" else "euclid_norm", _Type("Real"), a)
        elif op in CONVEX:
            left = self.convex(op, depth + 1)
        elif op in ("dotProduct", "dot"):
            left = self.binary("⬝ᵥ", self.expr(101, depth + 1), self.expr(101, depth + 1))
        elif op == "Matrix" or op in MATRIX:
            if op == "Matrix":
                self.require(".")
                op = self.pop()
            left = self.matrix(op, self.expr(101, depth + 1), depth + 1)
        elif op in ("(", "|"):
            left = self.expr(0, depth + 1)
            self.require(")" if op == "(" else "|")
            if op == "|":
                left = _term("abs", left)
        elif op in ("¬", "-", "√", "Real.sqrt", "abs"):
            tag = {"-": "neg", "√": "sqrt", "Real.sqrt": "sqrt"}.get(op, op)
            left = _term(tag, self.expr({"¬": 40, "-": 75}.get(op, 100), depth + 1))
        elif op in ("min", "max"):
            if self.symbolic and self.take("("):
                a = self.expr(0, depth + 1)
                if self.take(","):
                    b = self.expr(0, depth + 1)
                    self.require(")")
                else:
                    self.require(")")
                    b = self.expr(100, depth + 1)
            else:
                a = self.expr(100, depth + 1)
                b = self.expr(100, depth + 1)
            left = _term(op, a, b)
        elif re.fullmatch(r"0|[1-9][0-9]{0,63}", op):
            left = {"op": "num", "sort": "", "value": op}
        elif op in ("True", "False"):
            left = {"op": op, "sort": "Prop"}
        else:
            raise Unsupported("undeclared variable or unsupported term")
        while self.peek() in (".", "ᵀ"):
            method = "transpose" if self.pop() == "ᵀ" else self.pop()
            left = self.matrix(method, left, depth + 1)
        if (
            floor <= 100
            and left["sort"] in (*VECTORS, "Mat", *FUNCTIONS)
            and (self.peek() in self.names or self.peek() == "(" or self.peek().isdigit())
        ):
            left = self.apply(left, depth + 1)
        while (prec := OPS.get(self.peek(), -1)) >= floor:
            op = self.peek()
            self.pos += 1
            right = self.expr(prec if op in ("∧", "∨", "^") else prec + 1, depth + 1)
            left = self.binary(op, left, right)
        return left

    def proposition(self) -> Term:
        term = self.expr()
        if term["sort"] != "Prop":
            raise Unsupported("expected proposition")
        return term


def _soc(t: Term) -> bool:
    if t["op"] == "euclid_norm":
        return True
    if t["op"] != "sqrt" or t["args"][0]["op"] != "fin_sum":
        return False
    body = t["args"][0]["args"][0]
    return body["op"] == "^" and body["args"][1].get("value") == "2"


def _linear(t: Term) -> bool:
    op = t["op"]
    if op in ("num", "var", "vec_get", "mat_get", "mul_vec"):
        return True
    args = t.get("args", [])
    if op in ("*", "v_smul"):
        return any(a["op"] == "num" for a in args) and all(map(_linear, args))
    if op == "/":
        return args[1]["op"] == "num" and _linear(args[0])
    return op in ("+", "-", "neg", "v_add", "v_sub", "fin_sum") and all(map(_linear, args))


def _geometry(t: Term, tags: set[str], indices: dict[str, str], bounded: bool = False) -> None:
    op = t["op"]
    if op in ("fin_forall", "fin_exists", "fin_sum"):
        name, dim = t["value"].split(":Fin:")
        indices = {**indices, name: dim}
    if OPS.get(op) == 50:
        # Check Fin comparisons only after all indexing constraints are resolved.
        a, b = t["args"]
        if a["sort"] == "Fin":
            if a["op"] == "num":
                a, b = b, a
            dim = indices[a["value"]]
            if b["op"] == "num":
                _require(not dim.isdigit() or int(b["value"]) < int(dim))
            else:
                _require(indices[b["value"]] == dim)
        if any(map(_soc, t["args"])):
            tags.add("soc")
        ops = {u["op"] for u in _walk(t)}
        inequality = op not in ("=", "≠")
        if (
            ("fin_sum" in ops and "vec_get" in ops)
            or (inequality and "mul_vec" in ops)
            or (bounded and inequality and "vec_get" in ops and all(map(_linear, t["args"])))
        ):
            tags.add("polyhedral")
    for a in t.get("args", ()):
        _geometry(a, tags, indices, bounded or op == "fin_forall")


def _classify(ir: Term, types: list[_Type], terms: list[Term]) -> None:
    ir["schema_version"] = IR_SCHEMA_V2
    variables = ir["variables"]
    dims = {d for typ in types for d in (typ.m, typ.n)}
    dimensions = [v["name"] for v in variables if v["sort"] == "Nat" and v["name"] in dims]
    if dimensions:
        ir["dimensions"] = dimensions
    ops = {t["op"] for t in terms}
    exists = {"exists", "fin_exists"}
    if not variables and ir["conclusion"]["op"] in exists:
        quantifier = "exists"
    elif ops & exists:
        quantifier = "forall_exists"
    elif "fin_forall" in ops:
        quantifier = "bounded_forall"
    else:
        quantifier = "universal"
    ir["quantifier_class"] = quantifier
    tags = set()
    sorts = {t.sort for t in types}
    if (
        variables
        and sorts <= {"Nat", "Int", "Bool", "Fin"}
        and not ops.intersection({"sqrt", "pi_norm", "euclid_norm"})
        and not any(t["sort"] == "Real" for t in terms)
    ):
        tags.add("discrete")
    if sorts.intersection(VECTORS):
        tags.add("vector")
    if "Mat" in sorts:
        tags.add("matrix")
    if ops & {"pos_def", "pos_semidef"}:
        tags.add("psd")
    if ops.intersection(CONVEX.values()):
        tags.add("convex")
    if quantifier == "forall_exists":
        tags.add("recourse")
    indices = {v["name"]: v["dim_m"] for v in variables if v["sort"] == "Fin"}
    for root in [*ir["assumptions"], ir["conclusion"]]:
        _geometry(root, tags, indices)
    if tags:
        ir["domain_tags"] = sorted(tags)
    # Symbolic dimensions are checked against outer Nat bindings at parse time.
    ir["hard_prunable"] = (
        quantifier in ("universal", "bounded_forall")
        and not sorts.intersection(FUNCTIONS)
        and "convex" not in tags
        and all(
            int(d) <= (4 if typ.sort == "Mat" else 8)
            for typ in types
            if typ.sort in (*VECTORS, "Mat")
            for d in (typ.m, typ.n)
            if d.isdigit()
        )
    )


def translate_lean_statement(statement: str) -> SubLemmaIR:
    parser = _Parser(statement)
    parser.binders()
    conclusion = parser.proposition()
    while parser.take("→"):
        parser.assumptions.append(conclusion)
        conclusion = parser.proposition()
    _require(not parser.peek())
    for name in parser.names:
        parser.check_function(name)
    ir = SubLemmaIR(
        schema_version=IR_SCHEMA,
        variables=parser.variables,
        assumptions=parser.assumptions,
        conclusion=conclusion,
    )
    terms = list(_terms(ir))  # One node budget across assumptions and conclusion.
    if parser.extended:
        _classify(ir, parser.types, terms)
    return ir


def _rational(raw: str) -> bool:
    return (
        isinstance(raw, str)
        and bool(re.fullmatch(r"-?[0-9]{1,256}(/[1-9][0-9]{0,255})?", raw))
        and str(Fraction(raw)) == raw
    )


def witness_typed_v2(ir: Term, w: dict[str, str]) -> bool:
    """Validate wire values, not feasibility. Never coerce JSON numbers or floats."""
    if not isinstance(w, dict) or len(w) != len(ir["variables"]):
        return False
    nat = {v["name"] for v in ir["variables"] if v["sort"] == "Nat"}

    def dimension(d: str, limit: int) -> int:
        value = w.get(d) if d in nat else d
        if not isinstance(value, str) or not re.fullmatch("[1-9][0-9]?", value):
            return 0
        return int(value) if int(value) <= limit else 0

    for v in ir["variables"]:
        raw, sort = w.get(v["name"]), v["sort"]
        if not isinstance(raw, str):
            return False
        if sort == "Real":
            valid = _rational(raw)
        elif sort == "Int":
            valid = re.fullmatch("-?[0-9]{1,256}", raw)
        elif sort == "Nat":
            valid = re.fullmatch("0|[1-9][0-9]{0,255}", raw)
        elif sort == "Bool":
            valid = raw in ("true", "false")
        elif sort == "Fin":
            valid = re.fullmatch("0|[1-9][0-9]?", raw) and int(raw) < dimension(v["dim_m"], 16)
        elif sort in (*VECTORS, "Mat"):
            matrix = sort == "Mat"
            m = dimension(v["dim_m"], 8 if matrix else 16)
            n = dimension(v["dim_n"], 8) if matrix else m
            if not m or not n or len(raw) > 34000:
                return False
            try:
                data = json.loads(raw)
            except (ValueError, RecursionError):
                return False
            if not isinstance(data, list) or len(data) != m:
                return False
            rows = data if matrix else [data]
            valid = (
                all(
                    isinstance(row, list) and len(row) == n and all(map(_rational, row))
                    for row in rows
                )
                and json.dumps(data, separators=(",", ":")) == raw
            )
        else:
            return False
        if not valid:
            return False
    return True


witnessTypedV2 = witness_typed_v2


_SMT_OP = {"≤": "<=", "≥": ">=", "≠": "distinct", "∧": "and", "∨": "or", "¬": "not", "neg": "-"}


def smt_symbol(name: str) -> str:
    # Non-simple identifiers cannot introduce commands, quotes, or delimiters.
    if re.fullmatch("[a-zA-Z][a-zA-Z0-9_]*", name) and name not in {
        "true",
        "false",
        "let",
        "and",
        "or",
        "not",
        "div",
        "ite",
        "distinct",
        "xor",
        "assert",
        "exists",
        "as",
    }:
        return name
    return f"|{name}|"


def smt_term(t: Term) -> str:
    op, sort = t["op"], t["sort"]
    if op == "var":
        return smt_symbol(t["value"])
    if op == "num":
        return t["value"]
    if op in ("True", "False"):
        return op.lower()
    args = [smt_term(x) for x in t["args"]]
    a, b = args[0], args[-1]
    if op == "/":
        div = "/" if sort == "Real" else "div"
        text = f"(ite (= {b} 0) 0 ({div} {a} {b}))"
    elif op == "-" and sort == "Nat":
        text = f"(ite (< {a} {b}) 0 (- {a} {b}))"
    elif op == "abs":
        text = f"(ite (< {a} 0) (- {a}) {a})"
    elif op == "sqrt":
        text = f"(ite (<= {a} 0) 0.0 (^ {a} 0.5))"
    elif op in ("min", "max"):
        text = f"(ite ({'<' if op == 'min' else '>'} {a} {b}) {a} {b})"
    else:
        text = f"({_SMT_OP.get(op, op)} {' '.join(args)})"
    if len(text.encode()) > 65536:
        raise Unsupported("SMT expansion limit")
    return text


def _smt_equal(text: str, term: Term) -> bool:
    def tokens(value: str) -> list[str]:
        return value.replace("(", " ( ").replace(")", " ) ").split()

    return tokens(text) == tokens(smt_term(term))


def equivalent_spec(ir: Term, spec: Term) -> bool:
    """Empty formula fields request derivation. Never accept a partial different formula."""
    names = {v["name"]: v["sort"] for v in ir["variables"]}
    variables = spec.get("variables", [])
    supplied = [{"name": v["name"], "sort": SORTS.get(v["sort"])} for v in variables]
    if (variables or spec["kind"] == "finite_grid") and supplied != ir["variables"]:
        return False
    if spec["kind"] == "unsupported_abstract":
        return False
    assumptions = spec.get("assumptions", [])
    conclusion = spec.get("conclusion", "")
    smt = spec.get("smt2_conclusion", "")
    if not (assumptions or conclusion or smt):
        return True
    if ir["schema_version"] == IR_SCHEMA_V2 or len(assumptions) != len(ir["assumptions"]):
        return False

    def matches(text: str, expected: Term) -> bool:
        if spec["kind"] == "smt2_structured" and _smt_equal(text, expected):
            return True
        parser = _Parser(text, names)
        return parser.proposition() == expected and not parser.peek()

    return (
        all(matches(text, term) for text, term in zip(assumptions, ir["assumptions"], strict=True))
        and (not conclusion or matches(conclusion, ir["conclusion"]))
        and (not smt or _smt_equal(smt, ir["conclusion"]))
    )
