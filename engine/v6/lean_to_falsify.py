"""Closed Lean arithmetic fragment. Keep the typed wire IR in sync with lean_to_falsify.go.

No Lean, Python, SymPy or SMT parser ever sees a model-supplied expression. Only
this bounded grammar can construct terms. In particular, Nat is not an Int alias.
"""

from __future__ import annotations

import hashlib
import json
import re
from typing import Any

IR_SCHEMA = "ar.sublemma_ir.v1"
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
    "*": 70,
    "/": 70,
    "^": 80,
}
IDENT = r"[A-Za-zα-ωΑ-Ω][A-Za-z0-9_α-ωΑ-Ω₀-₉']*"
TOKEN = re.compile(
    r"->|<=|>=|!=|/\\|\\/|\*\*|==|Real\.sqrt[A-Za-z0-9_α-ωΑ-Ω₀-₉']*|"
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


def _unify(args: list[Term], expected: str = "") -> str:
    sorts = {t["sort"] for t in args if t["sort"]}
    if expected:
        sorts.add(expected)
    if len(sorts) > 1 or "Prop" in sorts:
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
        if not isinstance(text, str) or len(text.encode()) > 16384 or "--" in text or "/-" in text:
            raise Unsupported("invalid source")
        aliases = ALIASES if names is None else {**ALIASES, "**": "^", "==": "=", "sqrt": "√"}
        self.tokens = [aliases.get(t, t) for t in TOKEN.findall(text)]
        if len(self.tokens) > 512:
            raise Unsupported("expression too large")
        self.names = {} if names is None else names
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

    def binders(self) -> None:
        while self.take("∀"):
            while True:
                grouped = self.take("(")
                start = self.pos
                while re.fullmatch(IDENT, self.peek()) and self.peek() not in RESERVED:
                    self.pos += 1
                names = self.tokens[start : self.pos]
                self.require(":")
                sort = SORTS.get(self.peek())
                if not sort or not names:
                    raise Unsupported("invalid binder")
                self.pos += 1
                for name in names:
                    if name in self.names or len(self.names) >= 16:
                        raise Unsupported("duplicate or excessive binder")
                    self.names[name] = sort
                if grouped:
                    self.require(")")
                if self.peek() != "(":
                    break
            self.require(",")

    def expr(self, floor: int = 0, depth: int = 0) -> Term:
        if depth >= 64:
            raise Unsupported("nesting limit")
        op = self.peek()
        self.pos += 1
        if op in ("(", "|"):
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
        elif op in self.names:
            left = {"op": "var", "sort": self.names[op], "value": op}
        elif re.fullmatch(r"0|[1-9][0-9]{0,63}", op):
            left = {"op": "num", "sort": "", "value": op}
        elif op in ("True", "False"):
            left = {"op": op, "sort": "Prop"}
        else:
            raise Unsupported("undeclared variable or unsupported term")
        while (prec := OPS.get(self.peek(), -1)) >= floor:
            op = self.peek()
            self.pos += 1
            right = self.expr(prec if op in ("∧", "∨", "^") else prec + 1, depth + 1)
            left = _term(op, left, right)
        return left

    def proposition(self) -> Term:
        term = self.expr()
        if term["sort"] != "Prop":
            raise Unsupported("expected proposition")
        return term


def translate_lean_statement(statement: str) -> Term:
    parser = _Parser(statement)
    parser.binders()
    terms = [parser.proposition()]
    while parser.take("→"):
        terms.append(parser.proposition())
    if parser.peek():
        raise Unsupported("trailing input")
    return {
        "schema_version": IR_SCHEMA,
        "variables": [{"name": name, "sort": sort} for name, sort in parser.names.items()],
        "assumptions": terms[:-1],
        "conclusion": terms[-1],
    }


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
    if len(assumptions) != len(ir["assumptions"]):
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
