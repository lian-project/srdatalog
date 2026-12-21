#!/usr/bin/env python3
"""Translate the pinned Souffle `ddisasm.dl` extraction into a mini_linq `datalog!` program.

Mechanical, checked translation of exactly the Souffle subset this file uses; any
other syntax is rejected. Decisions (recorded in the crate README section of
`backends/gpu/README.md` and `CHANGELOG.md`):

* Logical types: symbol family -> interned `u32`; unsigned family -> `u64`;
  `number` -> `i64`; the record `stack_var=[register,number]` is flattened into
  two columns everywhere (atoms, negations, heads, I/O).
* Stored columns hold PatchedWindow32 word codes (`cq_word`): `u32` for unsigned, `i32`
  for number. Loaded `Facts` are logical and `encode` maps them through the
  static dictionary; `Results` are coded and `write` decodes them.
* `as(e,T)` is a typed bit reinterpretation, identity on codes and within one
  base type on words; arithmetic decodes its operands (`words.dec_*`) and
  wraps in the Souffle 64-bit domain.
* Per site (arith.md §3): a computed value keying a positive atom is encoded
  with `words.lookup_*` (an absent word matches nothing: the lane drops); a
  stored computed value with `words.intern_*` unless the body already matched
  the same expression (its matched code is reused); filters compare decoded
  words. Literals must lie in the code window. Ordered `where` predicates
  compare codes only when neither column can hold a dynamic code (fixpoint
  over stores and copies); otherwise they compare decoded words.
* `@functor_data_{valid,unsigned,signed}(ea,w)` become one join per distinct
  `(ea,w)` on the host memory image `r_mem(ea,width,unsigned,signed)`; every
  value read must be guarded by `valid(...)=1` on the same arguments.
* `X = range(a,b,s)` becomes an equality-only recursive walk over two
  auxiliary relations (forgen.md §4.4 option C; see `expand_ranges`).
* `X = e` with a lone variable becomes `let` when `e` is computable first,
  otherwise a filter; `X = "lit"`/`X = 7` substitutes the constant.
* Subsumption (`<=` clauses) is dropped (user decision): value_reg is
  insert-only and keeps every Steps value.
* `.plan` directives are recorded, not translated (join orders come later).
* `false` bodies are empty clauses and are dropped; the one source fact
  becomes a generated host input.
Every clause keeps a stable label `L<line>_<head>`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_SOURCE = Path("/data/design-notes/ddisasm-port/full/ddisasm-ascent/ddisasm.dl")

RUST = {"symbol": "u32", "unsigned": "u64", "number": "i64"}   # logical words
SUFFIX = {"unsigned": "u64", "number": "i64"}
CODE = {"symbol": "u32", "unsigned": "u32", "number": "i32"}   # stored codes
WORD = {"unsigned": "u", "number": "n"}                         # `words.dec_u`, ...
# PatchedWindow32 leaves [-2³⁰, 2³⁰) direct even at the largest admissible band width.
# A literal emitted as a code (including in ordered predicates) must remain
# direct for *every* input, not just for the default 2²⁰ bands.
WINDOW = 1 << 30
MEM_KINDS = ["unsigned", "unsigned", "unsigned", "number"]      # r_mem(ea, width, u, s)


def code_literal(value: int, kind: str, line: int) -> str:
    """Code of an in-window literal (its low 32 bits)."""
    if kind == "unsigned" and value < 0:
        fail(line, "negative unsigned literal")
    if not -WINDOW <= value < WINDOW:
        fail(line, f"literal {value} outside the word-code window")
    return f"{value}{CODE[kind]}"


class TranslateError(Exception):
    pass


def fail(line: int, message: str):
    raise TranslateError(f"DL:{line}: {message}")


# ---------------------------------------------------------------- lexer
TOKEN = re.compile(
    r"""(?P<ws>\s+)|(?P<str>"[^"\n]*")|(?P<num>\d+)|(?P<id>[A-Za-z_][A-Za-z0-9_]*)|"""
    r"""(?P<op>:-|<=|>=|!=|<:|[()\[\],.:<>=+\-*@!])"""
)


@dataclass
class Tok:
    kind: str
    text: str
    line: int


def lex(text: str, line: int) -> list[Tok]:
    out, pos = [], 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            fail(line + text.count("\n", 0, pos), f"unknown syntax near {text[pos:pos + 20]!r}")
        kind = m.lastgroup
        if kind != "ws":
            out.append(Tok(kind, m.group(), line + text.count("\n", 0, pos)))
        pos = m.end()
    return out


# ---------------------------------------------------------------- AST
@dataclass(frozen=True)
class Var:
    name: str


@dataclass(frozen=True)
class Wild:
    pass


@dataclass(frozen=True)
class Num:
    value: int


@dataclass(frozen=True)
class Str:
    value: str


@dataclass(frozen=True)
class Bin:
    op: str
    left: object
    right: object


@dataclass(frozen=True)
class Cast:
    expr: object
    type: str


@dataclass(frozen=True)
class Call:
    name: str  # functor (without @), max, range
    args: tuple


@dataclass(frozen=True)
class Record:
    items: tuple


@dataclass
class Atom:
    name: str
    args: list
    negated: bool = False


@dataclass
class Cmp:
    op: str
    left: object
    right: object


@dataclass
class Clause:
    line: int
    head: Atom
    body: list
    subsumes: Atom | None = None
    false_body: bool = False
    tag: str = ""  # label suffix for clauses derived from one source clause


class Parser:
    def __init__(self, toks: list[Tok]):
        self.toks, self.i = toks, 0

    def peek(self, k=0):
        return self.toks[self.i + k] if self.i + k < len(self.toks) else Tok("eof", "", -1)

    def take(self, text=None, kind=None):
        t = self.peek()
        if (text is not None and t.text != text) or (kind is not None and t.kind != kind):
            fail(t.line, f"expected {text or kind}, found {t.text!r}")
        self.i += 1
        return t

    def atom(self):
        name = self.take(kind="id").text
        self.take("(")
        args = []
        if self.peek().text != ")":
            args.append(self.expr())
            while self.peek().text == ",":
                self.take(",")
                args.append(self.expr())
        self.take(")")
        return Atom(name, args)

    def expr(self):
        left = self.term()
        while self.peek().text in "+-" and self.peek().kind == "op":
            op = self.take().text
            left = Bin(op, left, self.term())
        return left

    def term(self):
        left = self.factor()
        while self.peek().text == "*":
            self.take("*")
            left = Bin("*", left, self.factor())
        return left

    def factor(self):
        t = self.peek()
        if t.text == "(":
            self.take("(")
            e = self.expr()
            self.take(")")
            return e
        if t.text == "-" and self.peek(1).kind == "num":
            self.take("-")
            return Num(-int(self.take(kind="num").text))
        if t.kind == "num":
            self.take()
            return Num(int(t.text))
        if t.kind == "str":
            self.take()
            return Str(t.text[1:-1])
        if t.text == "[":
            self.take("[")
            items = [self.expr()]
            while self.peek().text == ",":
                self.take(",")
                items.append(self.expr())
            self.take("]")
            return Record(tuple(items))
        if t.text == "@":
            self.take("@")
            name = self.take(kind="id").text
            return Call(name, tuple(self.args()))
        if t.kind == "id":
            self.take()
            if t.text == "as":
                self.take("(")
                e = self.expr()
                self.take(",")
                ty = self.take(kind="id").text
                self.take(")")
                return Cast(e, ty)
            if t.text in ("max", "range"):
                return Call(t.text, tuple(self.args()))
            if self.peek().text == "(":
                fail(t.line, f"unsupported call {t.text}(...)")
            return Wild() if t.text == "_" else Var(t.text)
        fail(t.line, f"unexpected token {t.text!r}")

    def args(self):
        self.take("(")
        out = [self.expr()]
        while self.peek().text == ",":
            self.take(",")
            out.append(self.expr())
        self.take(")")
        return out

    def literal(self):
        t = self.peek()
        if t.text == "!":
            self.take("!")
            a = self.atom()
            a.negated = True
            return a
        if t.kind == "id" and self.peek(1).text == "(" and t.text not in ("as", "max", "range"):
            return self.atom()
        if t.text == "false":
            self.take()
            return "false"
        left = self.expr()
        op = self.take(kind="op").text
        if op not in ("=", "!=", "<", "<=", ">", ">="):
            fail(t.line, f"unsupported comparison {op}")
        return Cmp(op, left, self.expr())

    def clause(self, line: int) -> Clause:
        head = self.atom()
        subsumes = None
        if self.peek().text == "<=":
            self.take("<=")
            subsumes = self.atom()
        if self.peek().text == ".":
            self.take(".")
            if subsumes:
                fail(line, "subsumption without body")
            return Clause(line, head, [])
        self.take(":-")
        body = [self.literal()]
        while self.peek().text == ",":
            self.take(",")
            body.append(self.literal())
        self.take(".")
        if self.peek().kind != "eof":
            fail(self.peek().line, "trailing tokens after clause")
        false_body = "false" in body
        if false_body and body != ["false"]:
            fail(line, "false mixed with other literals")
        return Clause(line, head, [] if false_body else body, subsumes, false_body)


# ---------------------------------------------------------------- program
@dataclass
class Program:
    sha256: str
    base: dict = field(default_factory=dict)          # type name -> symbol|unsigned|number|record
    records: dict = field(default_factory=dict)       # record type -> [(field, type)]
    decls: dict = field(default_factory=dict)         # rel -> [(name, type)]
    decl_line: dict = field(default_factory=dict)
    inputs: dict = field(default_factory=dict)        # rel -> filename
    input_line: dict = field(default_factory=dict)
    outputs: list = field(default_factory=list)
    printsize: list = field(default_factory=list)
    functors: dict = field(default_factory=dict)
    plans: list = field(default_factory=list)
    clauses: list = field(default_factory=list)


def strip_comments(text: str) -> str:
    if "/*" in text:
        fail(text[: text.index("/*")].count("\n") + 1, "block comments are not supported")
    return re.sub(r"//[^\n]*", "", text)


def parse_program(path: Path) -> Program:
    raw = path.read_text()
    prog = Program(hashlib.sha256(raw.encode()).hexdigest())
    prog.base.update({"symbol": "symbol", "unsigned": "unsigned", "number": "number"})
    text = strip_comments(raw)
    lines = text.split("\n")
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        start = i + 1
        if not line:
            i += 1
            continue
        if line.startswith("."):
            stmt = line
            if line.startswith(".decl"):
                while stmt.count("(") > stmt.count(")"):
                    i += 1
                    stmt += " " + lines[i].strip()
            i += 1
            directive(prog, stmt, start)
            continue
        # clause: accumulate until a line ending in '.' (clause terminator)
        stmt = line
        while not stmt.rstrip().endswith("."):
            i += 1
            if i >= len(lines):
                fail(start, "unterminated clause")
            stmt += "\n" + lines[i]
        i += 1
        prog.clauses.append(Parser(lex(stmt, start)).clause(start))
    return prog


def directive(prog: Program, stmt: str, line: int):
    if m := re.fullmatch(r"\.type\s+(\w+)\s*<:\s*(\w+)", stmt):
        if m[2] not in prog.base:
            fail(line, f"unknown base type {m[2]}")
        prog.base[m[1]] = prog.base[m[2]]
    elif m := re.fullmatch(r"\.type\s+(\w+)\s*=\s*\[(.*)\]", stmt):
        fields = [tuple(p.strip() for p in f.split(":")) for f in m[2].split(",")]
        for _, t in fields:
            if prog.base.get(t) not in ("symbol", "unsigned", "number"):
                fail(line, f"record field type {t} must be scalar")
        prog.base[m[1]] = "record"
        prog.records[m[1]] = fields
    elif m := re.fullmatch(r"\.decl\s+(\w+)\s*\((.*)\)\s*(overridable)?", stmt, re.S):
        cols = []
        for part in m[2].split(","):
            n, t = (p.strip() for p in part.split(":"))
            if t not in prog.base:
                fail(line, f"unknown type {t}")
            cols.append((n, t))
        if m[1] in prog.decls:
            fail(line, f"duplicate decl {m[1]}")
        prog.decls[m[1]] = cols
        prog.decl_line[m[1]] = line
    elif m := re.fullmatch(r'\.input\s+(\w+)(?:\(filename="([^"]+)"\))?', stmt):
        prog.inputs[m[1]] = m[2] or f"{m[1]}.facts"
        prog.input_line[m[1]] = line
    elif m := re.fullmatch(r"\.output\s+(\w+)", stmt):
        prog.outputs.append(m[1])
    elif m := re.fullmatch(r"\.printsize\s+(\w+)", stmt):
        prog.printsize.append(m[1])
    elif m := re.fullmatch(r"\.functor\s+(\w+)\((.*)\):(\w+)", stmt):
        prog.functors[m[1]] = ([p.split(":")[1].strip() for p in m[2].split(",")], m[3])
    elif m := re.fullmatch(r"\.plan\s+(.*)", stmt):
        prog.plans.append((line, m[1]))
    else:
        fail(line, f"unsupported directive {stmt!r}")


# ---------------------------------------------------------------- typing helpers
FUNCTORS = {"functor_data_valid": "valid", "functor_data_unsigned": "unsigned", "functor_data_signed": "signed"}


class Typer:
    def __init__(self, prog: Program):
        self.prog = prog

    def kind(self, t: str) -> str:
        return self.prog.base[t]

    def flat(self, rel: str):
        """Physical flattened columns [(name, kind)]."""
        out = []
        for n, t in self.prog.decls[rel]:
            if self.kind(t) == "record":
                for fn, ft in self.prog.records[t]:
                    out.append((f"{n}_{fn}", self.kind(ft)))
            else:
                out.append((n, self.kind(t)))
        return out


def vars_of(e) -> set:
    if isinstance(e, Var):
        return {e.name}
    if isinstance(e, Bin):
        return vars_of(e.left) | vars_of(e.right)
    if isinstance(e, Cast):
        return vars_of(e.expr)
    if isinstance(e, Call):
        return set().union(*(vars_of(a) for a in e.args))
    if isinstance(e, Record):
        return set().union(*(vars_of(a) for a in e.items))
    return set()


def subst(e, env: dict):
    if isinstance(e, Var):
        return env.get(e.name, e)
    if isinstance(e, Bin):
        return Bin(e.op, subst(e.left, env), subst(e.right, env))
    if isinstance(e, Cast):
        return Cast(subst(e.expr, env), e.type)
    if isinstance(e, Call):
        return Call(e.name, tuple(subst(a, env) for a in e.args))
    if isinstance(e, Record):
        return Record(tuple(subst(a, env) for a in e.items))
    return e


def show(e) -> str:
    if isinstance(e, Var):
        return e.name
    if isinstance(e, Num):
        return str(e.value)
    if isinstance(e, Str):
        return json.dumps(e.value)
    if isinstance(e, Bin):
        return f"({show(e.left)}{e.op}{show(e.right)})"
    if isinstance(e, Cast):
        return f"as({show(e.expr)},{e.type})"
    if isinstance(e, Call):
        return f"{e.name}({','.join(show(a) for a in e.args)})"
    if isinstance(e, Record):
        return "[" + ",".join(show(a) for a in e.items) + "]"
    return "_"


def const_name(s: str) -> str:
    name = re.sub(r"[^A-Za-z0-9]", "_", s)
    return f"s_{name}" if name else "s_empty"


# ---------------------------------------------------------------- clause lowering
class Lowering:
    """Lower one Souffle clause to `datalog!` rule text."""

    def __init__(self, gen: "Generator", clause: Clause):
        self.gen, self.c, self.prog = gen, clause, gen.prog
        self.types: dict[str, str] = {}      # var -> kind (symbol|unsigned|number)
        self.value_vars: set[str] = set()    # let/for bound (owned values)
        self.atom_vars: set[str] = set()     # bound by positive atoms (references)
        self.logical_lets: set[str] = set()  # numeric lets holding a decoded word
        self.var_columns: dict[str, list] = {}  # var -> positive atom columns (rel, index)
        self.matched: dict[tuple, str] = {}  # (expr, kind) -> code let keying a positive atom
        self.copies: dict[str, object] = {}  # code let -> copied code expression
        self.head_dynamic: list[bool] = []   # per flattened head column
        self.codec = {"lookups": 0, "interns": 0, "matched_stores": 0, "decoded_compares": 0}
        self.counter = 0

    def err(self, message):
        fail(self.c.line, message)

    def fresh(self, prefix):
        self.counter += 1
        return f"{prefix}{self.counter}"

    # -- record flattening: returns flattened arg list for an atom
    def flatten_args(self, atom: Atom):
        decl = self.prog.decls.get(atom.name)
        if decl is None:
            self.err(f"undeclared relation {atom.name}")
        if len(decl) != len(atom.args):
            self.err(f"{atom.name}: arity {len(atom.args)} != {len(decl)}")
        out = []
        for (n, t), a in zip(decl, atom.args):
            kind = self.prog.base[t]
            if kind == "record":
                fields = self.prog.records[t]
                if isinstance(a, Record):
                    if len(a.items) != len(fields):
                        self.err(f"record arity in {atom.name}")
                    out += [(x, self.prog.base[ft]) for x, (_, ft) in zip(a.items, fields)]
                elif isinstance(a, Var):
                    out += [(Var(f"{a.name}__{fn}"), self.prog.base[ft]) for fn, ft in fields]
                elif isinstance(a, Wild):
                    out += [(Wild(), self.prog.base[ft]) for _, ft in fields]
                else:
                    self.err(f"unsupported record argument {show(a)}")
            else:
                if isinstance(a, Record):
                    self.err(f"record literal in scalar column of {atom.name}")
                out.append((a, kind))
        return out

    def note_type(self, var, kind):
        old = self.types.get(var)
        if old and old != kind:
            self.err(f"variable {var} used as {old} and {kind}")
        self.types[var] = kind

    # -- expression typing
    def infer(self, e, expected=None):
        if isinstance(e, Var):
            if e.name not in self.types:
                self.err(f"untyped variable {e.name}")
            k = self.types[e.name]
            if expected and expected != k:
                self.err(f"{e.name}: {k} used as {expected}")
            return k
        if isinstance(e, Num):
            k = expected or "number"
            if k == "symbol":
                self.err("number literal in symbol position")
            return k
        if isinstance(e, Str):
            if expected and expected != "symbol":
                self.err("string literal in numeric position")
            return "symbol"
        if isinstance(e, Bin):
            lk = None if isinstance(e.left, Num) else self.infer(e.left, expected)
            rk = None if isinstance(e.right, Num) else self.infer(e.right, expected or lk)
            k = lk or rk or expected or "number"
            if lk and rk and lk != rk:
                self.err(f"mixed arithmetic {show(e)}")
            if k == "symbol":
                self.err("arithmetic on symbols")
            return k
        if isinstance(e, Cast):
            target = self.prog.base.get(e.type)
            if target not in ("symbol", "unsigned", "number"):
                self.err(f"cast to {e.type}")
            src = self.infer(e.expr, None if not isinstance(e.expr, Num) else target)
            if (src == "symbol") != (target == "symbol"):
                self.err(f"lexical conversion {show(e)}")
            if expected and expected != target:
                self.err(f"{show(e)}: {target} used as {expected}")
            return target
        if isinstance(e, Call):
            if e.name == "max":
                return self.infer(Bin("+", e.args[0], e.args[1]), expected)
            if e.name in FUNCTORS:
                _, ret = self.prog.functors[e.name]
                k = self.prog.base[ret]
                if expected and expected != k:
                    self.err(f"{e.name} returns {k}, used as {expected}")
                return k
            self.err(f"unsupported call {e.name}")
        self.err(f"cannot type {show(e)}")

    def rust(self, e, kind, head=False):
        """Rust expression text of the logical (decoded) word of kind `kind`.
        Expressions (bodies and heads) see every query variable, `let`
        bindings included, by reference. Numeric code
        variables are decoded with `words.dec_*`."""
        if isinstance(e, Var):
            ref = f"(*v_{e.name})"
            var_kind = self.types[e.name]
            if var_kind == "symbol" or e.name in self.logical_lets:
                return ref
            return f"words.dec_{WORD[var_kind]}({ref})"
        if isinstance(e, Num):
            if kind == "unsigned" and e.value < 0:
                self.err("negative unsigned literal")
            return f"({e.value}{SUFFIX[kind]})"
        if isinstance(e, Str):
            return f"consts.{self.gen.intern(e.value)}"
        if isinstance(e, Bin):
            method = {"+": "wrapping_add", "-": "wrapping_sub", "*": "wrapping_mul"}[e.op]
            return f"{self.rust(e.left, kind, head)}.{method}({self.rust(e.right, kind, head)})"
        if isinstance(e, Cast):
            target = self.prog.base[e.type]
            src = target if isinstance(e.expr, Num) else self.infer(e.expr)
            inner = self.rust(e.expr, src, head)
            if src == target:
                return inner
            return f"({inner} as {RUST[target]})"
        if isinstance(e, Call) and e.name == "max":
            return f"{self.rust(e.args[0], kind, head)}.max({self.rust(e.args[1], kind, head)})"
        self.err(f"cannot emit {show(e)}")

    def code_expr(self, e, kind, head=False):
        """Code text of `e` when it needs no arithmetic (a code variable,
        casts of one, or an in-window literal); casts are the identity on
        codes up to the `i32`/`u32` view. None otherwise."""
        if isinstance(e, Var):
            if e.name in self.logical_lets:
                return None
            return f"(*v_{e.name})"
        if isinstance(e, Num):
            return f"({code_literal(e.value, kind, self.c.line)})"
        if isinstance(e, Str):
            return f"consts.{self.gen.intern(e.value)}"
        if isinstance(e, Cast):
            target = self.prog.base[e.type]
            src = target if isinstance(e.expr, Num) else self.infer(e.expr)
            inner = self.code_expr(e.expr, src, head)
            if inner is None or src == target:
                return inner
            return f"({inner} as {CODE[target]})"
        return None

    def encoded(self, e, kind, store, head=False):
        """Code text of `e`: a code copy when possible, else the decoded word
        encoded for a match (`lookup`) or a store (`intern`)."""
        text = self.code_expr(e, kind, head)
        if text is not None:
            return text
        if kind == "symbol":
            self.err(f"computed symbol {show(e)}")
        self.codec["interns" if store else "lookups"] += 1
        op = "intern" if store else "lookup"
        return f"words.{op}_{WORD[kind]}({self.rust(e, kind, head)})"

    def var_dynamic(self, name) -> bool:
        """Can this code variable hold a dynamic dictionary code? A variable
        equals every positive atom column binding it, so it is dynamic only
        when all of them are; a copy let follows its source."""
        columns = self.var_columns.get(name)
        if columns:
            return all(col in self.gen.dynamic for col in columns)
        source = self.copies.get(name)
        if source is not None:
            return any(self.var_dynamic(v) for v in vars_of(source))
        return True

    # -- main
    def lower(self) -> tuple[str, dict]:
        c = self.c
        head_rel = c.head.name
        if head_rel not in self.prog.decls:
            self.err(f"undeclared head {head_rel}")
        atoms = [x for x in c.body if isinstance(x, Atom)]
        cmps = [x for x in c.body if isinstance(x, Cmp)]
        # 1. substitute `V = literal` where V is bound by a positive atom
        positive_vars = set()
        for a in atoms:
            if not a.negated:
                for x, _ in self.flatten_args(a):
                    if isinstance(x, Var):
                        positive_vars.add(x.name)
        env, kept = {}, []
        for cmp in cmps:
            if cmp.op == "=":
                for v, lit in ((cmp.left, cmp.right), (cmp.right, cmp.left)):
                    if isinstance(v, Var) and isinstance(lit, (Num, Str)) and v.name in positive_vars and v.name not in env:
                        env[v.name] = lit
                        break
                else:
                    kept.append(cmp)
            else:
                kept.append(cmp)
        if env:
            atoms = [Atom(a.name, [subst(x, env) for x in a.args], a.negated) for a in atoms]
            kept = [Cmp(k.op, subst(k.left, env), subst(k.right, env)) for k in kept]
            head = Atom(c.head.name, [subst(x, env) for x in c.head.args])
        else:
            head = c.head
        # 2. type variables from atom positions
        flat_atoms = []
        for a in atoms:
            fa = self.flatten_args(a)
            for x, k in fa:
                if isinstance(x, Var):
                    self.note_type(x.name, k)
            flat_atoms.append((a, fa))
        # 3. functor calls -> memory atoms keyed by (ea, width)
        mem: dict[tuple, dict] = {}
        valid_keys = set()

        def collect(e):
            if isinstance(e, Call) and e.name in FUNCTORS:
                if len(e.args) != 2:
                    self.err(f"{e.name} arity")
                key = (show(e.args[0]), show(e.args[1]))
                entry = mem.setdefault(key, {"ea": e.args[0], "w": e.args[1], "u": None, "s": None})
                role = FUNCTORS[e.name]
                if role == "unsigned" and entry["u"] is None:
                    entry["u"] = self.fresh("fu")
                if role == "signed" and entry["s"] is None:
                    entry["s"] = self.fresh("fs")
                return
            if isinstance(e, Bin):
                collect(e.left)
                collect(e.right)
            elif isinstance(e, (Cast,)):
                collect(e.expr)
            elif isinstance(e, Call):
                for a in e.args:
                    collect(a)
            elif isinstance(e, Record):
                for a in e.items:
                    collect(a)

        guards = []
        for cmp in kept:
            # `@functor_data_valid(ea,w) = 1` is the membership guard itself
            l, r = cmp.left, cmp.right
            if cmp.op == "=" and isinstance(l, Call) and l.name == "functor_data_valid" and r == Num(1):
                key = (show(l.args[0]), show(l.args[1]))
                valid_keys.add(key)
                mem.setdefault(key, {"ea": l.args[0], "w": l.args[1], "u": None, "s": None})
                continue
            if any(isinstance(x, Call) and x.name == "functor_data_valid" for x in (l, r)):
                self.err("functor_data_valid used other than `= 1`")
            collect(l)
            collect(r)
            guards.append(cmp)
        for x in head.args:
            collect(x)
        for key in mem:
            if key not in valid_keys:
                self.err(f"memory read {key} without functor_data_valid(...)=1 guard")
        fenv = {}
        for key, entry in mem.items():
            if entry["u"]:
                self.types[entry["u"]] = "unsigned"
            if entry["s"]:
                self.types[entry["s"]] = "number"

        def defunct(e):
            if isinstance(e, Call) and e.name in FUNCTORS:
                entry = mem[(show(e.args[0]), show(e.args[1]))]
                return Var(entry["u"] if e.name == "functor_data_unsigned" else entry["s"])
            if isinstance(e, Bin):
                return Bin(e.op, defunct(e.left), defunct(e.right))
            if isinstance(e, Cast):
                return Cast(defunct(e.expr), e.type)
            if isinstance(e, Call):
                return Call(e.name, tuple(defunct(a) for a in e.args))
            if isinstance(e, Record):
                return Record(tuple(defunct(a) for a in e.items))
            return e

        guards = [Cmp(g.op, defunct(g.left), defunct(g.right)) for g in guards]
        head = Atom(head.name, [defunct(x) for x in head.args])

        # 4. classify equalities: `let` binders vs filters (ranges were
        #    already rewritten into recursive walks by `expand_ranges`)
        binders = []   # (var, expr)
        filters = []
        for g in guards:
            if any(isinstance(x, Call) and x.name == "range" for x in (g.left, g.right)):
                self.err("range reached lowering; expand_ranges must rewrite it")
            if g.op == "=":
                for v, e in ((g.left, g.right), (g.right, g.left)):
                    if isinstance(v, Var) and v.name not in vars_of(e) and not any(b[0] == v.name for b in binders):
                        binders.append((v.name, e))
                        break
                else:
                    filters.append(g)
            else:
                filters.append(g)
        # type binders whose variables are not atom-typed
        changed = True
        pending = list(binders)
        while pending and changed:
            changed = False
            for b in list(pending):
                v, e = b
                if all(d in self.types for d in vars_of(e)):
                    k = self.infer(e, self.types.get(v))
                    if v in self.types and self.types[v] != k:
                        self.err(f"binding {v}: {self.types[v]} vs {k}")
                    self.types[v] = k
                    pending.remove(b)
                    changed = True
        if pending:
            self.err(f"cannot type bindings {[p[0] for p in pending]}")

        # 5. schedule: memory atoms become lookups after their key expressions
        items = []           # emitted body items (text)
        bound: set[str] = set()
        positives = [(a, fa) for a, fa in flat_atoms if not a.negated]
        negatives = [(a, fa) for a, fa in flat_atoms if a.negated]
        mem_atoms = list(mem.values())
        binder_vars = {b[0] for b in binders}
        remaining_binders = list(binders)
        remaining_filters = list(filters)
        filter_positions = {}
        remaining_neg = list(negatives)
        key_temps = {}
        # Variables that key a positive atom (relation or memory image): a
        # computed binding of one is a match, so it is encoded by lookup.
        keyed = {x.name for _, fa in positives for x, _ in fa if isinstance(x, Var)}
        for entry in mem_atoms:
            keyed |= {p.name for p in (entry["ea"], entry["w"]) if isinstance(p, Var)}

        def note_column(name, rel, index):
            self.var_columns.setdefault(name, []).append((rel, index))

        def arg_text(x, kind, positive):
            if isinstance(x, Wild):
                return "_"
            if isinstance(x, Var):
                if x.name in self.logical_lets:
                    return temp(x, kind, positive)
                return f"v_{x.name}"
            if isinstance(x, (Num, Str)):
                return self.code_expr(x, kind)
            self.err(f"non-variable atom argument {show(x)} must be bound first")

        def emit_atom(name, args, negated=False):
            text = ("!" if negated else "") + f"r_{name}(" + ", ".join(args) + ")"
            items.append(text)

        def temp(x, k, positive):
            """One code `let` per distinct computed key, shared by every atom
            using it. Keys are matches: absent words look up as MISSING."""
            key = (show(x), k)
            if key not in key_temps:
                t = self.fresh("t")
                items.append(f"let v_{t}: {CODE[k]} = {self.encoded(x, k, store=False)}")
                self.value_vars.add(t)
                self.types[t] = k
                bound.add(t)
                key_temps[key] = t
            if positive:
                self.matched[key] = key_temps[key]
            return f"v_{key_temps[key]}"

        def flush():
            progress = True
            while progress:
                progress = False
                for b in list(remaining_binders):
                    v, e = b
                    if vars_of(e) <= bound:
                        remaining_binders.remove(b)
                        k = self.types[v]
                        if v in bound:
                            remaining_filters.append(Cmp("=", Var(v), e))
                        elif k == "symbol" or v in keyed or self.code_expr(e, k) is not None:
                            if self.code_expr(e, k) is not None:
                                self.copies[v] = e
                            else:
                                self.matched[(show(e), k)] = v
                            items.append(f"let v_{v}: {CODE[k]} = {self.encoded(e, k, store=False)}")
                            self.value_vars.add(v)
                            bound.add(v)
                        else:
                            items.append(f"let v_{v}: {RUST[k]} = {self.rust(e, k)}")
                            self.logical_lets.add(v)
                            self.value_vars.add(v)
                            bound.add(v)
                        progress = True
                for entry in list(mem_atoms):
                    if (vars_of(entry["ea"]) | vars_of(entry["w"])) <= bound:
                        mem_atoms.remove(entry)
                        args = []
                        for index, (part, kind) in enumerate(((entry["ea"], "unsigned"), (entry["w"], "unsigned"))):
                            if isinstance(part, (Var, Num)):
                                args.append(arg_text(part, kind, True))
                            else:
                                args.append(temp(part, kind, True))
                            note_column(args[-1][2:], "mem", index)
                        for slot, index in (("u", 2), ("s", 3)):
                            if entry[slot]:
                                bound.add(entry[slot])
                                note_column(entry[slot], "mem", index)
                        args.append(f"v_{entry['u']}" if entry["u"] else "_")
                        args.append(f"v_{entry['s']}" if entry["s"] else "_")
                        emit_atom("mem", args)
                        progress = True
                for f in list(remaining_filters):
                    if (vars_of(f.left) | vars_of(f.right)) <= bound:
                        remaining_filters.remove(f)
                        filter_positions[id(f)] = len(items)
                        items.append(self.filter_text(f))
                        progress = True
                for n in list(remaining_neg):
                    a, fa = n
                    if all(not isinstance(x, Var) or x.name in bound for x, _ in fa) and \
                            all(isinstance(x, (Var, Wild, Num, Str)) or vars_of(x) <= bound for x, _ in fa):
                        remaining_neg.remove(n)
                        args = []
                        for x, k in fa:
                            if isinstance(x, (Var, Wild, Num, Str)):
                                args.append(arg_text(x, k, False))
                            else:
                                args.append(temp(x, k, False))
                        emit_atom(a.name, args, negated=True)
                        progress = True

        flush()
        todo = list(positives)
        while todo:
            # Written atom order (no reordering); a binder computable before its
            # atom makes that atom a lookup, otherwise the equality is a filter.
            pick = todo[0]
            todo.remove(pick)
            a, fa = pick
            args = []
            for index, (x, k) in enumerate(fa):
                if isinstance(x, (Var, Wild, Num, Str)):
                    args.append(arg_text(x, k, True))
                else:
                    self.err(f"computed positive-atom argument {show(x)}")
                if isinstance(x, Var):
                    note_column(args[-1][2:], a.name, index)
            emit_atom(a.name, args)
            for x, _ in fa:
                if isinstance(x, Var) and x.name not in bound:
                    bound.add(x.name)
                    self.atom_vars.add(x.name)
            flush()
        if remaining_binders or remaining_filters or remaining_neg or mem_atoms:
            self.err("unschedulable body items (unbound variables)")
        # Add a necessary typed window for decoded point-in-interval tests.
        # Keep the logical comparisons: a gap in a static band has the rank
        # of its right neighbour. Only the generator knows the word domain
        # and the proven-static endpoints; CQ never parses a Rust guard.
        ranks = {}
        replaced = set()
        for _, fields in positives:
            names = {x.name for x, _ in fields if isinstance(x, Var)}
            sides = {}
            for f in filters:
                if f.op not in ("<", "<=", ">", ">="):
                    continue
                for point, endpoint, lower in ((f.left, f.right, f.op.startswith(">")),
                                               (f.right, f.left, f.op.startswith("<"))):
                    if (not isinstance(endpoint, Var) or endpoint.name not in names
                            or self.var_dynamic(endpoint.name) or not vars_of(point)
                            or vars_of(point) & names
                            or isinstance(point, Var) and not self.var_dynamic(point.name)):
                        continue
                    sides.setdefault(point, {}).setdefault(lower, []).append((endpoint.name, f))
            for point, bounds in sides.items():
                if len(bounds) != 2 or len({n for side in bounds.values() for n, _ in side}) < 2:
                    continue
                k = self.infer(point)
                if k not in WORD:
                    continue
                direct = self.code_expr(point, k)
                exact = direct is not None and all(not self.var_dynamic(v) for v in vars_of(point))
                if point not in ranks:
                    rank = ranks[point] = self.fresh("rank")
                    value = direct if exact else f"words.rank_{WORD[k]}({self.rust(point, k)})"
                    items.append(f"let v_{rank}: {CODE[k]} = {value}")
                rank = ranks[point]
                for lower in (True, False):
                    for name, f in bounds[lower]:
                        op = ">" if lower else "<"
                        if exact:
                            replaced.add(filter_positions[id(f)])
                        if not exact or "=" in f.op:
                            op += "="
                        items.append(f"where v_{rank} {op} v_{name}")
        if replaced:
            items = [item for i, item in enumerate(items) if i not in replaced]
        # 6. head
        hflat = []
        decl = self.prog.decls[head.name]
        for (n, t), a in zip(decl, head.args):
            kind = self.prog.base[t]
            if kind == "record":
                fields = self.prog.records[t]
                if isinstance(a, Record):
                    comps = list(zip(a.items, [self.prog.base[ft] for _, ft in fields]))
                elif isinstance(a, Var):
                    comps = [(Var(f"{a.name}__{fn}"), self.prog.base[ft]) for fn, ft in fields]
                else:
                    self.err("bad record head argument")
                hflat += comps
            else:
                hflat.append((a, kind))
        head_args = []
        for x, k in hflat:
            if isinstance(x, Wild):
                self.err("wildcard in head")
            for v in vars_of(x):
                if v not in bound:
                    self.err(f"head variable {v} unbound")
            self.infer(x, k)
            # Stores: copy codes; reuse a body match of the same expression;
            # otherwise intern the computed word (a possibly new dynamic code).
            text = self.code_expr(x, k, head=True)
            if text is not None:
                dynamic = any(self.var_dynamic(v) for v in vars_of(x))
                if isinstance(x, Var) and x.name not in self.value_vars:
                    text = f"*v_{x.name}"
            elif (show(x), k) in self.matched:
                t = self.matched[(show(x), k)]
                text, dynamic = f"*v_{t}", self.var_dynamic(t)
                self.codec["matched_stores"] += 1
            else:
                text, dynamic = self.encoded(x, k, store=True, head=True), True
            self.head_dynamic.append(dynamic and k != "symbol")
            head_args.append(text)
        label = f"L{c.line:04d}_{head.name}{c.tag}"
        rule = f"{label}: r_{head.name}({', '.join(head_args)}) :- {', '.join(self.prefix_order(items))};"
        info = {"label": label, "line": c.line, "head": head.name, "memory_reads": len(mem),
                "codec": dict(self.codec)}
        return rule, info

    @staticmethod
    def prefix_order(items: list[str]) -> list[str]:
        """Order the body as: positive atoms that read no computed binding
        (written order, one contiguous prefix), then computed bindings and the
        atoms keyed by them (dependency order), then guards and negations.
        `driver(delta_first)` only reorders the first contiguous positive
        prefix; CQ places guards by their free variables."""
        def defines(item):
            m = re.match(r"let v_(\w+)", item)
            return m[1] if m else None

        def uses(item):
            return set(re.findall(r"\bv_(\w+)", item)) - {defines(item)}

        atoms = {i for i, it in enumerate(items) if re.match(r"r_\w+\(", it)}
        computed = {defines(it) for it in items} - {None}
        prefix = {i for i in atoms if not uses(items[i]) & computed}
        needed = set()
        for i in reversed(range(len(items))):
            if i in atoms or defines(items[i]) in needed:
                needed |= uses(items[i])
        middle = {i for i, it in enumerate(items) if i not in prefix and (i in atoms or defines(it) in needed)}
        return ([items[i] for i in sorted(prefix)] + [items[i] for i in sorted(middle)]
                + [it for i, it in enumerate(items) if i not in prefix and i not in middle])

    def filter_text(self, f: Cmp) -> str:
        op = "==" if f.op == "=" else f.op
        lk = None if isinstance(f.left, Num) else self.infer(f.left)
        rk = None if isinstance(f.right, Num) else self.infer(f.right, lk)
        k = lk or rk or "number"
        simple = lambda x: (isinstance(x, Var) and x.name in self.atom_vars) or isinstance(x, (Num, Str))
        ordered = op in ("<", "<=", ">", ">=")
        # Code order equals word order except for same-side band pairs holding
        # a dynamic code; such column pairs compare decoded words. A window
        # literal is ordered correctly against every code, dynamic or not.
        dynamic_pair = ordered and all(isinstance(x, Var) for x in (f.left, f.right)) and \
            any(self.var_dynamic(x.name) for x in (f.left, f.right))
        if simple(f.left) and simple(f.right) and not (isinstance(f.left, (Num, Str)) and isinstance(f.right, (Num, Str))) \
                and not dynamic_pair:
            def w(x):
                if isinstance(x, Var):
                    return f"v_{x.name}"
                if isinstance(x, Num):  # relational terms take unparenthesized literals
                    return code_literal(x.value, k, self.c.line)
                return self.rust(x, k)
            left, right = f.left, f.right
            if not isinstance(left, Var):  # relational predicates take the variable first
                left, right = right, left
                op = {"<": ">", "<=": ">=", ">": "<", ">=": "<="}.get(op, op)
            return f"where {w(left)} {op} {w(right)}"
        if dynamic_pair and simple(f.left) and simple(f.right):
            self.codec["decoded_compares"] += 1
        return f"if {self.rust(f.left, k)} {op} {self.rust(f.right, k)}"


# ---------------------------------------------------------------- generator
class Generator:
    def __init__(self, prog: Program, source: Path, exclude: frozenset = frozenset()):
        self.prog, self.source = prog, source
        self.typer = Typer(prog)
        self.consts: dict[str, str] = {}
        # Backend probes only: clause lines omitted from a non-checked-in build.
        self.exclude = exclude
        # IDB columns `(relation, flattened index)` that may hold dynamic codes.
        self.dynamic: set[tuple] = set()

    def intern(self, s: str) -> str:
        name = const_name(s)
        if self.consts.get(name, s) != s:
            raise TranslateError(f"constant name collision {name}")
        self.consts[name] = s
        return name

    def expand_ranges(self):
        """Rewrite each clause with `G = range(a,b,s)` into an equality-only
        recursive walk (forgen.md §4.4, option C), so no `for` generator is
        needed (the GPU pipeline cannot type one):

            rangeL_src(A,B,S,rest..) :- <body without G>, A=a, B=b, S=s.
            rangeL_elem(A,B,S,A)     :- rangeL_src(A,B,S,..), S>0, A<B.
            rangeL_elem(A,B,S,A)     :- rangeL_src(A,B,S,..), S=0, A!=B.
            rangeL_elem(A,B,S,N)     :- rangeL_elem(A,B,S,X), S>0, N=X+S, N<B, N>X.
            head                     :- rangeL_elem(A,B,S,G), rangeL_src(A,B,S,rest..), <items on G>.

        Exactly Souffle's unsigned `runRange` (EvaluatorUtil.h:27-42) except
        that the walk stops where `x+s` would wrap past 2^64 (Souffle keeps
        going from the wrapped value)."""
        p = self.prog
        out = []
        for c in p.clauses:
            binders = [x for x in c.body if isinstance(x, Cmp) and x.op == "="
                       and any(isinstance(s, Call) and s.name == "range" for s in (x.left, x.right))]
            if not binders or c.subsumes is not None or c.line in self.exclude:
                out.append(c)
                continue
            if len(binders) != 1:
                fail(c.line, "more than one range generator")
            b = binders[0]
            g, rng = (b.left, b.right) if isinstance(b.left, Var) else (b.right, b.left)
            if not isinstance(g, Var) or not isinstance(rng, Call) or len(rng.args) != 3:
                fail(c.line, "range must be `Var = range(from, to, step)`")
            G = g.name

            def item_vars(x):
                if isinstance(x, Atom):
                    return set().union(*(vars_of(a) for a in x.args))
                return vars_of(x.left) | vars_of(x.right)

            rest_items = [x for x in c.body if x is not b]
            prefix = [x for x in rest_items if G not in item_vars(x)]
            tail = [x for x in rest_items if G in item_vars(x)]
            lowering = Lowering(self, c)
            kinds = {}
            for a in prefix:
                if isinstance(a, Atom) and not a.negated:
                    for x, k in lowering.flatten_args(a):
                        if isinstance(x, Var):
                            kinds[x.name] = k
            needed = (set().union(*(vars_of(a) for a in c.head.args)) | set().union(*(item_vars(x) for x in tail))) - {G}
            if not needed <= kinds.keys():
                fail(c.line, f"range rewrite: {sorted(needed - kinds.keys())} not bound by plain positive atoms")
            rest = sorted(needed)
            A, B, S, X, N = "RangeFrom", "RangeEnd", "RangeStep", "RangeX", "RangeNext"
            src, elem = f"range{c.line}_src", f"range{c.line}_elem"
            if src in p.decls or {A, B, S, X, N} & (needed | {G}):
                fail(c.line, "range rewrite name collision")
            p.decls[src] = [("from", "unsigned"), ("end", "unsigned"), ("step", "unsigned")] + [(v, kinds[v]) for v in rest]
            p.decls[elem] = [("from", "unsigned"), ("end", "unsigned"), ("step", "unsigned"), ("x", "unsigned")]
            key = [Var(A), Var(B), Var(S)]
            src_head = []
            binds = []
            for name, arg in zip((A, B, S), rng.args):
                if isinstance(arg, Var):
                    src_head.append(arg)
                else:
                    src_head.append(Var(name))
                    binds.append(Cmp("=", Var(name), arg))
            src_any = Atom(src, key + [Wild() for _ in rest])
            out += [
                Clause(c.line, Atom(src, src_head + [Var(v) for v in rest]), prefix + binds),
                Clause(c.line, Atom(elem, key + [Var(A)]),
                       [src_any, Cmp(">", Var(S), Num(0)), Cmp("<", Var(A), Var(B))], tag="_seed"),
                Clause(c.line, Atom(elem, key + [Var(A)]),
                       [Atom(src, key + [Wild() for _ in rest]), Cmp("=", Var(S), Num(0)), Cmp("!=", Var(A), Var(B))],
                       tag="_seed0"),
                Clause(c.line, Atom(elem, key + [Var(N)]),
                       [Atom(elem, key + [Var(X)]), Cmp(">", Var(S), Num(0)), Cmp("=", Var(N), Bin("+", Var(X), Var(S))),
                        Cmp("<", Var(N), Var(B)), Cmp(">", Var(N), Var(X))], tag="_step"),
                Clause(c.line, c.head, [Atom(elem, key + [Var(G)]), Atom(src, key + [Var(v) for v in rest])] + tail),
            ]
        p.clauses = out

    def run(self) -> tuple[str, dict]:
        p = self.prog
        for name in p.functors:
            if name not in FUNCTORS:
                raise TranslateError(f"unknown functor {name}")
        self.expand_ranges()
        heads = {}
        rules, infos, dropped = [], [], []
        for c in p.clauses:
            if c.subsumes is not None:
                dropped.append({"line": c.line, "kind": "subsumption", "head": c.head.name})
                continue
            if c.false_body:
                dropped.append({"line": c.line, "kind": "false body", "head": c.head.name})
                continue
            heads.setdefault(c.head.name, []).append(c)
        facts = {}
        for name, cs in list(heads.items()):
            if all(not c.body for c in cs):
                if name in p.inputs:
                    raise TranslateError(f"fact for input {name}")
                for c in cs:
                    vals = []
                    for (n, t), a in zip(p.decls[name], c.head.args):
                        if not isinstance(a, Num) or p.base[t] == "record":
                            raise TranslateError(f"DL:{c.line}: unsupported fact argument")
                        vals.append((a.value, p.base[t]))
                    facts.setdefault(name, []).append((c.line, vals))
                del heads[name]
            elif any(not c.body for c in cs):
                raise TranslateError(f"{name}: facts mixed with rules")
        idb = [r for r in p.decls if r in heads]
        mixed = [r for r in idb if r in p.inputs]
        # Lower to a fixpoint of the dynamic-capable columns: a head column is
        # dynamic when some clause interns into it or copies a dynamic code.
        while True:
            rules, infos, found = [], [], set()
            for c in p.clauses:
                if c.line in self.exclude:
                    continue
                if c.head.name in heads and c.body and c.subsumes is None:
                    lowering = Lowering(self, c)
                    rule, info = lowering.lower()
                    rules.append(rule)
                    infos.append(info)
                    found |= {(c.head.name, i) for i, d in enumerate(lowering.head_dynamic) if d}
            if found <= self.dynamic:
                break
            self.dynamic |= found
        for c in p.clauses:
            if c.line in self.exclude:
                dropped.append({"line": c.line, "kind": "PROBE EXCLUSION", "head": c.head.name})
        for r in mixed:
            line = p.input_line[r]
            args = [f"v_c{i}" for i in range(len(self.typer.flat(r)))]
            rules.insert(0, f"L{line:04d}_{r}_input: r_{r}({', '.join('*' + a for a in args)}) :- r_{r}_input({', '.join(args)});")
            infos.insert(0, {"label": f"L{line:04d}_{r}_input", "line": line, "head": r, "memory_reads": 0})
        for name in p.outputs + p.printsize:
            if name not in p.decls:
                raise TranslateError(f"unknown output {name}")
        for name in p.decls:
            if name not in p.inputs and name not in heads and name not in facts:
                raise TranslateError(f"relation {name} is neither input nor derived")
        returned = list(p.outputs) + [r for r in p.printsize if r not in p.outputs and r in heads]
        return self.emit(rules, infos, dropped, facts, idb, mixed, returned), {
            "source_sha256": p.sha256, "rules": infos, "dropped": dropped,
            "plans": [{"line": l, "text": t} for l, t in p.plans],
            "inputs": {r: p.inputs[r] for r in p.inputs}, "outputs": p.outputs,
            "printsize_extra": [r for r in p.printsize if r not in p.outputs],
            "mixed": mixed, "source_facts": sorted(facts),
            "codec": {
                "dynamic_columns": sorted(f"{r}.{self.typer.flat(r)[i][0]}" for r, i in self.dynamic),
                "totals": {key: sum(info.get("codec", {}).get(key, 0) for info in infos)
                           for key in ("lookups", "interns", "matched_stores", "decoded_compares")},
            },
        }

    def tuple_type(self, rel, types=RUST):
        cols = self.typer.flat(rel)
        return "(" + "".join(types[k] + ", " for _, k in cols) + ")"

    def emit(self, rules, infos, dropped, facts, idb, mixed, returned) -> str:
        p, T = self.prog, self.typer
        o = []
        w = o.append
        w("// Generated by translate.py; do not edit.")
        w(f"// ddisasm.dl sha256: {p.sha256}")
        w(f"// {len(rules)} rules ({len(infos) - len(mixed)} source clauses + {len(mixed)} input seeds), "
          f"{len(p.inputs)} inputs, {len(idb)} IDBs, {len(p.outputs)} outputs; dropped: "
          + ", ".join(f"DL:{d['line']} {d['kind']}" for d in dropped))
        w("// .plan directives recorded, not translated: " + "; ".join(f"DL:{l} {t}" for l, t in p.plans))
        w("use std::io::Write as _;")
        w("")
        # constants
        for r in returned + idb:
            T.flat(r)
        w("/// Interned identities of every string literal in the source.")
        w("#[derive(Clone, Copy, Debug)]")
        w("pub struct Consts {")
        for name in sorted(self.consts):
            w(f"    pub {name}: u32,")
        w("}")
        w("impl Consts {")
        w("    pub fn new(interner: &mut crate::Interner) -> Self {")
        w("        Self {")
        for name in sorted(self.consts):
            w(f"            {name}: interner.intern({json.dumps(self.consts[name])}),")
        w("        }")
        w("    }")
        w("}")
        w("")
        w("/// Host inputs: every `.input`, source facts, and the memory image.")
        w("#[derive(Clone, Debug, Default)]")
        w("pub struct Facts {")
        for r in p.inputs:
            w(f"    pub r_{r}: Vec<{self.tuple_type(r)}>,")
        for r in facts:
            w(f"    pub r_{r}: Vec<{self.tuple_type(r)}>,")
        w("    /// `(ea, width, unsigned, signed)` for every valid read (DL:356-358).")
        w("    pub r_mem: Vec<(u64, u64, u64, i64)>,")
        w("}")
        w("")
        w("/// Source facts (DL clauses without body).")
        w("pub fn source_facts(facts: &mut Facts) {")
        for r, rows in facts.items():
            for line, vals in rows:
                tup = "(" + "".join(f"{v}{SUFFIX.get(k, '')}, " for v, k in vals) + ")"
                w(f"    facts.r_{r}.push({tup}); // DL:{line}")
        w("}")
        w("")
        # loader
        w("/// Read every `.input` file (Souffle TSV) from `dir`.")
        w("pub fn load_inputs(dir: &std::path::Path, interner: &mut crate::Interner, facts: &mut Facts) -> crate::Result<()> {")
        for r, fname in p.inputs.items():
            w(f"    facts.r_{r} = crate::read_facts(&dir.join({json.dumps(fname)}), {len(p.decls[r])}, |row| Ok({self.parse_expr(r)}), interner)?;")
        w("    Ok(())")
        w("}")
        # codec boundary
        coded_inputs = list(p.inputs) + list(facts)
        w("/// Inputs as stored word codes (`cq_word`): `u32` unsigned, `i32` number.")
        w("#[derive(Clone, Debug, Default)]")
        w("pub struct Coded {")
        for r in coded_inputs:
            w(f"    pub r_{r}: Vec<{self.tuple_type(r, CODE)}>,")
        w("    pub r_mem: Vec<(u32, u32, u32, i32)>,")
        w("}")
        w("")
        w("/// Every distinct numeric input word (the static dictionary domain), sorted.")
        w("pub fn input_words(facts: &Facts) -> Vec<u64> {")
        w("    ::fact_ingest::set([")
        for r in coded_inputs:
            adds = self.row_words(self.kinds(r))
            if adds:
                w(f"        ::fact_ingest::words(&facts.r_{r}, |r, words: &mut Vec<u64>| {{ let mut add = |word| words.push(word); {adds} }}),")
        w(f"        ::fact_ingest::words(&facts.r_mem, |r, words: &mut Vec<u64>| {{ let mut add = |word| words.push(word); {self.row_words(MEM_KINDS)} }}),")
        w("    ])")
        w("}")
        w("")
        w("/// Encode loaded inputs; `words` must hold every `input_words` word.")
        w("pub fn encode(facts: Facts, words: &::cq_word::Dictionary) -> Coded {")
        w("    Coded {")
        for r in coded_inputs:
            w(f"        r_{r}: ::fact_ingest::map(facts.r_{r}, |r| {self.row_codes(self.kinds(r))}),")
        w(f"        r_mem: ::fact_ingest::map(facts.r_mem, |r| {self.row_codes(MEM_KINDS)}),")
        w("    }")
        w("}")
        w("")
        # results
        w("/// Every `.output` plus `.printsize`-only derived relations, flattened, as word codes.")
        w("#[derive(Clone, Debug, Default)]")
        w("pub struct Results {")
        for r in returned:
            w(f"    pub r_{r}: Vec<{self.tuple_type(r, CODE)}>,")
        w("}")
        w("")
        w(f"pub const OUTPUTS: [&str; {len(p.outputs)}] = [{', '.join(json.dumps(r) for r in p.outputs)}];")
        w(f"pub const RETURNED: [&str; {len(returned)}] = [{', '.join(json.dumps(r) for r in returned)}];")
        w("")
        w("impl Results {")
        w("    pub fn counts(&self) -> Vec<(&'static str, usize)> {")
        w("        vec![" + ", ".join(f"({json.dumps(r)}, self.r_{r}.len())" for r in returned) + "]")
        w("    }")
        w("    /// Write each `.output` as Souffle TSV (`NAME.csv`) into `dir`, decoding words.")
        w("    pub fn write(&self, dir: &std::path::Path, interner: &crate::Interner, words: &::cq_word::Dictionary) -> crate::Result<()> {")
        for r in p.outputs:
            w(f"        crate::write_rows(&dir.join(\"{r}.csv\"), &self.r_{r}, |out, row| {self.write_expr(r)})?;")
        w("        Ok(())")
        w("    }")
        w("}")
        w("")
        # engine
        w("/// Instantiate the full program with the selected compiler pipeline.")
        w("#[macro_export]")
        w("macro_rules! ddisasm_full_engine {")
        w("    ($name:ident, $words:ty, pipeline { $($pipeline:tt)* }) => {")
        w("#[allow(non_snake_case, unused_variables, clippy::all)]")
        w("pub fn $name(facts: $crate::Coded, consts: $crate::Consts, words: $words) -> $crate::Results {")
        w(f"    let ({', '.join('r_' + r for r in returned)},) = ::cq_datalog::datalog! {{")
        w("        pipeline { $($pipeline)* }")
        w("        struct DdisasmFull;")
        for r in p.inputs:
            src = f"r_{r}_input" if r in mixed else f"r_{r}"
            w(f"        relation {src}({self.cols(r)}) = (facts.r_{r});")
        for r in facts:
            w(f"        relation r_{r}({self.cols(r)}) = (facts.r_{r});")
        w("        relation r_mem(ea: u32, width: u32, unsigned: u32, signed: i32) = (facts.r_mem);")
        for r in idb:
            w(f"        relation r_{r}({self.cols(r)});")
        w(f"        output {', '.join('r_' + r for r in returned)};")
        for rule in rules:
            w("        " + rule.replace("consts.", "consts."))
        w("    };")
        w("    $crate::Results {")
        for r in returned:
            w(f"        r_{r}: r_{r}.collect(),")
        w("    }")
        w("}")
        w("    };")
        w("}")
        return "\n".join(o) + "\n"

    def cols(self, rel):
        return ", ".join(f"c{i}: {CODE[k]}" for i, (_, k) in enumerate(self.typer.flat(rel)))

    def kinds(self, rel):
        return [k for _, k in self.typer.flat(rel)]

    @staticmethod
    def row_words(kinds):
        return " ".join(f"add(r.{j}{' as u64' if k == 'number' else ''});"
                        for j, k in enumerate(kinds) if k != "symbol")

    @staticmethod
    def row_codes(kinds):
        parts = [f"r.{j}" if k == "symbol" else f"crate::code_{WORD[k]}(words, r.{j})" for j, k in enumerate(kinds)]
        return "(" + "".join(x + ", " for x in parts) + ")"

    def parse_expr(self, rel):
        parts = []
        for i, (n, t) in enumerate(self.prog.decls[rel]):
            k = self.prog.base[t]
            if k == "record":
                parts.append(f"row.record({i})?.0")
                parts.append(f"row.record({i})?.1")
            else:
                parts.append({"symbol": f"row.symbol({i})?", "unsigned": f"row.unsigned({i})?", "number": f"row.number({i})?"}[k])
        return "(" + "".join(x + ", " for x in parts) + ")"

    def write_expr(self, rel):
        fmt, args, j = [], [], 0
        for n, t in self.prog.decls[rel]:
            k = self.prog.base[t]
            if k == "record":
                fmt.append("[{}, {}]")
                args += [f"interner.name(row.{j})", f"words.dec_n(row.{j + 1})"]
                j += 2
            else:
                fmt.append("{}")
                args.append({"symbol": f"interner.name(row.{j})", "unsigned": f"words.dec_u(row.{j})",
                             "number": f"words.dec_n(row.{j})"}[k])
                j += 1
        sep = "\\t"
        return f"writeln!(out, \"{sep.join(fmt)}\", {', '.join(args)})"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", type=Path, default=DEFAULT_SOURCE)
    ap.add_argument("--output", type=Path, default=HERE / "src/generated.rs")
    ap.add_argument("--exclude-line", type=int, action="append", default=[],
                    help="backend probe only: omit the clause starting at this DL line")
    args = ap.parse_args()
    try:
        prog = parse_program(args.source)
        gen = Generator(prog, args.source, frozenset(args.exclude_line))
        code, schema = gen.run()
    except TranslateError as e:
        sys.exit(f"translate.py: {e}")
    args.output.write_text(code)
    args.output.with_suffix(".schema.json").write_text(json.dumps(schema, indent=2, sort_keys=True) + "\n")
    print(f"wrote {args.output}: {len(schema['rules'])} rules, {len(prog.inputs)} inputs, {len(prog.outputs)} outputs")


if __name__ == "__main__":
    main()
