"""Read the DOOP program after Soufflé has instantiated and transformed its components."""

from __future__ import annotations

import json
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True, slots=True)
class Expr:
    op: str
    args: tuple[Expr, ...] = ()
    value: str = ""


@dataclass(frozen=True, slots=True)
class Atom:
    name: str
    args: tuple[Expr, ...]
    neg: bool = False


@dataclass(frozen=True, slots=True)
class Aggregate:
    target: Expr
    op: str
    arg: Expr | None
    body: tuple[Atom | Expr, ...]


@dataclass(frozen=True, slots=True)
class Rule:
    head: Atom
    body: tuple[Atom | Expr | Aggregate, ...]
    line: int  # One-based line in --show=transformed-ast, not in the component source.


@dataclass(slots=True)
class Program:
    types: dict[str, tuple[str, ...]]
    inputs: dict[str, str]
    outputs: dict[str, str]
    rules: list[Rule]
    records: dict[str, tuple[str, ...]]


_ID = r"[A-Za-z_][A-Za-z_0-9]*"
_NAME = rf"{_ID}(?:\.{_ID})*"
_REL = rf"\+?{_NAME}"
_DECL = re.compile(rf"\.decl\s+({_REL})\(([^)]*)\)\s*(?:overridable)?")
_TYPE = re.compile(rf"\.type\s+({_NAME})\s*=\s*({_NAME}|\[[^\]]*\])")
_FIELD = re.compile(rf"[?@+]?{_ID}\s*:\s*({_NAME})")
_IO = re.compile(rf"\.(input|output)\s+({_REL})(?:\((.*)\))?")
_OPT = re.compile(r'([A-Za-z][\w-]*)\s*=\s*"')
_JSON = json.JSONDecoder()
_TOKEN = re.compile(rf'\s+|"[^"\n]*"|[?@]?{_NAME}|[0-9]+|:-|!=|<=|>=|[][().,:{{}}=!<>+*/%\-]')
_IDENT = re.compile(rf"[?@]?{_NAME}")
_PRECEDENCE = {"+": 1, "-": 1, "*": 2, "/": 2, "%": 2}
_COMPARE = {"=", "!=", "<", "<=", ">", ">="}
_FUNCTORS = {"ord", "cat", "substr", "strlen"}
_PREDICATES = {"match": "match", "not_match": "!match"}
_CONTEXTS = {"mainAnalysis.configuration.Context", "mainAnalysis.configuration.HContext"}


def _fields(text: str) -> tuple[str, ...]:
    result = []
    for field in text.split(",") if text.strip() else ():
        match = _FIELD.fullmatch(field.strip())
        if not match:
            raise ValueError(f"unsupported field: {field!r}")
        result.append(match[1])
    return tuple(result)


def _filename(kind: str, name: str, options: str) -> str:
    # The AST printer puts unescaped JSON inside quotes for params and types.
    # Consume those as JSON, not as strings or comma-separated assignments.
    pos = 0
    filename = name + (".facts" if kind == "input" else ".csv")
    defaults = {"IO": "file", "delimiter": "\t", "fact-dir": ".", "output-dir": ".",
                "name": name, "operation": kind}
    while pos < len(options):
        match = _OPT.match(options, pos)
        if not match:
            raise ValueError(f"malformed {kind} option near {options[pos:pos+30]!r}")
        key, start = match[1], match.end()
        if key in {"params", "types"}:
            _, end = _JSON.raw_decode(options, start)
        else:
            end = options.find('"', start)
            value = options[start:end]
            if key == "filename":
                filename = value
            elif key != "attributeNames" and defaults.get(key) != value:
                raise ValueError(f"unsupported {kind} option {key}={value!r}")
        if end < 0 or options[end:end+1] != '"':
            raise ValueError(f"unterminated {kind} option {key}")
        pos = end + 1
        if pos < len(options):
            if options[pos] != ",":
                raise ValueError(f"expected ',' after {kind} option {key}")
            pos += 1
            while pos < len(options) and options[pos].isspace():
                pos += 1
    return filename


class _Clause:
    """Recursive descent over one clause (including its terminating period)."""

    def __init__(self, tokens: list[str], types: dict[str, tuple[str, ...]]):
        self.tokens = tokens
        self.types = types
        self.i = 0

    def peek(self, offset: int = 0) -> str:
        i = self.i + offset
        return self.tokens[i] if i < len(self.tokens) else ""

    def pop(self) -> str:
        token = self.peek()
        if not token:
            raise ValueError("unexpected end of clause")
        self.i += 1
        return token

    def take(self, token: str) -> bool:
        if self.peek() != token:
            return False
        self.i += 1
        return True

    def expect(self, token: str) -> None:
        if not self.take(token):
            raise ValueError(f"expected {token!r}, got {self.peek()!r}")

    def name(self) -> str:
        prefix = "+" if self.take("+") else ""
        token = self.pop()
        if not _IDENT.fullmatch(token):
            raise ValueError(f"expected identifier, got {token!r}")
        return prefix + token

    def args(self, close: str) -> tuple[Expr, ...]:
        if self.take(close):
            return ()
        args = [self.expr()]
        while self.take(","):
            args.append(self.expr())
        self.expect(close)
        return tuple(args)

    def expr(self, precedence: int = 0) -> Expr:
        token = self.peek()
        if self.take("("):
            left = self.expr()
            self.expect(")")
        elif self.take("["):
            left = Expr("record", self.args("]"))
        elif token.startswith('"'):
            # Soufflé's transformed printer emits the *decoded* bytes here.
            left = Expr("str", value=self.pop()[1:-1])
        elif token.isdecimal():
            left = Expr("num", value=self.pop())
        elif self.take("-"):
            if self.peek().isdecimal():
                left = Expr("num", value="-" + self.pop())
            else:
                left = Expr("-", (self.expr(3),))
        else:
            name = self.name()
            if self.take("("):
                if name not in _FUNCTORS:
                    raise ValueError(f"unsupported functor {name!r}")
                left = Expr(name, self.args(")"))
            elif name in {"nil", "true", "false"}:
                raise ValueError(f"unsupported constant {name!r}")
            else:
                left = Expr("var", value=name)
        while _PRECEDENCE.get(self.peek(), -1) >= precedence:
            op = self.pop()
            left = Expr(op, (left, self.expr(_PRECEDENCE[op] + 1)))
        return left

    def atom(self, neg: bool = False) -> Atom:
        name = self.name()
        if name not in self.types:
            raise ValueError(f"undeclared relation {name!r}")
        self.expect("(")
        args = self.args(")")
        if len(args) != len(self.types[name]):
            raise ValueError(f"wrong arity for {name}: got {len(args)}, expected {len(self.types[name])}")
        return Atom(name, args, neg)

    def term(self, aggregates: bool) -> Atom | Expr | Aggregate:
        neg = self.take("!")
        name = self.peek()
        if name == "+":
            name += self.peek(1)
        if name in self.types and self.peek(2 if name.startswith("+") else 1) == "(":
            return self.atom(neg)
        if name in _PREDICATES and self.peek(1) == "(":
            self.pop()
            self.expect("(")
            op = _PREDICATES[name]
            if neg:
                if op.startswith("!"):
                    raise ValueError("double negation of predicate")
                op = "!" + op
            return Expr(op, self.args(")"))
        if neg:
            raise ValueError(f"cannot negate {name!r}")
        left = self.expr()
        op = self.pop()
        if op not in _COMPARE:
            raise ValueError(f"expected comparison, got {op!r}")
        if op == "=" and self.peek() in {"count", "sum", "min", "max"}:
            if not aggregates:
                raise ValueError("nested aggregate")
            agg = self.pop()
            arg = None if agg == "count" else self.expr()
            self.expect(":")
            self.expect("{")
            body = [self.term(False)]
            while self.take(","):
                body.append(self.term(False))
            self.expect("}")
            return Aggregate(left, agg, arg, tuple(body))
        return Expr(op, (left, self.expr()))

    def rule(self, line: int) -> Rule:
        head = self.atom()
        body = []
        if self.take(":-"):
            body.append(self.term(True))
            while self.take(","):
                body.append(self.term(True))
        self.expect(".")
        return Rule(head, tuple(body), line)


def parse(text: str) -> Program:
    """Parse Soufflé 2.4's transformed AST listing, preserving its relation names."""
    types, aliases, records = {}, {}, {}
    inputs, outputs, rules = {}, {}, []
    tokens = []
    start = 1
    for line, raw in enumerate(text.split("\n"), 1):
        s = raw.strip()
        if not s:
            continue
        try:
            if s.startswith(".") and not tokens:
                if match := _TYPE.fullmatch(s):
                    name, spec = match.groups()
                    if spec.startswith("["):
                        records[name] = _fields(spec[1:-1])
                    else:
                        aliases[name] = spec
                elif match := _DECL.fullmatch(s):
                    types[match[1]] = _fields(match[2])
                elif match := _IO.fullmatch(s):
                    kind, name, opts = match.groups()
                    files = inputs if kind == "input" else outputs
                    if name not in types:
                        raise ValueError(f"undeclared {kind} {name!r}")
                    filename = _filename(kind, name, opts or "")
                    if name in files and files[name] != filename:
                        raise ValueError(f"multiple {kind} filenames for {name!r}")
                    files[name] = filename
                else:
                    raise ValueError(f"unsupported directive {s[:80]!r}")
                continue
            pos = 0
            while pos < len(s):
                match = _TOKEN.match(s, pos)
                if not match:
                    raise ValueError(f"unrecognized token near {s[pos:pos+30]!r}")
                pos = match.end()
                token = match[0]
                if token.isspace():
                    continue
                if not tokens:
                    start = line
                tokens.append(token)
                if token == ".":
                    rules.append(_Clause(tokens, types).rule(start))
                    tokens.clear()
        except ValueError as exc:
            location = f"clause at line {start}" if tokens else f"line {line}"
            raise ValueError(f"transformed AST {location}: {exc}") from exc
    if tokens:
        raise ValueError(f"transformed AST line {start}: unterminated clause")

    def resolve(name: str, path: tuple[str, ...] = ()) -> str:
        if name in {"symbol", "number"} or name in records:
            return name
        if name in path or name not in aliases:
            raise ValueError(f"unknown or cyclic type: {' -> '.join((*path, name))}")
        return resolve(aliases[name], (*path, name))

    records = {name: tuple(resolve(t) for t in fields) for name, fields in records.items()}
    # Preserve the role of singleton contexts even when a configuration uses a
    # scalar symbol rather than a record; the lowering phase compresses them.
    types = {name: tuple(t if t in _CONTEXTS and resolve(t) == "symbol" else resolve(t)
                         for t in fields) for name, fields in types.items()}
    return Program(types, inputs, outputs, rules, records)


def load(path: Path) -> Program:
    """Load a .dl program via Soufflé, or read a saved .ast listing directly."""
    path = Path(path)
    if path.suffix == ".ast":
        return parse(path.read_text(encoding="utf-8"))
    process = subprocess.run(["souffle", "-w", "--show=transformed-ast", str(path.resolve())],
                             capture_output=True, text=True, encoding="utf-8")
    if process.returncode:
        raise ValueError(f"Soufflé could not transform {path}: {process.stderr.strip()}")
    return parse(process.stdout)
