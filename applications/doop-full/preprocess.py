"""Static host strata: ordered vector joins around the recursive Datalog core.

The fact loader already produces distinct sorted tuples. Reuse those rows for
prefix probes instead of building a hash table of singleton vectors per use.
Only a non-prefix access needs a secondary order. No functional-dependency
assumption: every row with a matching key participates, including when two
instruction kinds happen to use the same instruction id.
"""
from collections import defaultdict

from lower import UNUSED, atoms, variables
from source import Atom, Expr


def dag_order(rules):
    """Order an acyclic stage for one host pass; leave recursive stages intact."""
    deps = {r.head.name: set() for r in rules}
    for r in rules:
        deps[r.head.name].update(a.name for a in atoms(r) if a.name in deps)

    left, order = set(deps), []
    while ready := sorted(n for n in left if left.isdisjoint(deps[n])):
        order.extend(ready)
        left.difference_update(ready)
    return None if left else order


def emit(gen, rules, order, ident, tup, unordered):
    definitions = defaultdict(list)
    for r in rules:
        definitions[r.head.name].append(r)
    indexes = {}
    lines = ['{']

    def access(a, columns):
        rows = f'data.{ident(a.name)}'
        if columns != tuple(range(len(columns))):
            key = (a.name, columns)
            if key not in indexes:
                index = f'order_{len(indexes)}'
                fields = tup(f'x.{j}' for j in columns)
                lines.append(f'let mut {index} = {rows}.clone();')
                lines.append(f'{index}.par_sort_unstable_by_key(|x| {fields});')
                indexes[key] = index
            rows = indexes[key]
        if not columns:
            return f'&{rows}'
        if columns == tuple(range(len(columns))) and a.name in unordered:
            lines.append(f'{rows}.par_sort_unstable();')
            unordered.remove(a.name)
        key = tup(gen.expr(a.args[j], True) for j in columns)
        fields = tup(f'x.{j}' for j in columns)
        return f'equal_range(&{rows}, {key}, |x| {fields})'

    def project(r):
        bound = set()
        body = []
        # Ground tests and anti-joins are predicates, not additional witnesses.
        positive = [a for a in atoms(r) if not a.neg]
        positive.sort(key=lambda a: bool(list(variables(a))))
        # Preserve first-sight semantics: never call cat or a context
        # dictionary from parallel probes. Plain joins have no side effects.
        pure = all(isinstance(x, Atom) and all(v.op in ('var', 'str', 'num') for v in x.args)
                   for x in (r.head, *r.body))
        scan = None
        for i, a in enumerate(positive + [a for a in atoms(r) if a.neg]):
            keys = tuple(j for j, v in enumerate(a.args)
                         if v != UNUSED and (v.op != 'var' or v in bound))
            rows = access(a, keys)
            if all(v in bound for v in variables(a)):
                body.append(f'if {"" if a.neg else "!"}({rows}).is_empty() {{')
                continue
            if a.neg:
                raise ValueError(f'unbound negative column at {r.line}')
            if pure and scan is None and i + 1 < len(positive):
                scan = len(body)
                body.append(f'probe_chunks({rows}, rows, |chunk, rows| {{')
                rows = 'chunk'
            body.append(f'for row{i} in {rows} {{')
            for j, v in enumerate(a.args):
                if v == UNUSED or j in keys:
                    continue
                if v in bound:
                    body.append(f'if {gen.expr(v, True)} == row{i}.{j} {{')
                else:
                    body.append(f'let {gen.expr(v)} = &row{i}.{j};')
                    bound.add(v)
        for x in r.body:
            if isinstance(x, Expr):
                body.append(f'if {gen.expr(x)} {{')
        row = tup(gen.expr(v, True) for v in r.head.args)
        closing = ''.join('});' if j == scan else '}' for j in reversed(range(len(body)))
                          if body[j].endswith('{'))
        body.append(f'rows.push({row});' + closing)
        return body

    for name in order:
        # Emit secondary orders outside all loops, but after their producers.
        work = [line for r in definitions[name] for line in project(r)]
        output = 'data.' + ident(name)
        lines.append(f'{{ let rows = &mut {output};')
        lines.extend(work)
        lines.append('rows.par_sort_unstable(); rows.dedup(); }')
    return lines + ['}']
