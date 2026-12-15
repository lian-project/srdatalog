"""Static host strata: ordered vector joins around the recursive Datalog core.

The fact loader already produces distinct sorted tuples. Reuse those rows for
prefix probes instead of building a hash table of singleton vectors per use.
Only a non-prefix access needs a secondary order. No functional-dependency
assumption: every row with a matching key participates, including when two
instruction kinds happen to use the same instruction id.
"""
from collections import defaultdict
from dataclasses import replace

from lower import UNUSED, atoms, variables
from source import Atom, Expr, Rule


def factor_handlers(p, rules, device):
    """Project before expanding a handler to every concrete subtype.

    Caught types depend on (block, declared type), not every instruction in
    the block. Shadowing depends on the intersection for a pair of declared
    types, not on the number of instructions covered by both handlers.
    """
    def define(name, fields, body):
        p.types[name] = ('symbol',) * len(fields)
        head = Atom(name, fields)
        rules.append(Rule(head, tuple(body), r.line))
        return head

    # Keep the compact factors on the host. Expand only in the same device
    # invocation as their anti-joins, outside the positive recursive stratum.
    targets = {'basic.ExceptionHandler_TypeIsCaught', 'basic.ExceptionHandler_Impossible'}
    if targets & p.outputs.keys():
        return
    for r in tuple(rules):
        if r.head.name == 'basic.ExceptionHandler_TypeIsCaught':
            child, block = r.head.args
            subtype, concrete = r.body[-2:]
            parent = subtype.args[1]
            catches = define('blockCatch', (block, parent), r.body[:-2])
            types = define('concreteSubtype', (parent, child), (subtype, concrete))
            device.append(replace(r, body=(catches, types)))
        elif r.head.name == 'basic.ExceptionHandler_Impossible':
            child, later, insn = r.head.args
            sub1, sub2, concrete = r.body[-3:]
            pair = (sub1.args[1], sub2.args[1])
            sites = define('overlap', (*pair, later, insn), r.body[:-3])
            used = define('overlapPair', pair, (sites,))
            common = define('overlapType', (*pair, child), (used, sub1, sub2, concrete))
            device.append(replace(r, body=(sites, common)))
    rules[:] = [r for r in rules if r.head.name not in targets]


def remove_invocation_membership(p, stages):
    # isMethodInvocation(i) :- _ActualParam(_, i, _). Every remaining
    # consumer has a positive ActualParam witness at the same invocation.
    name = 'isMethodInvocation'
    if name in p.outputs or name in p.inputs:
        return
    uses = []
    proven = False
    for stage in stages:
        for i, r in enumerate(stage):
            if r.head.name == name:
                proven |= r.body == (Atom('_ActualParam', (UNUSED, *r.head.args, UNUSED)),)
            for a in atoms(r):
                if a.name != name:
                    continue
                if a.neg or a.args[0] == UNUSED or not any(
                        b.name == '_ActualParam' and not b.neg and b.args[1] == a.args[0] for b in atoms(r)):
                    return
                uses.append((stage, i, a))
    if proven:
        for stage, i, a in uses:
            stage[i] = replace(stage[i], body=tuple(x for x in stage[i].body if x != a))
        for stage in stages:
            stage[:] = [r for r in stage if r.head.name != name]


def variable_demand(p, stages):
    if 'isVar' in p.outputs:
        return ()
    keys = dict.fromkeys(a.args[0] for stage in stages for r in stage
                         for a in atoms(r) if a.name == 'isVar')
    return tuple(keys) if all(x.op == 'str' for x in keys) else ()


def split(rules):
    """Peel sources, then sinks. Keep all cycles and paths between cycles together."""
    deps = {r.head.name: set() for r in rules}
    for r in rules:
        deps[r.head.name].update(a.name for a in atoms(r) if a.name in deps)

    def peel(edges):
        left, order = set(edges), []
        while ready := sorted(n for n in left if left.isdisjoint(edges[n])):
            order.extend(ready)
            left.difference_update(ready)
        return order, left

    first, rest = peel(deps)
    last, core = peel({n: {m for m in rest if n in deps[m]} for n in rest})
    return first, [r for r in rules if r.head.name in core], last[::-1]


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
        if r.head.name == 'isVar' and gen.variable_demand:
            literals = ','.join(gen.expr(x) for x in gen.variable_demand)
            body.append(f'if [{literals}].contains(&{gen.expr(r.head.args[0], True)}) {{')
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
