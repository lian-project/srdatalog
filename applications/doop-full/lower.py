"""Lower component-expanded Soufflé rules to scalar, set-valued stages."""
from collections import defaultdict
from dataclasses import dataclass, replace

from source import Aggregate, Atom, Expr, Rule

MAIN = 'mainAnalysis.'
CONFIG = MAIN + 'configuration.'
CTX, HEAP = CONFIG + 'Context', CONFIG + 'HContext'
VPT = MAIN + 'VarPointsTo'
UNUSED = Expr('var', value='_')
UNIT = Expr('num', value='0')


def var(name):
    return Expr('var', value=name)


def atoms(rule):
    return [x for x in rule.body if isinstance(x, Atom)]


def value_domain(p, rules):
    """Find the equality-connected columns of Value_Type.value after flattening.

    Context components are included only where the policy copies or joins
    them to heap values. Anonymous columns never imply an equality.
    """
    edges = defaultdict(set)
    for r in rules:
        seen = {}
        for a in (r.head, *atoms(r)):
            for j, v in enumerate(a.args):
                if v.op == 'var' and v != UNUSED:
                    slot = a.name, j
                    other = seen.setdefault(v, slot)
                    edges[slot].add(other)
                    edges[other].add(slot)
    slots = set()
    work = [(MAIN + 'Value_Type', 0)]
    while work:
        slot = work.pop()
        if slot not in slots:
            slots.add(slot)
            work.extend(edges[slot] - slots)
    columns = {}
    for n, j in slots:
        if p.types[n][j] != 'symbol':
            raise ValueError(f'non-symbol heap column {n}.{j}')
        columns.setdefault(n, set()).add(j)
    for r in rules:
        values = {a.args[j] for a in (r.head, *atoms(r)) for j in columns.get(a.name, ())}
        if any(x.op not in ('var', 'str') for x in values) or any(
                v in values for x in r.body if isinstance(x, Expr) for v in variables(x)):
            raise ValueError(f'heap domain requires equality-only rules at {r.line}')
    return columns


def subst(x, mapping):
    if isinstance(x, Expr) and x.op == 'var':
        return mapping.get(x, x)
    return replace(x, args=tuple(subst(y, mapping) for y in x.args))


def variables(x):
    if isinstance(x, Expr) and x.op == 'var' and x != UNUSED:
        yield x
    for y in x.args:
        yield from variables(y)


@dataclass(frozen=True)
class Fold:
    name: str
    source: str
    keys: tuple[int, ...]
    value: int | None


def reductions(p):
    """Aggregate exactly once over a completed set, not over join witnesses.

    Each of the live CI/standard CS folds has one input atom. Only lower
    groups witnessed by that same atom in the enclosing conjunction.
    """
    folds = {}
    rules = []
    for rule in p.rules:
        body = []
        for item in rule.body:
            if not isinstance(item, Aggregate):
                body.append(item)
                continue
            if item.op not in ('count', 'min') or not isinstance(item.body[0], Atom):
                raise ValueError(f'unsupported fold at {rule.line}: {item}')
            src, *rest = item.body
            if src.neg or any(not isinstance(x, Expr) or x.op != '=' or x.args[0] != x.args[1] for x in rest):
                raise ValueError(f'nontrivial aggregate filter at {rule.line}')
            outer = {v for x in [rule.head, *atoms(rule)] for v in variables(x)}
            keys = tuple(i for i, a in enumerate(src.args) if a in outer)
            if (any(a.op != 'var' for a in src.args) or len(set(src.args)) != len(src.args)
                    or not any(a.name == src.name and not a.neg and all(a.args[i] == src.args[i] for i in keys)
                               for a in atoms(rule))):
                raise ValueError(f'unsupported group domain at {rule.line}')
            arg = item.arg
            ordinal = arg is not None and arg.op == 'ord'
            value = None if item.op == 'count' else src.args.index(arg.args[0] if ordinal else arg)
            types = p.types[src.name]
            name = f'fold{rule.line}'
            folds[name] = Fold(name, src.name, keys, value)
            p.types[name] = tuple(types[i] for i in keys) + (types[value] if value is not None else 'number',)
            args = tuple(src.args[i] for i in keys)
            body.append(Atom(name, args + (item.target,)))
            if ordinal:
                # min(ord(symbol)) carries the winning symbol itself. Its only
                # subsequent use in these programs is ord(candidate) = minimum.
                k = rule.head.args.index(item.target)
                ts = list(p.types[rule.head.name])
                ts[k] = 'symbol'
                p.types[rule.head.name] = tuple(ts)
            witness = Atom(src.name, tuple(a if i in keys else UNUSED for i, a in enumerate(src.args)))
            if witness in body:
                body.remove(witness)
        rules.append(replace(rule, body=tuple(body)))
    p.rules[:] = rules
    return folds


def normalize(rule):
    # Unify constants before planning; ord equalities become equijoins, not
    # Cartesian products followed by filters. See the symbol fold above.
    alias, body = {}, []
    for x in rule.body:
        if isinstance(x, Expr) and x.op == '=':
            a, b = x.args
            if a.op == 'ord' and b.op == 'var':
                a = a.args[0]
            if a.op == 'var' and b.op in ('str', 'num', 'var') and a not in alias:
                alias[a] = b
                continue
        body.append(x)
    for k in alias:
        seen = set()
        while alias[k] in alias and alias[k] != k:
            if alias[k] in seen:
                raise ValueError(f'cyclic binding at {rule.line}')
            seen.add(alias[k])
            alias[k] = alias[alias[k]]
    return Rule(subst(rule.head, alias), tuple(subst(x, alias) for x in body), rule.line)


def encode_contexts(p):
    """Use stable u32 IDs on all internal edges; unpack only at policy sites.

    A body pattern may project fields but must not test them. Reject a
    policy that would need an extra equality or join on a decoded field.
    """
    packed = {}
    for ty, tag in ((CTX, 'caller'), (HEAP, 'heap')):
        if len(p.records.get(ty, ())) > 1:
            fields = p.records.pop(ty)
            if set(fields) != {'symbol'}:
                raise ValueError('expected a vector of context symbols')
            packed[ty] = (tag, len(fields))
    for i, r in enumerate(p.rules):
        reads, projections = {}, {}
        body = []
        for a in r.body:
            if not isinstance(a, Atom):
                body.append(a)
                continue
            args = []
            for ty, arg in zip(p.types[a.name], a.args, strict=True):
                if ty in packed and arg.op == 'record':
                    if a.neg or len(arg.args) != packed[ty][1]:
                        raise ValueError(f'unsupported context test at {r.line}')
                    handle = var(f'context_read{len(reads)}')
                    reads[ty, arg] = handle
                    for k, field in enumerate(arg.args):
                        if field == UNUSED:
                            continue
                        if field.op != 'var' or field in projections:
                            raise ValueError(f'context pattern joins fields at {r.line}')
                        projections[field] = Expr('project', (handle,), f'{packed[ty][0]}_{k}')
                    args.append(handle)
                else:
                    args.append(arg)
            body.append(replace(a, args=tuple(args)))
        if any(v in projections for x in body for v in variables(x)):
            raise ValueError(f'context field escapes projection at {r.line}')
        args = []
        for ty, x in zip(p.types[r.head.name], r.head.args, strict=True):
            if ty in packed and x.op == 'record':
                x = reads.get((ty, x), Expr('intern', x.args, packed[ty][0]))
            args.append(subst(x, projections))
        p.rules[i] = Rule(Atom(r.head.name, tuple(args)), tuple(body), r.line)
    return packed


def flatten(p, compact):
    """Keep record component positions, even for repeated variables and `_`.

    A scalar context alias can disappear only if every producer either
    copies a proven singleton or supplies its exact seed. This is an
    inductive proof on rule applications, not a sample-based inference.
    """
    constants = {}
    for kind in (CTX, HEAP):
        if not compact or kind in p.records:
            continue
        literals = set()
        safe = True
        for r in p.rules:
            bound = {v for a in atoms(r) if not a.neg for t, v in zip(p.types[a.name], a.args, strict=True) if t == kind}
            for t, v in zip(p.types[r.head.name], r.head.args, strict=True):
                if t != kind:
                    continue
                if v.op == 'str':
                    literals.add(v)
                elif v not in bound:
                    safe = False
        if safe and len(literals) == 1:
            constants[kind] = next(iter(literals))
    shapes = {t: p.records.get(t, ('symbol',)) for t in (CTX, HEAP)}
    shapes.update({k: () for k in constants})
    original = p.types.copy()
    for name, ts in original.items():
        p.types[name] = tuple(f for t in ts for f in shapes.get(t, (t,))) or ('number',)

    def expand(a):
        flat = []
        for ty, v in zip(original[a.name], a.args, strict=True):
            if ty in constants:
                if v.op != 'var' and v != constants[ty]:
                    raise ValueError(f'conflicting singleton in {a}')
            elif ty not in p.records:
                flat.append(v)
            elif v.op == 'record':
                if len(v.args) != len(shapes[ty]):
                    raise ValueError(f'bad record arity in {a}')
                flat.extend(v.args)
            elif v.op == 'var':
                flat.extend(UNUSED if v == UNUSED else var(f'{v.value}#{i}') for i in range(len(shapes[ty])))
            else:
                raise ValueError(f'unsupported record in {a}')
        return replace(a, args=tuple(flat) or (UNIT,))

    for i, rule in enumerate(p.rules):
        p.rules[i] = Rule(expand(rule.head), tuple(expand(a) if isinstance(a, Atom) else a for a in rule.body), rule.line)
    return constants, original


def inline(rules, name):
    """Unfold one nonrecursive, positive auxiliary, freshening locals."""
    definitions = [r for r in rules if r.head.name == name]
    if not definitions:
        raise ValueError(f'missing definition: {name}')
    for rule in rules:
        if rule.head.name == name:
            continue
        uses = [a for a in atoms(rule) if a.name == name]
        if not uses:
            yield rule
            continue
        if len(uses) != 1 or uses[0].neg:
            raise ValueError(f'unsupported inline site {rule.line}')
        call = uses[0]
        for definition in definitions:
            bindings = {v: var(f'inline{definition.line}_{v.value}') for x in definition.body for v in variables(x)}
            args = definition.head.args
            if len(set(args)) != len(args) or any(v.op != 'var' for v in args):
                raise ValueError(f'not a simple projection at {definition.line}')
            for k, v in zip(args, call.args, strict=True):
                if v != UNUSED:
                    bindings[k] = v
            body = tuple(subst(x, bindings) for x in definition.body)
            i = rule.body.index(call)
            yield replace(rule, body=rule.body[:i] + body + rule.body[i+1:])


def remove_field_product(p):
    # Prove by unfolding both derivations of VPT.  Joining Load x Store
    # first creates a quadratic assignment relation for every hot field.
    # The field-points-to path has the same witnesses in a different order.
    assign = MAIN + 'HeapInterproceduralAssign'
    field = MAIN + 'InstanceFieldPointsTo'
    load = MAIN + 'LoadHeapInstanceField'
    store = MAIN + 'StoreHeapInstanceField'
    if assign in p.outputs or any(a.neg or r.head.name != VPT for r in p.rules
                                  for a in atoms(r) if a.name == assign):
        return

    def unfold(outer, inner):
        call, = [a for a in atoms(outer) if a.name == inner.head.name]
        args = inner.head.args
        if (call.neg or len(set(args)) != len(args) or any(v.op != 'var' for v in args)
                or UNUSED in call.args):
            raise ValueError(f'cannot unfold at {outer.line}')
        env = {v: var('fresh_' + v.value) for x in inner.body for v in variables(x)}
        env.update(zip(args, call.args, strict=True))
        body = [x for x in outer.body if x != call] + [subst(x, env) for x in inner.body]
        # Every subgoal in these two conjunctions has a different name.
        ordered = sorted(body, key=lambda a: a.name)
        ids = {}
        for a in [outer.head, *ordered]:
            for v in variables(a):
                ids.setdefault(v, var(str(len(ids))))
        return tuple(subst(a, ids) for a in [outer.head, *ordered])

    def uses(name):
        return [r for r in p.rules if any(a.name == name for a in atoms(r))]

    direct, = uses(assign)
    through, = [r for r in uses(field) if r.head.name == VPT and r in uses(load)]
    producer, = [r for r in p.rules if r.head.name == field]
    product, = [r for r in uses(store) if r.head.name == assign]
    if unfold(direct, product) == unfold(through, producer):
        p.rules.remove(product)


def bypass_membership(p, filtered, assignment, witness, position):
    # Every assignment already requires the actual/return variable. Check
    # containment for every producer, then substitute the unfiltered VPT.
    name = MAIN + filtered
    target = MAIN + assignment
    if name in p.outputs:
        return
    definition, = [r for r in p.rules if r.head.name == name]
    points, test = definition.body
    if (points != Atom(VPT, definition.head.args) or test.neg or test.name != witness or
            test.args[position] != points.args[-1] or any(a != UNUSED for i, a in enumerate(test.args) if i != position)):
        return
    uses = []
    for i, r in enumerate(p.rules):
        for a in atoms(r):
            if a.name == name:
                if a.neg:
                    return
                edge, = [x for x in atoms(r) if x.name == target and not x.neg]
                col = edge.args.index(a.args[-1])
                if not all(any(x.name == witness and not x.neg and x.args[position] == producer.head.args[col]
                               for x in atoms(producer)) for producer in p.rules if producer.head.name == target):
                    return
                uses.append((i, a))
    for i, a in uses:
        r = p.rules[i]
        p.rules[i] = replace(r, body=tuple(replace(x, name=VPT) if x == a else x for x in r.body))
    p.rules.remove(definition)


def specialize(p):
    # Resolve only the invocation/type pairs requested by actual receivers.
    # Materializing all visible targets can fan out across the whole hierarchy.
    p.rules[:] = list(inline(p.rules, 'basic.ResolveInvocation'))
    remove_field_product(p)
    bypass_membership(p, 'OptArgVarPointsTo', 'OptArgAssign', '_ActualParam', 2)
    bypass_membership(p, 'OptRetVarPointsTo', 'OptReturnAssign', 'ReturnVar', 0)


def schedule(p, folds):
    """Partition on strict group boundaries and the points-to fixpoint."""
    deps = defaultdict(set)
    for r in p.rules:
        deps[r.head.name].update(a.name for a in atoms(r))
    for name, f in folds.items():
        deps[name].add(f.source)
    levels = defaultdict(int)
    for _ in range(len(folds) + 2):
        changed = True
        while changed:
            changed = False
            for name, inputs in deps.items():
                if name in folds:
                    continue
                level = max((levels[n] for n in inputs), default=0)
                if level > levels[name]:
                    levels[name] = level
                    changed = True
        if all(levels[n] == levels[f.source] + 1 for n, f in folds.items()):
            break
        for n, f in folds.items():
            levels[n] = levels[f.source] + 1
    else:
        raise ValueError('recursive aggregate')
    recursive = {VPT}
    while more := {n for n, ds in deps.items() if ds & recursive} - recursive:
        recursive.update(more)
    if recursive & folds.keys():
        raise ValueError('post-analysis aggregates need a separate stratum')
    last = max(levels.values()) + 1
    for n in recursive:
        levels[n] = last
    stages = [[] for _ in range(last+1)]
    for rule in p.rules:
        stages[levels[rule.head.name]].append(rule)
    return stages, levels
