"""Full DOOP GPU rewrites after the policy's record layout is known."""
from collections import Counter, defaultdict
from dataclasses import replace

from lower import CONFIG, MAIN, UNUSED, VPT, atoms, inline, subst, variables
from source import Atom, Expr, Rule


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


def _erase_request_tag(p, rules):
    # A constant createCGE bit costs a whole additional 64-bit lane for
    # 2-object+heap. Do not discard it in policies that actually branch on it.
    name = CONFIG + 'ContextRequest'
    one = Expr('num', value='1')
    if (name in p.outputs or name in p.inputs or not any(r.head.name == name for r in rules)
            or any(r.head.args[-1] != one for r in rules if r.head.name == name)
            or any(a.args[-1] not in (UNUSED, one) for r in rules for a in atoms(r) if a.name == name)):
        return

    def shorten(x):
        if isinstance(x, Atom) and x.name == name:
            return replace(x, args=x.args[:-1])
        return x

    p.types[name] = p.types[name][:-1]
    rules[:] = [Rule(shorten(r.head), tuple(map(shorten, r.body)), r.line) for r in rules]


def _fuse_response(p, rules, kind):
    """Fold Response(x, f(x)) :- Request(x) without losing request membership.

    Some consumers have no explicit request (notably finalizers). Substitute
    the *actual policy's* component permutation, never infer it from k.
    """
    request, response = (CONFIG + kind + suffix for suffix in ('Request', 'Response'))
    defs = [r for r in rules if r.head.name == response]
    if len(defs) != 1 or response in p.outputs or response in p.inputs:
        return
    rule = defs[0]
    if len(rule.body) != 1 or not isinstance(rule.body[0], Atom):
        return
    src = rule.body[0]
    if src.neg or src.name != request or len(set(src.args)) != len(src.args):
        return
    width = len(src.args)
    if (rule.head.args[:width] != src.args or any(a.op != 'var' or a == UNUSED for a in src.args)
            or not set(rule.head.args).issubset(src.args)):
        return
    rewritten = []
    for r in rules:
        if r == rule:
            continue
        calls = [a for a in atoms(r) if a.name == response]
        if not calls:
            rewritten.append(r)
            continue
        if len(calls) != 1 or calls[0].neg:
            return
        call = calls[0]
        inputs, outputs = call.args[:width], call.args[width:]
        if (UNUSED in inputs or any(v.op != 'var' or v in inputs for v in outputs)
                or len(set(outputs)) != len(outputs)):
            return
        request_atom = Atom(request, inputs)
        bindings = dict(zip(src.args, inputs, strict=True))
        aliases = {v: bindings[key] for v, key in zip(outputs, rule.head.args[width:], strict=True)
                   if v != UNUSED}
        body = [subst(x, aliases) for x in r.body if x != call]
        if request_atom not in body:
            body.insert(r.body.index(call), request_atom)
        rewritten.append(Rule(subst(r.head, aliases), tuple(body), r.line))
    rules[:] = rewritten


def _prejoin_polymorphic(p, rules, host):
    # The polymorphic invocation mask is invariant. Apply it once, not
    # downstream of every ReachableContext and VarPointsTo delta.
    consumers = {}
    for i, r in enumerate(rules):
        if r.head.name != MAIN + 'MethodHandleCallGraphEdge_Candidate':
            continue
        sites = [a for a in atoms(r) if a.name in ('_VirtualMethodInvocation', '_SpecialMethodInvocation')]
        masks = [a for a in atoms(r) if a.name == '_PolymorphicInvocation']
        if len(sites) != 1 or len(masks) != 1:
            continue
        site, mask = sites[0], masks[0]
        if site.neg or mask.neg or site.args[0] != mask.args[0]:
            continue
        # Only union sites feeding the identical continuation. Otherwise a
        # special site could satisfy a virtual-only rule (or vice versa).
        if site.args[1:3] != (UNUSED, UNUSED):
            continue
        args = (site.args[0], *site.args[3:], mask.args[1])
        projection = Atom('polySite', args)
        body = tuple(projection if x == site else x for x in r.body if x != mask)
        key = (r.head, body)
        if key not in consumers:
            consumers[key] = replace(projection, name=f'polySite{len(consumers)}')
        shared = consumers[key]
        p.types[shared.name] = ('symbol',) * len(args)
        host.append(Rule(shared, (mask, site), r.line))
        rules[i] = replace(r, body=tuple(shared if x == projection else x for x in body))
    rules[:] = list({(r.head, r.body): r for r in rules}.values())


def _reuse_finalizers(rules):
    # FinalizeContextRequest also returns the formal. Prove that projecting
    # it away gives exactly the two merge/no-merge ContextRequest producers.
    final = MAIN + 'FinalizeContextRequest'
    request = CONFIG + 'ContextRequest'
    sources = [r for r in rules if r.head.name == final]
    if not sources:
        return
    redundant = []
    for r in sources:
        formal = r.head.args[-1]
        if formal == UNUSED or sum(list(variables(x)).count(formal) for x in r.body) != 1:
            return
        key = r.head.args[:-1]
        projected = tuple(subst(x, {formal: UNUSED}) for x in r.body)
        matches = [q for q in rules if q.head == Atom(request, key) and q.body == projected]
        if not matches:
            return
        redundant.extend(matches)
    rules[:] = [r for r in rules if r not in redundant]
    for head in dict.fromkeys(r.head for r in redundant):
        rules.append(Rule(head, (Atom(final, head.args + (UNUSED,)),), redundant[0].line))
    # In the other direction each finalization now proves its own request.
    for i, r in enumerate(rules):
        implied = [Atom(request, a.args[:-1]) for a in atoms(r) if a.name == final and not a.neg]
        if implied:
            rules[i] = replace(r, body=tuple(x for x in r.body if x not in implied))


def _share_projections(p, rules, name, prefix):
    """Evaluate one rare witness join instead of probing every VPT delta per head.

    Match modulo anonymous, single-use columns only. Retain every column
    referenced by a projection or its remaining guards, including heap context.
    """
    group = [r for r in rules if tuple(a.name for a in atoms(r)[:len(prefix)]) == prefix
             and all(isinstance(x, Atom) and not x.neg for x in r.body[:len(prefix)])]
    if len(group) < 2:
        return
    width = len(prefix)
    body = list(group[0].body[:width])
    needed = set()
    for r in group:
        counts = Counter(v for x in r.body[:width] for v in variables(x))
        needed.update(v for x in (r.head, *r.body[width:]) for v in variables(x))
        for i, a in enumerate(r.body[:width]):
            args = list(body[i].args)
            for j, v in enumerate(a.args):
                if args[j] == v:
                    continue
                if args[j] == UNUSED and counts[v] == 1:
                    args[j] = v
                elif v != UNUSED or args[j].op != 'var':
                    return
            body[i] = replace(a, args=tuple(args))
    # A named column replacing '_' must never add an equality to the join.
    counts = Counter(v for x in body for v in variables(x))
    for r in group:
        for a, b in zip(r.body, body):
            if any(x != y and counts[y] != 1 for x, y in zip(a.args, b.args)):
                return
    fields = {v: ty for a in body for v, ty in zip(a.args, p.types[a.name], strict=True) if v in needed}
    p.types[name] = tuple(fields.values())
    shared = Atom(name, tuple(fields))
    rules.append(Rule(shared, tuple(body), group[0].line))
    for i, r in enumerate(rules):
        if r in group:
            rules[i] = replace(r, body=(shared, *r.body[width:]))


def fuse_flows(p, rules):
    """Run after dictionary prediction so misses and hits share the same witness."""
    _share_projections(p, rules, 'lambdaBinding', (
        MAIN + 'ReachableLambdaMetafactoryInvoke', 'DynamicMethodInvocation_DynArity',
        '_BootstrapParam', VPT, 'MethodHandleConstant_Method', 'Method_SimpleName',
        'Method_DeclaringType', 'AssignReturnValue'))
    _share_projections(p, rules, 'threadBinding', (
        '_ThisVar', MAIN + 'CallGraphEdge', VPT, MAIN + 'Value_Type', 'basic.MethodLookup', '_ThisVar'))
    # The two start0 predicates share a literal, not a variable. In a
    # connected plan the edge delta would probe VPT by context alone.
    # Publish the receiver with its context so both VPT probes bind var.
    for i, r in enumerate(rules):
        if r.head.name == 'threadBinding':
            receiver, edge, *rest = r.body
            live = {v for a in (r.head, *rest) for v in variables(a)}
            fields = {v: t for a in (receiver, edge)
                      for v, t in zip(a.args, p.types[a.name], strict=True) if v in live}
            p.types['threadStart'] = tuple(fields.values())
            start = Atom('threadStart', tuple(fields))
            rules.append(Rule(start, (receiver, edge), r.line))
            rules[i] = replace(r, body=(start, *rest))
            break
    rules[:] = list({(r.head, r.body): r for r in rules}.values())

    # Fuse single-consumer assignment projections. Leave occurrence order
    # to the per-delta planner: the two drivers need opposite lookup keys.
    for name in (MAIN + 'OptReturnAssign', MAIN + 'OptArgAssign'):
        uses = [(r.head.name, a.neg) for r in rules for a in atoms(r) if a.name == name]
        if (name not in p.inputs and name not in p.outputs and uses == [(VPT, False)]
                and sum(r.head.name == name for r in rules) == 1):
            rules[:] = list(inline(rules, name))


def split_throws(p, rules, host):
    """Bypass the instruction-level recursive table at unprotected sites.

    SameInsn_Repr requires InRange, as does binding a catch parameter. Only
    the unhandled propagation rule can observe a site outside all ranges.
    """
    thrown, escapes = MAIN + 'Instruction_Throws', MAIN + 'ThrowPointsTo'
    ranges = 'basic.ExceptionHandler_InRange'
    reprs = 'basic.ExceptionHandler_SameInsn_Repr'
    if thrown in p.outputs or thrown in p.inputs:
        return
    sources = [r for r in rules if r.head.name == thrown]
    bypass = []
    for r in rules:
        for a in atoms(r):
            if a.name != thrown:
                continue
            site = a.args[-1]
            if a.neg or site == UNUSED:
                return
            if (r.head.name == escapes and r.head.args[:-1] == a.args[:-1]
                    and r.body == (a, Atom('Instruction_Method', (site, r.head.args[-1])),
                                   Atom(ranges, (UNUSED, site), True))):
                bypass.append(r)
            elif not any(not b.neg and ((b.name == ranges and b.args[1] == site)
                                        or (b.name == reprs and b.args[0] == site)) for b in atoms(r)):
                return
    if len(bypass) != 1 or not sources:
        return
    method = Expr('var', value='dispatch_enclosing_method')
    insn = Expr('var', value='dispatch_site')
    p.types['protectedSite'] = ('symbol',)
    host.append(Rule(Atom('protectedSite', (insn,)), (Atom(ranges, (UNUSED, insn)),), bypass[0].line))
    rules.remove(bypass[0])
    for r in sources:
        site = r.head.args[-1]
        guard = Atom('protectedSite', (site,))
        rules[rules.index(r)] = replace(r, body=(*r.body, guard))
        head = Atom(escapes, (*r.head.args[:-1], method))
        body = (*r.body, Atom('Instruction_Method', (site, method)), replace(guard, neg=True))
        rules.append(Rule(head, body, r.line))


def field_union(rule, columns):
    """Match the complete two-object field projection, not a rule label."""
    if rule.head.name != VPT or len(rule.body) != 2:
        return False
    load, field = rule.body
    if not all(isinstance(a, Atom) and not a.neg for a in rule.body):
        return False
    if (load.name, field.name) != (MAIN + 'LoadHeapInstanceField', MAIN + 'InstanceFieldPointsTo'):
        return False
    if (columns.get(load.name), columns.get(field.name), columns.get(VPT)) != (
            {0, 1, 4, 5}, {0, 1, 3, 4}, {0, 1, 2, 3}):
        return False
    terms = (*load.args, *field.args[:2])
    return (len(load.args) == 6 and len(field.args) == 5 and len(set(terms)) == 8
            and all(x.op == 'var' and x != UNUSED for x in terms)
            and load.args[3:] == field.args[2:]
            and rule.head.args == (*field.args[:2], *load.args[:3]))


def specialize_device(p, rules, host):
    _erase_request_tag(p, rules)
    for kind in ('Context', 'RecordContext', 'StaticContext'):
        _fuse_response(p, rules, kind)
    record = CONFIG + 'RecordContextRequest'
    defs = [r for r in rules if r.head.name == record]
    if (len(defs) == 1 and record not in p.outputs and len(set(defs[0].head.args)) == len(defs[0].head.args)
            and all(a.op == 'var' and a != UNUSED for a in defs[0].head.args)
            and sum(a.name == record for r in rules for a in atoms(r)) == 1):
        rules[:] = list(inline(rules, record))
    _prejoin_polymorphic(p, rules, host)
    _reuse_finalizers(rules)


def predict_strings(body):
    """Seed only dictionary entries, never logical facts or reachability.

    Match keys on the rule variables, not the assigned table numbers. Missing
    predictions (e.g. a handle reached through an alias) still use demand.
    """
    names = {a.name: a for a in body if isinstance(a, Atom) and not a.neg}
    boot = MAIN + 'InvokedynamicBootCallGraphEdge'
    if boot in names and 'DynamicMethodInvocation_DynParamTypes' in names:
        return (names['DynamicMethodInvocation_DynParamTypes'], names['DynamicMethodInvocation_DynReturnType'])
    if boot in names and MAIN + 'Invokedynamic_MethodType' in names:
        site = names['Instruction_Method'].args[0]
        target = names[boot].args[-1]
        return (Atom('DynamicMethodInvocation_Bootstrap', (site, target)),
                *(a for a in body if isinstance(a, Atom) and a.name == '_FormalParam'),
                names['Instruction_Method'], names['Method_DeclaringType'])
    if MAIN + 'ReachableLambdaMetafactoryInvoke' in names and VPT in names:
        site, dyn_name, result = names[MAIN + 'ReachableLambdaMetafactoryInvoke'].args[:3]
        handle = names['MethodHandleConstant_Method'].args[0]
        receiver = names['_BootstrapParam'].args[-1]
        return (Atom(MAIN + 'LambdaMetafactoryInvoke', (site,)), names['_BootstrapParam'],
                Atom('_AssignHeapAllocation', (UNUSED, UNUSED, handle, receiver, UNUSED, UNUSED)),
                names['MethodHandleConstant_Method'], names['Method_SimpleName'], names['Method_DeclaringType'],
                Atom('DynamicMethodInvocation_DynName', (site, dyn_name)),
                Atom('DynamicMethodInvocation_DynReturnType', (site, result)), names['AssignReturnValue'])
    return ()
