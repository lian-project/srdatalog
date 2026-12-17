#!/usr/bin/env python3
"""Generate a standalone mini_linq crate from a pinned full DOOP family.

python3 translate.py /path/to/doop-flowlog context-insensitive /tmp/ci
cargo build --release --manifest-path /tmp/ci/Cargo.toml
/tmp/ci/target/release/doop-full FACTS_DIR [CSV_DIR]
Use --gpu for the points-to SCC (build with cargo oxide instead of cargo).
Optimized GPU builds parallelize acyclic host stages. Use --parallel-host
for the same preparation on CPU-only builds. RAYON_NUM_THREADS sets the width.
Use --gpu --resident-inputs to retain immutable indexes across string requests
within one analysis. Prefer the default for single-pass workloads.
The default uses generated rules. --manual-gpu selects the separate hand-tuned
benchmark; add --values16 to enable its compact field-composition kernel.
The compiler uses Soufflé for component expansion and symbol order only.
"""
import argparse
from collections import defaultdict
from dataclasses import replace
import hashlib
import json
from pathlib import Path
import re
import subprocess

import manual
import oracle
import preprocess
import source
from lower import (Atom, Expr, Rule, UNUSED, atoms, encode_contexts, flatten, normalize,
                   reductions, schedule, specialize, var, variables)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REV = '692de8242d09c40bbb79fba6e75790e33d9d7190'
GPU_PIPELINE = '''
    incremental = ::cq_datalog::passes::incremental(driver(delta_first););
    storage_rewrites = [::cq_datalog_canonical::canonical(ordered), ::cq_gpu_datalog::device_storage];
    cq = pipeline {
        physical = [::cq_gpu_sequence::capture_constants];
        structures = [::cq_gpu_datalog::bind_inputs, ::cq_gpu_sequence::bind_runs, ::cq_gpu_sequence::select_catalog];
        sequence = ::mini_linq::passes::sequence;
        decompose = [::cq_gpu_sequence::decompose, ::cq_gpu_sequence::output(reserve_previous), ::cq_gpu_sequence::roots(spread)];
        stage = ::cq_gpu_sequence::stage;
        grade = ::cq_gpu_sequence::machine_grade;
        print = ::cq_gpu_sequence::translate_arena;
    };
    terminals = [::cq_gpu_sequence::translate_arena => batch];
    round = [::cq_gpu_datalog::bind_round(binding = 5, head_cursor)];
    print = ::cq_gpu_datalog::print_rounds(share());
'''
CPU_PIPELINE = 'incremental = ::cq_datalog::passes::incremental(driver(delta_first););'


def ident(name):
    return 'r_' + name.replace('.', '__').replace('+', 'aux_')


def rust_type(t):
    return {'symbol': 'u32', 'number': 'i64'}[t]


def tup(xs):
    return '(' + ''.join(f'{x},' for x in xs) + ')'


def pieces(x):
    if x.op == 'cat':
        for a in x.args:
            yield from pieces(a)
    else:
        yield x


def stage_strings(p, rules, tune):
    """Replace recursive string construction by a monotone demand/answer loop.

    Each device fixpoint uses only previously interned answers. Emit distinct
    missing argument tuples, extend the functional tables, and repeat until
    closed. A strict edge inside the loop would invalidate monotonicity.
    """
    tables = {}
    generated, initial = [], []
    seen = set()
    predicted = set()
    heads = {r.head.name for r in rules}
    for r in rules:
        if any(a.neg and a.name in heads for a in atoms(r)):
            raise ValueError(f'negation inside string closure at {r.line}')
        args, body = [], list(r.body)
        for x in r.head.args:
            if x.op != 'cat':
                args.append(x)
                continue
            keys = tuple(dict.fromkeys(variables(x)))
            pattern = tuple(keys.index(v) if v in keys else v.value for v in pieces(x))
            if not keys:
                args.append(Expr('str', value=''.join(pattern)))
                continue
            tag = tables.setdefault(pattern, str(len(tables)))
            request, answer = 'request' + tag, 'answer' + tag
            p.types[request] = ('symbol',) * len(keys)
            p.types[answer] = p.types[request] + ('symbol',)
            query = Atom(request, keys)
            if (query, r.body) not in seen:
                if heads.isdisjoint(a.name for a in atoms(r)):
                    # These keys cannot change during recursion. Compute them
                    # on the host before upload, not via a full device restart.
                    name = 'initial' + tag
                    p.types[name] = p.types[request]
                    initial.append(Rule(Atom(name, keys), r.body, r.line))
                else:
                    if tune and tag not in predicted and (pre := manual.predict_strings(r.body)):
                        if not heads.isdisjoint(a.name for a in pre):
                            raise ValueError(f'recursive string prefetch at {r.line}')
                        name = 'initial' + tag
                        p.types[name] = p.types[request]
                        initial.append(Rule(Atom(name, keys), pre, r.line))
                        predicted.add(tag)
                    missing = Atom(answer, keys + (UNUSED,), True)
                    generated.append(Rule(query, r.body + (missing,), r.line))
                seen.add((query, r.body))
            result = var('cat_result_' + str(len(args)))
            body.append(Atom(answer, keys + (result,)))
            args.append(result)
        generated.append(Rule(Atom(r.head.name, tuple(args)), tuple(body), r.line))
    rules[:] = generated
    return tables, initial


class Generator:
    def __init__(self, p, order, literals, gpu, compact, optimize, intern=False, tune=False, values16=False,
                 advice=None, planner_source=None, parallel_host=False, resident_inputs=False):
        if tune and (advice or planner_source):
            raise ValueError('manual GPU overrides cannot be combined with checked planning')
        self.advice = advice
        self.planner_source = planner_source
        self.p, self.gpu = p, gpu
        self.device = False
        self.order = order
        if set(order) != p.inputs.keys() or len(order) != len(p.inputs):
            raise ValueError('input plan does not match expanded source')
        self.literals = dict.fromkeys(literals)
        self.folds = reductions(p)
        p.rules[:] = [normalize(r) for r in p.rules]
        self.packed = encode_contexts(p) if intern else {}
        self.constants, self.original = flatten(p, compact)
        if optimize:
            specialize(p)
        self.stages, levels = schedule(p, self.folds)
        self.tuned = gpu and optimize and tune
        self.parallel_host = optimize and (gpu or parallel_host)
        self.resident_inputs = resident_inputs
        self.variable_demand = ()
        if self.tuned:
            manual.specialize_device(p, self.stages[-1], self.stages[-2])
        self.tables, initial = stage_strings(p, self.stages[-1], self.tuned) if gpu else ({}, [])
        if self.tuned:
            manual.fuse_flows(p, self.stages[-1])
        self.stages[-2].extend(initial)
        if self.tuned:
            manual.split_throws(p, self.stages[-1], self.stages[0])
            preprocess.factor_handlers(p, self.stages[0], self.stages[-1])
            preprocess.remove_invocation_membership(p, self.stages)
            self.variable_demand = preprocess.variable_demand(p, self.stages)
        self.device_heads = {r.head.name for r in self.stages[-1]}
        self.value_columns = manual.value_domain(p, self.stages[-1]) if values16 else {}
        self.field_unions = [self.label(r, i) for i, r in enumerate(self.stages[-1])
                             if self.tuned and values16 and manual.field_union(r, self.value_columns)]
        self.initial = {r.head.name for r in initial}
        self.requests = {r.head.name for r in self.stages[-1] if r.head.name.startswith('request')}
        self.levels = levels
        self.facts = defaultdict(list)
        for stage in self.stages:
            for r in stage:
                if not r.body:
                    self.facts[r.head.name].append(r.head.args)
            stage[:] = [r for r in stage if r.body]
        self.fields = set(p.inputs) | set(p.outputs) | set(self.folds) | set(self.facts)
        self.last = {}
        for i, stage in enumerate(self.stages):
            heads = {r.head.name for r in stage}
            for r in stage:
                for a in atoms(r):
                    if a.name not in heads:
                        self.last[a.name] = i
            for f in self.folds.values():
                if levels[f.name] == i:
                    self.last[f.source] = i
        self.fields.update(self.last)
        for name in p.outputs:
            self.last[name] = len(self.stages)
        self.fields.update(self.initial | self.requests)
        self.host_parts = {}
        if self.parallel_host:
            # The string prefill consumes these projections outside the rule
            # graph, before the first device round. Keep them through stage 3.
            for name in self.initial:
                self.last[name] = len(self.stages) - 1
            for i, rules in enumerate(self.stages[:-1]):
                parts = preprocess.split(rules)
                # A DAG needs one ordered pass, not a fixpoint engine. Keep
                # recursive stages intact outside the hand-tuned benchmark.
                if self.tuned or not parts[1]:
                    self.host_parts[i] = parts
                    self.fields.update(r.head.name for r in rules)
        for idx, lit in enumerate(self.literals):
            self.literals[lit] = idx

    def lit(self, value):
        return f'lit.s{self.literals.setdefault(value, len(self.literals))}'

    def expr(self, x, raw=False):
        if x.op == 'var':
            if x == UNUSED:
                return '_'
            name = 'v_' + re.sub('[^a-zA-Z0-9_]', '_', x.value)
            return f'(*{name})' if raw else name
        if x.op == 'str':
            return self.lit(x.value)
        if x.op == 'num':
            return f'({x.value}i32)' if self.device else f'({x.value}i64)'
        if x.op == 'intern':
            parts = ','.join(self.expr(v, True) for v in x.args)
            return f'intern_{x.value}([{parts}])'
        if x.op == 'project':
            tag, field = x.value.split('_')
            return f'get_{tag}({self.expr(x.args[0], True)})[{field}]'
        if x.op == 'cat':
            return 'cat(&[' + ','.join(self.expr(v, True) for v in pieces(x)) + '])'
        a, b = x.args
        if x.op in ('+', '-'):
            method = 'wrapping_add' if x.op == '+' else 'wrapping_sub'
            return f'{self.wide(a)}.{method}({self.wide(b)})'
        if x.op == 'match' and a == Expr('str', value='.*<init>.*'):
            return f'is_constructor({self.expr(b, True)})'
        if x.op == '=' and a.op == 'substr' and a.args[1] == Expr('num', value='0') and a.args[2] == Expr('strlen', (b,)):
            return f'text({self.expr(a.args[0], True)}).starts_with(text({self.expr(b, True)}).as_ref())'
        if x.op not in ('=', '!=', '<', '<=', '>', '>='):
            raise ValueError(f'unhandled scalar: {x}')
        op = '==' if x.op == '=' else x.op
        if a.op in ('+', '-') or b.op in ('+', '-'):
            return f'{self.wide(a)} {op} {self.wide(b)}'
        return f'{self.expr(a, True)} {op} {self.expr(b, True)}'

    def wide(self, x):
        value = self.expr(x, True)
        return f'({value} as i64)' if self.device and x.op in ('num', 'var') else value

    def field(self, a, j):
        v = a.args[j]
        if self.device and j in self.value_columns.get(a.name, ()) and v.op == 'str':
            return f'(heap_{self.literals[v.value]})'
        return self.expr(v)

    def columns(self, name):
        cols = range(len(self.p.types[name]))
        # Reverse the flattened VPT row: variable and (variable, context)
        # probes now share a single order, regardless of context depth.
        # The permutation is its own inverse at the output boundary.
        return cols[::-1] if self.device and self.tuned and name == manual.VPT else cols

    def atom(self, a):
        args = ','.join(self.field(a, j) for j in self.columns(a.name))
        return ('!' if a.neg else '') + ident(a.name) + '(' + args + ')'

    @staticmethod
    def label(r, idx):
        return f'L{r.line}_{idx}_{ident(r.head.name)}'

    def gpu_pipeline(self):
        if not self.field_unions:
            return GPU_PIPELINE
        hooks = {}
        for label in self.field_unions:
            load = ident('mainAnalysis.LoadHeapInstanceField')
            field = ident('mainAnalysis.InstanceFieldPointsTo')
            hooks[f'"{label}@0"'] = f'"delta {load}", "{field}[2, 3, 4, 0, 1]"'
            hooks[f'"{label}@1"'] = f'"delta {field}", "{load}[3, 4, 5, 0, 1, 2]"'
        paths = ','.join(f'{key} => crate::field_union::compose[{args}]' for key, args in hooks.items())
        pipeline = GPU_PIPELINE.replace('head_cursor)', f'head_cursor, legacy({",".join(hooks)}))')
        return pipeline.replace('share()', f'share(), manual({paths})')

    def clause(self, r, idx):
        positive = [a for a in atoms(r) if not a.neg]
        # A ground conjunction must still have a scan after specialization.
        guard = []
        has_scan = any(any(variables(a)) for a in positive)
        for j, a in enumerate(positive):
            if any(variables(a)):
                continue
            # Ground EDB predicates are load-time flags. Only derived GPU
            # predicates need a witness, or one atom in an all-ground body.
            witness_required = self.device and (not self.tuned or a.name in self.device_heads)
            if not witness_required and (j or has_scan):
                continue
            value = a.args[0]
            witness = var(f'witness{j}')
            positive[j] = replace(a, args=(witness, *a.args[1:]))
            if value != UNUSED:
                guard.append(f'if {self.expr(witness, True)} == {self.field(a, 0)}')
        body = [self.atom(a) for a in positive] + guard
        body.extend(self.atom(a) for a in atoms(r) if a.neg)
        body.extend('if ' + self.expr(x) for x in r.body if isinstance(x, Expr))
        return f'{self.label(r, idx)}: {self.atom(r.head)} :- {", ".join(body)};'

    def answer_strings(self, prefix, sources):
        w = ['let now = Instant::now();', 'let mut added = 0usize;']
        for pattern, tag in self.tables.items():
            name = prefix + tag
            if name not in sources:
                continue
            parts = ','.join(f'key.{k}' if isinstance(k, int) else self.lit(k) for k in pattern)
            fields = [f'key.{k}' for k in range(len(self.p.types[name]))]
            row = tup(fields + [f'cat(&[{parts}])'])
            w.extend([f'added += data.r_{name}.len();',
                      f'for key in data.r_{name}.drain(..) {{ data.r_answer{tag}.push({row}); }}'])
        w.append('string_time += now.elapsed();')
        w.append(f'eprintln!("string_{prefix}_answers\\t{{added}}");')
        return w

    def stage(self, i, rules):
        heads = {r.head.name for r in rules}
        reads = {a.name for r in rules for a in atoms(r)} - heads
        w = []
        for n, f in self.folds.items():
            if self.levels[n] != i:
                continue
            key = tup(f'x.{j}' for j in f.keys)
            row = tup([*(f'k.{j}' for j in range(len(f.keys))), 'v'])
            action = (f'.and_modify(|old| *old = std::cmp::min(*old, x.{f.value})).or_insert(x.{f.value});'
                      if f.value is not None else '.and_modify(|n| *n += 1i64).or_insert(1i64);')
            w.extend(['{ let mut groups = rustc_hash::FxHashMap::default();',
                      f'for x in &data.{ident(f.source)} {{ groups.entry({key}){action} }}',
                      f'data.{ident(n)} = groups.into_iter().map(|(k,v)| {row}).collect(); }}'])
            if f.source not in reads and self.last[f.source] == i:
                w.append(f'data.{ident(f.source)} = Vec::new();')
        if i in self.host_parts:
            first, core, tail = self.host_parts[i]
            # Raw inputs are canonical. Outputs collected from a recursive
            # stage, fold or literal seed may not be in prefix-probe order.
            unordered = reads - self.p.inputs.keys()
            w.extend(preprocess.emit(self, rules, first, ident, tup, unordered))
            if core:
                w.extend(self.datalog(i, core))
                unordered.update(r.head.name for r in core)
            w.extend(preprocess.emit(self, rules, tail, ident, tup, unordered))
            for n in sorted((heads | reads) - self.p.outputs.keys()):
                if self.last.get(n, i) == i:
                    w.append(f'data.{ident(n)} = Vec::new();')
            return w
        return w + self.datalog(i, rules)

    def datalog(self, i, rules):
        last = i == len(self.stages)-1
        heads = {r.head.name for r in rules}
        reads = {a.name for r in rules for a in atoms(r)} - heads
        outputs = sorted(heads & self.fields)
        if not outputs:
            if rules:
                raise ValueError('stage has no live outputs')
            return []
        w = []
        self.device = last and self.gpu
        narrowed = set()
        value_cols = self.value_columns if self.device else {}
        refresh = []
        if self.device:
            if value_cols:
                w.append('let mut heap = HeapSymbols::default();')
                constants = {a.args[k].value for r in rules for a in (r.head, *atoms(r))
                             for k in value_cols.get(a.name, ()) if a.args[k].op == 'str'}
                for s in sorted(constants):
                    value = self.lit(s)
                    w.append(f'let heap_{self.literals[s]} = heap.encode({value});')
            # Keep the dictionary across string closure iterations. Only
            # answer tables can grow; convert immutable inputs exactly once.
            for n in sorted(reads | (heads & self.facts.keys())):
                ts = self.p.types[n]
                if 'number' not in ts and n not in value_cols:
                    continue
                narrowed.add(n)
                row = tup(f'i32::try_from(x.{k}).expect("{n}.{k}: device index exceeds i32")'
                          if ty == 'number' else f'heap.encode(x.{k})'
                          if k in value_cols.get(n, ()) else f'x.{k}' for k, ty in enumerate(ts))
                dynamic = n.startswith('answer')
                source = f'data.{ident(n)}'
                if dynamic or self.last.get(n, i) > i:
                    rows = f'{source}.iter()'
                else:
                    rows = f'std::mem::take(&mut {source}).into_iter()'
                target = refresh if dynamic else w
                target.append(f'let device_{ident(n)}: Vec<_> = {rows}.map(|x| {row}).collect();')
            if any('number' in self.p.types[n] for n in heads & self.fields):
                raise ValueError('numeric device outputs require widening')
        repeated = last and self.requests
        # Only unchanging inputs may outlive one string-closure iteration.
        # Answer tables grow and seeded heads are overwritten by publication.
        resident = set()
        if repeated and self.device and self.resident_inputs:
            resident = {n for n in reads if not n.startswith('answer')}
            for n in sorted(resident):
                source = ('device_' if n in narrowed else 'data.') + ident(n)
                w.append(f'let retained_{ident(n)} = gpu_relational_runtime::ResidentInput::new(&{source});')
        if self.device:
            w.append('let mut string_time = std::time::Duration::ZERO;')
            w.extend(self.answer_strings('initial', self.initial))
        if repeated:
            w.append('loop {')
        w.extend(refresh)
        names = [ident(n) for n in outputs]
        pattern = tup(names) if len(names) > 1 else names[0]
        w.append(f'let {pattern} = cq_datalog::datalog! {{')
        if not (self.device and self.advice):
            passes = self.gpu_pipeline() if self.device else CPU_PIPELINE
            if resident:
                labels = ','.join(json.dumps(ident(n)) for n in sorted(resident))
                passes = passes.replace('share()', f'share(), resident({labels})')
            w.append(f'pipeline {{ {passes} }}')
        source_start = len(w)
        w.append(f'struct Doop{i};')
        seeds = []
        for n in sorted(heads | reads):
            name = ident(n)
            schema = [f'c{j}: {"u16" if j in value_cols.get(n, ()) else rust_type(t)}'
                      for j, t in enumerate(self.p.types[n])]
            if self.device:
                schema = [col.replace('i64', 'i32') for col in schema]
            if n in heads:
                cols = ','.join(schema[j] for j in self.columns(n))
                w.append(f'relation {name}({cols});')
                if n not in self.facts:
                    continue
                args = ','.join(f'v{j}' for j in range(len(self.p.types[n])))
                physical = ','.join(f'v{j}' for j in self.columns(n))
                seeds.append(f'{name}({physical}) :- seed_{name}({args});')
                name = 'seed_' + name
            cols = ','.join(schema)
            access = f'data.{ident(n)}'
            if n in resident:
                access = '&retained_' + ident(n)
            elif n in narrowed:
                access = '&device_' + ident(n)
            elif repeated or (n not in heads and (i in self.host_parts or self.last[n] > i)):
                access = '&' + access
            else:
                access = f'std::mem::take(&mut {access})'
            w.append(f'relation {name}({cols}) = ({access});')
        w.append('output ' + ','.join(names) + ';')
        w.extend(seeds)
        w.extend(self.clause(rule, idx) for idx, rule in enumerate(rules))
        if self.device and (self.advice or self.planner_source):
            program = '\n'.join(w[source_start:]) + '\n'
            if self.planner_source:
                self.planner_source.write_text(program)
            if self.advice:
                checked = subprocess.run(
                    ['cargo', 'run', '--quiet', '--release', '--manifest-path', HERE / 'planner/Cargo.toml',
                     '--', *self.advice], input=program, text=True, stdout=subprocess.PIPE, check=True)
                w.insert(source_start, checked.stdout)
        w.append('};')
        for n in outputs:
            rows = ident(n)
            columns = self.columns(n)
            if n in value_cols or columns.step < 0:
                row = tup(f'heap.decode(x.{j})' if k in value_cols.get(n, ()) else f'x.{j}'
                          for k, j in enumerate(columns))
                rows += f'.map(|x| {row})'
            w.append(f'data.{ident(n)} = {rows}.collect();')
        if repeated:
            w.extend(self.answer_strings('request', self.requests))
            w.append('if added == 0 { break; }')
            w.extend(f'data.{n} = Vec::new();' for n in names)
            w.append('}')
        if value_cols:
            w.append('eprintln!("heap_symbols\\t{}", heap.values.len());')
        if self.device:
            w.append('eprintln!("string_seconds\\t{:.6}", string_time.as_secs_f64());')
        self.device = False
        return w

    def publish(self):
        w = ['fn publish(data: &Data, out: Option<&Path>) -> Result<()> {',
             'if let Some(dir) = out { std::fs::create_dir_all(dir)?; }']
        for n, filename in self.p.outputs.items():
            w.extend([f'println!("count\\t{n}\\t{{}}", data.{ident(n)}.len());',
                      f'if let Some(dir) = out {{ let mut file = BufWriter::new(File::create(dir.join({json.dumps(filename)}))?);',
                      f'for row in &data.{ident(n)} {{'])
            fmt, args = [], []
            col = 0
            for t in self.original[n]:
                if t in self.constants:
                    fmt.append(self.constants[t].value)
                    continue
                if t in self.packed:
                    tag, width = self.packed[t]
                    fmt.append('[' + ', '.join(['{}'] * width) + ']')
                    w.append(f'let key{col} = get_{tag}(row.{col});')
                    args.extend(f'text(key{col}[{k}])' for k in range(width))
                    col += 1
                    continue
                fields = self.p.records.get(t, (t,))
                fmt.append('[' + ', '.join(['{}'] * len(fields)) + ']' if t in self.p.records else '{}')
                for ty in fields:
                    v = f'row.{col}'
                    col += 1
                    args.append(v if ty == 'number' else f'text({v})')
            w.extend(['writeln!(file, ' + json.dumps('\t'.join(fmt)) + ', ' + ','.join(args) + ')?;',
                      '} file.flush()?; }'])
        return w + ['Ok(()) }']

    def emit(self):
        w = ['#![recursion_limit="8192"]', '#![allow(non_snake_case, unused_variables, unused_parens)]',
             (HERE / 'runtime.rs').read_text(), '#[derive(Default)] struct Data {']
        for n in sorted(self.fields):
            w.append(f'{ident(n)}: Vec<{tup(map(rust_type, self.p.types[n]))}>,')
        w.extend(['}', 'fn evaluate(data: &mut Data, dir: &Path, start: Instant) -> Result<std::time::Duration> {'])
        if self.gpu:
            # Only the last stage touches CUDA. Execute the entire host prefix
            # on the loading thread while the caller creates its TLS pool.
            w.append('let (lit, host) = gpu_relational_runtime::load_during_init(|| -> Result<_> {')
        w.append('let lit = load_all(dir, data, start)?;')
        w.append('let evaluation = Instant::now();')
        for i in range(len(self.stages)):
            if self.gpu and i == len(self.stages) - 1:
                w.extend(['Ok((lit, evaluation.elapsed()))', '})?;',
                          'let evaluation = Instant::now();',
                          'gpu_relational_runtime::phases::preparation_since(start);'])
            w.extend([f'let now = Instant::now(); stage{i}(data, &lit);',
                      f'eprintln!("stage_{i}_seconds\\t{{:.6}}", now.elapsed().as_secs_f64());'])
        for tag, _ in self.packed.values():
            w.append(f'{tag.upper()}.with_borrow(|d| d.report("{tag}"));')
        w.append('Ok(host + evaluation.elapsed())' if self.gpu else 'Ok(evaluation.elapsed())')
        w.append('}')
        if self.host_parts:
            w.append((HERE / 'host.rs').read_text())
        if self.value_columns:
            w.append((HERE / 'heap.rs').read_text())
        if self.field_unions:
            w.extend(['mod field_union {', (HERE / 'field_union.rs').read_text(), '}'])
        if self.packed:
            w.append((HERE / 'context.rs').read_text())
            for tag, width in self.packed.values():
                table = tag.upper()
                key = f'[u32;{width}]'
                w.extend([f'thread_local! {{ static {table}: std::cell::RefCell<Contexts<{width}>> = std::cell::RefCell::new(Contexts::new()); }}',
                          f'fn intern_{tag}(key: {key}) -> u32 {{ {table}.with_borrow_mut(|d| d.intern(key)) }}',
                          f'fn get_{tag}(id: u32) -> {key} {{ {table}.with_borrow(|d| d.keys[id as usize]) }}'])
        for i, rules in enumerate(self.stages):
            w.append(f'#[inline(never)] fn stage{i}(data: &mut Data, lit: &Literals) {{')
            w.extend(self.stage(i, rules))
            w.append('}')
        w.extend(self.publish())
        facts = []
        for n, rows in self.facts.items():
            for row in dict.fromkeys(rows):
                facts.append(f'data.{ident(n)}.push({tup(map(self.expr, row))});')
        w.extend(['struct Literals {', *(f's{i}:u32,' for i in self.literals.values()), '}',
                  'fn load_all(dir: &Path, data: &mut Data, start: Instant) -> Result<Literals> {'])
        w.append('let lit = Literals {')
        w.extend(f's{i}: symbol({json.dumps(s)}),' for s, i in self.literals.items())
        w.append('};')
        w.append('let mut inputs = doop_shared::FullInputs::open(dir)?;')
        for n in self.order:
            w.append(f'data.{ident(n)} = inputs.load({json.dumps(self.p.inputs[n])})?;')
        w.append('inputs.finish()?;')
        w.extend(facts)
        w.append('eprintln!("load_seconds\\t{:.6}", start.elapsed().as_secs_f64());')
        w.append('Ok(lit)')
        w.append('}')
        return '\n'.join(w) + '\n'


def manifest(gpu, fingerprint, parallel_host):
    deps = {'cq-datalog': 'frontends/datalog/facade/cq-datalog', 'doop-shared': 'applications/doop/shared'}
    shared = ['mini-linq', 'cq-storage']
    workspace = (ROOT / ('backends/gpu/Cargo.toml' if gpu else 'Cargo.toml')).read_text()
    if gpu:
        deps['cq-datalog-canonical'] = 'frontends/datalog/passes/canonical'
        deps['cq-gpu-datalog'] = 'backends/gpu/datalog/facade'
        deps['gpu-datalog-runtime'] = 'backends/gpu/datalog-runtime'
        shared.extend(['cq-sequence-rewrites', 'cq-gpu-sequence', 'cq-gpu-sequence-runtime',
                       'cq-gpu-runtime', 'gpu-relational-runtime', 'cuda-core', 'cuda-device', 'cuda-host'])
    lines = ['[workspace]', 'resolver="3"', '[package]', 'name="doop-full"', 'edition="2024"',
             f'version="0.1.0-{fingerprint}"', 'publish=false', '[profile.release]', 'codegen-units=32',
             '[profile.release.build-override]', 'opt-level=3', '[dependencies]', 'rustc-hash="=2.1.3"']
    lines.extend(f'{n} = {{ path={json.dumps(str(ROOT / path))} }}' for n,path in deps.items())
    if parallel_host:
        lines.append('rayon = "1"')
    for name in shared:
        lines.append(next(line for line in workspace.splitlines() if line.startswith(name + ' = { git')))
    if gpu:
        lines.append(workspace[workspace.index('[patch.'):workspace.index('[profile.release]')])
    return '\n'.join(lines) + '\n'


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('checkout', type=Path)
    ap.add_argument('family')
    ap.add_argument('output', type=Path)
    ap.add_argument('--gpu', action='store_true')
    ap.add_argument('--parallel-host', action='store_true',
                    help='parallel ordered preparation for acyclic host stages (default for optimized GPU builds)')
    ap.add_argument('--values16', action='store_true',
                    help='GPU: encode shared heap/context symbols as u16; reject >65,536 distinct values')
    layout = ap.add_mutually_exclusive_group()
    layout.add_argument('--flat', action='store_true', help='keep singleton context columns')
    layout.add_argument('--intern', action='store_true', help='use native host u32 IDs for multi-field contexts')
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument('--baseline', action='store_true', help='disable rule rewrites')
    mode.add_argument('--manual-gpu', action='store_true', help='opt in to the hand-tuned GPU benchmark')
    mode.add_argument('--resident-inputs', action='store_true',
                      help='GPU: retain immutable indexes across string-closure iterations')
    mode.add_argument('--advice', nargs=3, metavar=('PLANS', 'EVIDENCE', 'INPUT_HASH'),
                      help='plan via cq-cost using a pinned dataset-bound GPU Round/VO export and evidence')
    mode.add_argument('--planner-source', type=Path, help='write the ordinary GPU stage for checked record capture')
    ap.add_argument('--profile', type=Path, help='JSON cost model profile for --advice')
    strategy = ap.add_mutually_exclusive_group()
    strategy.add_argument('--tuning', type=Path, help='input-bound partial planner constraints for --advice')
    strategy.add_argument('--schedule', type=Path, help='checked execution strategy for --advice')
    ap.add_argument('--bind', action='append', metavar='SITE=ARM', help='pin a --schedule choice (repeatable)')
    args = ap.parse_args()
    if not re.fullmatch('[a-z0-9+-]+', args.family):
        ap.error('expected a standalone analysis family name')
    for flag, path in [('--profile', args.profile), ('--tuning', args.tuning), ('--schedule', args.schedule)]:
        if path:
            if not args.advice:
                ap.error(f'{flag} requires --advice')
            args.advice.extend([flag, path])
    if args.bind and not args.schedule:
        ap.error('--bind requires --schedule')
    for binding in args.bind or ():
        args.advice.extend(['--bind', binding])
    if args.parallel_host and args.baseline:
        ap.error('--parallel-host requires rule rewrites; remove --baseline')
    if args.resident_inputs and not args.gpu:
        ap.error('--resident-inputs requires --gpu')
    if args.gpu and args.intern:
        ap.error('host-only context dictionaries cannot be captured on the GPU')
    if (args.manual_gpu or args.advice or args.planner_source) and not args.gpu:
        ap.error('GPU planning and manual benchmarks require --gpu')
    if args.values16 and (not args.gpu or args.baseline):
        ap.error('--values16 requires --gpu with rule rewrites')
    rel = f'verify/bench/programs/{args.family}.souffle-noplan.dl'
    path = args.checkout / rel
    pinned = subprocess.check_output(['git', '-C', args.checkout, 'show', f'{REV}:{rel}'])
    if path.read_bytes() != pinned:
        ap.error(f'{path} differs from {REV}')
    p = source.load(path)
    order, literals = oracle.symbol_plan(path)
    gen = Generator(p, order, literals, args.gpu, not args.flat, not args.baseline, args.intern,
                    args.manual_gpu, args.values16, args.advice, args.planner_source,
                    parallel_host=args.parallel_host, resident_inputs=args.resident_inputs)
    if args.resident_inputs and not gen.requests:
        ap.error('--resident-inputs requires a program with repeated string requests')
    code = gen.emit()
    out = args.output
    (out / 'src').mkdir(parents=True, exist_ok=True)
    # The runners share a Cargo target directory, but different standalone
    # manifests with the same package ID can reuse each other's executable.
    fingerprint = 'q' + hashlib.sha256(code.encode()).hexdigest()[:16]
    (out / 'Cargo.toml').write_text(manifest(args.gpu, fingerprint, gen.parallel_host))
    (out / 'src/main.rs').write_text(code)
    schema = {p.inputs[n]: ['i64' if t == 'number' else 'string' for t in p.types[n]]
              for n in gen.order}
    (out / 'facts-schema.json').write_text(json.dumps(schema, indent=2) + '\n')
    print(json.dumps({'revision': REV, 'family': args.family, 'sha256': hashlib.sha256(pinned).hexdigest(),
                      'inputs': len(p.inputs), 'outputs':len(p.outputs), 'folds':len(gen.folds),
                      'stage_rules':list(map(len,gen.stages)), 'constants':list(gen.constants),
                      'interned':gen.packed, 'recursive_device': args.gpu, 'manual_gpu': gen.tuned,
                      'demand_tables':len(gen.tables)}))


if __name__ == '__main__':
    main()
