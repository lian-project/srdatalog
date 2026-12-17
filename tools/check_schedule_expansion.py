r"""Check a mixed push/pull schedule against the original numeric tuning API.

From the workspace root (Python 3.11+, the pinned Rust toolchain):

    cargo build --locked -p cq-cost -p cq-datalog -p cq-datalog-schedules \
        --bin cq-cost --bin cq-compile --example reach \
        --message-format=json > /tmp/srd-build.jsonl
    python3 tools/check_schedule_expansion.py /tmp/srd-build.jsonl

Only the tiny fixture crates are compiled here. RUSTC_BOOTSTRAP is scoped to
rustc's -Zunpretty=expanded invocations, not Cargo, dependencies or execution.
"""
import argparse
import difflib
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EDGES = [(0, 1), (1, 2), (2, 3), (3, 4)]
SOURCE = '''
    struct Closure;
    relation Edge(x:i32,y:i32) = (edges);
    relation Reach(x:i32,y:i32);
    {binding}
    output Reach;
    Seed: Reach(*x,*y) :- Edge(x,y);
    Transitive: Reach(*x,*z) :- Reach(x,y), Reach(y,z);
'''
SCHEDULE = '''
rule(Transitive) {
    delta(Reach@0) { execution_model(pull); }
    delta(Reach@1) { execution_model(push); }
}
'''


SYMBOLIC = '''
rule(Transitive) {
    delta(Reach@0) { reach::left <- {stream, iter}; match reach::left  { stream => { execution_model(push); } iter => { execution_model(pull); } } }
    delta(Reach@1) { reach::right <- {stream, iter}; match reach::right { stream => { execution_model(push); } iter => { execution_model(pull); } } }
}
'''


def artifacts(messages):
    # Use the actual build's paths, not a glob over possibly stale rlibs.
    # The workspace optimizes host build dependencies separately in dev.
    outputs = {}
    with messages.open() as stream:
        for line in stream:
            event = json.loads(line)
            if event['reason'] != 'compiler-artifact':
                continue
            name = event['target']['name']
            if name in ('cq-cost', 'cq-compile') and event['executable']:
                outputs[name] = Path(event['executable'])
            if event['profile']['opt_level'] == '0':
                for path in event['filenames']:
                    if path.endswith('.rlib'):
                        outputs.setdefault(name, set()).add(Path(path))
    return outputs


def rustc(outputs, source, *crates):
    command = ['rustc', '--edition=2024', source]
    for crate in crates:
        paths = outputs.get(crate, set())
        if len(paths) != 1:
            raise SystemExit(f'Expected one dev build of {crate}, got {paths}. See --help.')
        path, = paths
        command.extend(['--extern', f'{crate}={path}'])
    return command + ['-L', f'dependency={outputs["cq-cost"].parent / "deps"}']


def nested(work, outputs, expected):
    """Check both erasure and a changed, independently authored MiniLinq route."""
    (work / 'closure.dl').write_text(SOURCE.format(binding=''))
    source = work / 'nested.rs'
    source.write_text(f'''#![recursion_limit = "512"]
fn main() {{
    let edges: [(i32, i32); {len(EDGES)}] = {EDGES};
    let mut rows: Vec<_> = include!("nested.expr").collect();
    rows.sort_unstable();
    assert_eq!(rows, {expected});
}}
''')
    command = [*rustc(outputs, source, 'cq_datalog', 'mini_linq', 'cq_storage'), '--error-format=short']

    def compile_graph(body, *pins):
        (work / 'graph.dl').write_text('''fn(tokens) {
            src <- surface_if_let(tokens);
            s <- stratify(src);
            v <- specialize(s);
            i <- incremental[driver(delta_first);](v);
            l <- storage(i);
        ''' + body + ' program <- emit_cpu(r); return program; }')
        (work / 'nested.expr').unlink(missing_ok=True)
        subprocess.run([outputs['cq-compile'], '--source', 'closure.dl', '--graph', 'graph.dl',
                        '--emit', 'rust', '--out', 'nested.expr', *pins], cwd=work, check=True)
        return subprocess.check_output([*command, '-Zunpretty=expanded'], cwd=ROOT,
                                       env={**os.environ, 'RUSTC_BOOTSTRAP': '1'})

    graph = '''parent <- fork(l);
        r <- rule::structures[Transitive, delta(Reach@0), read <- {scalar, chunked}; match read {
            scalar => { fn(x) { return x; } }
            chunked => { fn(x) { y <- cq::lookahead[batch(32)](x); return y; } }
        }](parent);'''
    plain = compile_graph('r <- fork(l);')
    if compile_graph(graph, '--bind', 'read=scalar') != plain:
        raise SystemExit('Identity subgraph changed the expanded CPU program')
    direct = compile_graph('''r <- fork[routes = [
        1 => pipeline { stage = ::mini_linq::passes::stage(batch(32)); }
    ];](l);''')
    if compile_graph(graph, '--bind', 'read=chunked') != direct:
        raise SystemExit('Nested staging differs from the direct stage pass')
    # The pull backend can erase lookahead. Materialization plus a provider
    # change must reach the final expansion, not just the intermediate IR.
    retained = '''p <- fork(l);
        local <- rule::physical[Transitive, delta(Reach@0), fn(x) {
            y <- cq::materialize(x); return y;
        }](p);'''
    def execute():
        subprocess.run([*command, '-o', work / 'nested'], cwd=ROOT, check=True)
        subprocess.run([work / 'nested'], cwd=work, check=True)

    default = compile_graph(retained + ' r <- rule::structures[Transitive, delta(Reach@0), fn(x) { return x; }](local);')
    execute()
    providers = retained + '''r <- rule::structures[Transitive, delta(Reach@0), index <- {indexed, runs}; match index {
        indexed => { fn(x) { y <- cq::probe_index[hash](x); return y; } }
        runs => { fn(x) { y <- cq::probe_index[sorted_run](x); return y; } }
    }](local);'''
    # This version has just one payload probe. Explicit retyping is not the
    # default: it also replaces the provider's optional support annotations.
    by_reader = retained + '''r <- rule::structures[Transitive, delta(Reach@0), fn(x) {
        y <- cq::probe_provider[index, r3, r2, indexed=hash, runs=sorted_run](x); return y;
    }](local);'''
    expansions = {}
    for arm in ('indexed', 'runs'):
        pin = ('--bind', f'index={arm}')
        expansions[arm] = compile_graph(providers, *pin)
        if compile_graph(by_reader, *pin) != expansions[arm]:
            raise SystemExit(f'Individual and whole-rule probe schedules disagree: {arm}')
        execute()
    # Factor the fused plan through an explicit CQ+VO. This moves lowering
    # and both editable boundaries; the selected executable must not change.
    split = '''fork[cq = pipeline {
        ::mini_linq::passes::prefix_valuation, ::cq_datalog::passes::lower_valuation,
        ::mini_linq::passes::index_demands, ::mini_linq::passes::lower,
        ::mini_linq::passes::select, ::mini_linq::passes::represent,
        ::mini_linq::passes::stage, ::mini_linq::passes::sequence,
        ::mini_linq::passes::sequential, ::mini_linq::passes::translate_pull
    }; plan = 0; lower = 3;](l)'''
    if compile_graph(providers.replace('fork(l)', split), '--bind', 'index=runs') != expansions['runs']:
        raise SystemExit('Factoring through a checked ordering changed the selected expansion')
    execute()
    if default == plain or len({plain, *expansions.values()}) != 3:
        raise SystemExit('Expected distinct native, materialized hash and sorted probes')
    print('Nested identity and staging match direct routes; individual and whole-rule '
          'hash/sorted expansions agree; all three local plans returned the expected closure.')


def verify(work, outputs):
    cost = outputs['cq-cost']
    with cost.open('rb') as binary:
        compiler = 'sha256:' + hashlib.file_digest(binary, 'sha256').hexdigest()

    def export(binding, destination):
        (work / 'query.dl').write_text(SOURCE.format(binding=binding))
        subprocess.run([cost, 'export', '--language', 'datalog', '--source', 'query.dl',
                        '--compiler-hash', compiler, '--out', destination], cwd=work, check=True)

    export('', 'unbound.json')
    (work / 'Edge.csv').write_text(''.join(f'{x},{y}\n' for x, y in EDGES))
    fixture = rustc(outputs, ROOT / 'tools/schedule_evidence.rs',
                    'cq_cost_model', 'cq_load', 'cq_evidence', 'cq_cost', 'serde_json')
    subprocess.run([*fixture, '-o', work / 'evidence'], cwd=ROOT, check=True)
    subprocess.run([work / 'evidence'], cwd=work, check=True)
    facts = (work / 'facts.json').read_text()
    export(f'declared_evidence r##"{facts}"## {{ Edge = "Edge" full [x="x",y="y"]; }}',
           'plans.json')

    def formula(*flags):
        subprocess.run([cost, 'plan', '--plans', 'plans.json', '--evidence', 'facts.json',
                        '--out', 'report.json', '--pipeline', 'pipeline.rs', *flags],
                       cwd=work, check=True)
        return json.loads((work / 'report.json').read_text())

    # Resolve numeric pins independently from a report produced without a schedule.
    ordinary = formula()['report']
    variants = {origin['original_delta']: str(origin['variant'])
                for hole in ordinary['holes'] if (origin := hole['origin'])['kind'] == 'rule'
                and origin['source_label'] == 'Transitive'}
    if variants.keys() != {0, 1} or variants[0] == variants[1]:
        raise SystemExit(f'Expected two distinct Transitive delta variants, got {variants}')

    def tuning(first, second):
        pins = {variants[0]: {'delivery': first}, variants[1]: {'delivery': second}}
        (work / 'tuning.json').write_text(json.dumps({
            'input_hash': ordinary['input_hash'], 'variants': pins,
        }))
        subprocess.run([work / 'evidence', 'tuning.json'], cwd=work, check=True)
        return json.loads((work / 'report.json').read_text())

    source = work / 'replay.rs'
    command = rustc(outputs, source, 'cq_datalog', 'mini_linq', 'cq_storage')
    expected = [(x, y) for x in range(len(EDGES)) for y in range(x + 1, len(EDGES) + 1)]

    def expand(result, first, second):
        for delta, delivery in enumerate((first, second)):
            decision = result['serial'][variants[delta]]
            if decision['delivery'] != delivery or decision['basis'] != 'pinned':
                raise SystemExit(f'Expected pinned delta({delta}) {delivery}, got {decision}')
        pipeline = (work / 'pipeline.rs').read_text()
        source.write_text(f'''#![recursion_limit = "512"]
fn main() {{
    let edges: [(i32, i32); {len(EDGES)}] = {EDGES};
    let mut rows: Vec<_> = cq_datalog::datalog! {{
        {pipeline}
        {SOURCE.format(binding='')}
    }}.collect();
    rows.sort_unstable();
    assert_eq!(rows, {expected});
}}
''')
        return subprocess.check_output([*command, '-Zunpretty=expanded'], cwd=ROOT,
                                       env={**os.environ, 'RUSTC_BOOTSTRAP': '1'})

    reference = expand(tuning('pull', 'push'), 'pull', 'push')
    swapped = expand(tuning('push', 'pull'), 'push', 'pull')
    if reference == swapped:
        raise SystemExit('Swapping the push and pull variants did not change the expansion')
    (work / 'schedule.dl').write_text(SCHEDULE)
    scheduled = expand(formula('--schedule', 'schedule.dl'), 'pull', 'push')
    if reference != scheduled:
        diff = difflib.unified_diff(reference.decode().splitlines(True),
                                    scheduled.decode().splitlines(True), 'Rust API', '--schedule')
        raise SystemExit('Expanded Rust differs:\n' + ''.join(diff))
    # The right pin is not a path prefix. The left alternatives have the
    # same relational work, so stable lexical tie breaking selects iter.
    strategy = work / 'choices.dl'
    receipt = work / 'selection.json'
    strategy.write_text(SYMBOLIC)
    named = ('--schedule', strategy)
    editable = work / 'selected.dl'
    selected = formula(*named, '--bind', 'reach::right=stream', '--save-selection', receipt,
                       '--save-schedule', editable)
    if expand(selected, 'pull', 'push') != reference:
        raise SystemExit('Symbolic planning changed equivalent expanded Rust')
    # Re-enter through the graph syntax, not numeric tuning or the choice receipt.
    pinned = formula('--schedule', editable)
    if pinned['pipeline'] != selected['pipeline'] or expand(pinned, 'pull', 'push') != reference:
        raise SystemExit('Editable schedule changed the selected pipeline or expansion')
    saved = json.loads(receipt.read_text())
    if saved['bindings'] != [['reach::left', 'iter'], ['reach::right', 'stream']]:
        raise SystemExit('Selection did not record the active symbolic decisions')

    strategy.write_text(SYMBOLIC.replace('stream => { execution_model(push); } iter => { execution_model(pull); }',
                                         'iter => { execution_model(pull); } stream => { execution_model(push); }'))
    replay_flags = (*named, '--replay-selection', receipt)
    replayed = formula(*replay_flags)
    if replayed != selected or expand(replayed, 'pull', 'push') != reference:
        raise SystemExit('Reordered symbolic replay changed a decision or its expansion')

    def reject(*flags):
        result = subprocess.run([cost, 'plan', '--plans', 'plans.json', '--evidence', 'facts.json',
                                 '--out', 'bad.json', '--pipeline', 'bad.rs', *flags],
                                cwd=work, capture_output=True)
        if not result.returncode or (work / 'bad.json').exists() or (work / 'bad.rs').exists():
            raise SystemExit(f'Invalid selection published an artifact: {flags}')

    reject('--tuning', 'tuning.json')
    reject(*named, '--max-plans', '3')
    reject(*named, '--bind', 'reach::left=iter', '--bind', 'reach::left=stream')
    reject(*named, '--save-selection', 'facts.json')
    reject(*named, '--save-schedule', 'facts.json')
    reject(*named, '--save-selection', 'collision', '--save-schedule', 'collision')
    invalid_graph = work / 'invalid.dl'
    invalid_graph.write_text('backend(plan) { x <- chunks_per_worker(&plan); return x; }\n' + editable.read_text())
    reject('--schedule', invalid_graph)
    invalid_order = work / 'invalid-order.dl'
    for constraint in ['delta(Reach) { execution_model(push); }',
                       'join_order(Reach, Reach);',
                       'join_order(Reach@1, Reach@1);',
                       'join_order(Reach@0, Reach@2);']:
        invalid_order.write_text('rule(Transitive) { ' + constraint + ' }')
        reject('--schedule', invalid_order)
    reject(*named, '--bind', 'missing=stream')
    for invalid in [
        dict(saved, input_hash='other-input'),
        dict(saved, bindings=saved['bindings'][:1]),
        dict(saved, bindings=saved['bindings'] * 2),
        dict(saved, bindings=[*saved['bindings'], ['unknown', 'iter']]),
    ]:
        receipt.write_text(json.dumps(invalid))
        reject(*replay_flags)
    receipt.write_text(json.dumps(saved))
    strategy.write_text(SYMBOLIC.replace('execution_model(pull)', 'execution_model(push)'))
    reject(*replay_flags)
    for invalid in ['a <- {}; match a {}', 'a <- {x}; match a { x => {} x => {} }',
                    'a <- {x}; a <- {y}; match a { x => {} }']:
        strategy.write_text(invalid)
        reject(*named)

    # Pretty-printing alone doesn't type-check, link or execute the macro output.
    subprocess.run([*command, '-o', work / 'replay'], cwd=ROOT, check=True)
    subprocess.run([work / 'replay'], cwd=work, check=True)
    nested(work, outputs, expected)
    print(f'Identical numeric, direct, symbolic, editable and replayed expansions ({len(reference)} bytes); swapped plan differs; '
          f'CPU closure returned {len(expected)} expected rows.')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('build_messages', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        verify(Path(tmp), artifacts(args.build_messages))


if __name__ == '__main__':
    main()
