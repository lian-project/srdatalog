r"""Check mixed push/pull schedules and selective specialization on the CPU.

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
    delta(Reach@0) { require execution_model == pull; }
    delta(Reach@1) { require execution_model == push; }
}
'''


SYMBOLIC = '''
rule(Transitive) {
    delta(Reach@0) { reach::left <- {stream, iter}; match reach::left  { stream => { require execution_model == push; } iter => { require execution_model == pull; } } }
    delta(Reach@1) { reach::right <- {stream, iter}; match reach::right { stream => { require execution_model == push; } iter => { require execution_model == pull; } } }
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


def closure_fixture(work, outputs, query, expected):
    """Expand and execute graph variants with the same Rust wrapper and input."""
    (work / 'closure.dl').write_text(query)
    source = work / 'closure.rs'
    source.write_text(f'''#![recursion_limit = "512"]
fn main() {{
    let edges: [(i32, i32); {len(EDGES)}] = {EDGES};
    let mut rows: Vec<_> = include!("closure.expr").collect();
    rows.sort_unstable();
    assert_eq!(rows, {expected});
}}
''')
    command = [*rustc(outputs, source, 'cq_datalog', 'mini_linq', 'cq_storage'), '--error-format=short']

    def compile_graph(body, *pins, storage='storage(i)', specialize='specialize(s)'):
        (work / 'graph.dl').write_text(f'''fn(tokens) {{
            src <- surface_if_let(tokens);
            s <- stratify(src);
            v <- {specialize};
            i <- seminaive[driver(delta_first);](v);
            l <- {storage};
            {body}
            program <- emit_cpu(r);
            return program;
        }}''')
        (work / 'closure.expr').unlink(missing_ok=True)
        subprocess.run([outputs['cq-compile'], '--source', 'closure.dl', '--graph', 'graph.dl',
                        '--emit', 'rust', '--out', 'closure.expr', *pins], cwd=work, check=True)
        return subprocess.check_output([*command, '-Zunpretty=expanded'], cwd=ROOT,
                                       env={**os.environ, 'RUSTC_BOOTSTRAP': '1'})

    def execute():
        subprocess.run([*command, '-o', work / 'closure'], cwd=ROOT, check=True)
        subprocess.run([work / 'closure'], cwd=work, check=True)

    return compile_graph, execute


def specialization_runner(work, outputs, query, expected):
    compile_graph, execute = closure_fixture(work, outputs, query, expected)

    def run(pass_call, *pins):
        expanded = compile_graph('r <- fork(l);', *pins, specialize=pass_call)
        execute()
        return expanded

    return run


def specialization(work, outputs):
    """Compare both, one and neither of the two views that can enforce Step's test."""
    query = '''
        struct FilteredClosure;
        relation Edge(x:i32,y:i32) = (edges);
        relation Reach(x:i32,y:i32);
        output Reach;
        Seed: Reach(*x,*y) :- Edge(x,y);
        Step: Reach(*x,*z) :- Reach(x,y), Reach(y,z), where y > 1i32;
    '''
    # No path can extend (0, 1) through 1. Dropping the test adds (0, 2..4).
    expected = [(0, 1), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
    run = specialization_runner(work, outputs, query, expected)
    full = run('specialize(s)')
    if run('specialize[only(Step, Reach@0); only(Step, Reach@1);](s)') != full:
        raise SystemExit('Selecting both Step sites changed the default CPU expansion')
    partial = run('specialize[only(Step, Reach@1);](s)')
    inline = run('specialize[only();](s)')
    if len({full, partial, inline}) != 3:
        raise SystemExit('Expected distinct CPU expansions for two, one and zero Step views')
    print(f'Specialize expansions (bytes): default = explicit all = {len(full)}, '
          f'partial = {len(partial)}, inline = {len(inline)}; all four CPU runs returned {expected}.')


def filter_edges(work, outputs):
    """Choose the seed pattern, seed predicate and sole-delta predicate independently."""
    query = '''
        struct FilteredPaths;
        relation Edge(x:i32,y:i32,tag:i32) = (edges.map(|(x,y)| (x,y,i32::from(x == 3))));
        relation Reach(x:i32,y:i32);
        output Reach;
        Seed: Reach(*x,*y) :- Edge(x,y,0i32), where x != 2i32;
        Step: Reach(*x,*z) :- Reach(x,y), Edge(y,z,_), where x < 1i32;
    '''
    # The tag excludes (3,4), Seed's test excludes (2,3), and Step's test
    # prevents extending (1,2). Only (0,1) propagates, through three rounds.
    expected = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2)]
    run = specialization_runner(work, outputs, query, expected)
    default = run('specialize(s)')
    if run('specialize[only(Seed, Edge@0, pattern);](s)') != default:
        raise SystemExit('Selecting just the seed pattern changed the default CPU expansion')

    seed = 'only(Seed, Edge@0, where@1);'
    predicate = run(f'specialize[{seed}](s)')
    mixed = run(f'specialize[{seed} only(Step, Reach@0, where@2);](s)')
    replay = run('views::select[filters](s)',
                 '--bind', 'filters.Seed.Edge@0.pattern=inline',
                 '--bind', 'filters.Seed.Edge@0.where@1=materialize',
                 '--bind', 'filters.Step.Reach@0.where@2=materialize')
    if replay != mixed:
        raise SystemExit('Replaying mixed filter choices changed the manual CPU expansion')
    full = run('specialize[only(Seed, Edge@0); only(Step, Reach@0);](s)')
    inline = run('specialize[only();](s)')
    if len({default, predicate, mixed, full, inline}) != 5:
        raise SystemExit('Expected distinct pattern, predicate, mixed, full and inline CPU expansions')
    print(f'Seed and sole-delta filters: default and mixed replay match manual choices; '
          f'all seven CPU runs returned {expected}.')


def nested(work, outputs, expected):
    """Check both erasure and a changed, independently authored MiniLinq route."""
    compile_graph, execute = closure_fixture(work, outputs, SOURCE.format(binding=''), expected)

    graph = '''parent <- fork(l);
        r <- rule::structures[Transitive, delta(Reach@0), read <- {scalar, chunked}; match read {
            scalar => { fn(x) { return x; } }
            chunked => { fn(x) { y <- cq::lookahead[batch(32)](x); return y; } }
        }](parent);'''
    plain = compile_graph('r <- fork(l);')
    if compile_graph(graph, '--bind', 'read=scalar') != plain:
        raise SystemExit('Identity subgraph changed the expanded CPU program')
    direct = compile_graph('''r <- fork[routes = [
        1 => pipeline { stage = ::mini_linq::passes::vectorize(batch(32)); }
    ];](l);''')
    if compile_graph(graph, '--bind', 'read=chunked') != direct:
        raise SystemExit('Nested vectorization differs from the direct vectorize pass')
    # The pull backend can erase lookahead. Materialization plus a provider
    # change must reach the final expansion, not just the intermediate IR.
    retained = '''p <- fork(l);
        local <- rule::physical[Transitive, delta(Reach@0), fn(x) {
            y <- cq::materialize(x); return y;
        }](p);'''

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
        ::mini_linq::passes::vectorize, ::mini_linq::passes::sequence,
        ::mini_linq::passes::sequential, ::mini_linq::passes::translate_pull
    }; plan = 0; lower = 3;](l)'''
    split_storage = 'storage' + split.removeprefix('fork').removesuffix('(l)') + '(i)'
    if compile_graph(providers.replace('fork(l)', split), '--bind', 'index=runs',
                     storage=split_storage) != expansions['runs']:
        raise SystemExit('Factoring through a checked ordering changed the selected expansion')
    execute()
    if default == plain or len({plain, *expansions.values()}) != 3:
        raise SystemExit('Expected distinct native, materialized hash and sorted probes')
    print('Nested identity and vectorization match direct routes; individual and whole-rule '
          'hash/sorted expansions agree; all three local plans returned the expected closure.')


def application(work, outputs, emitted):
    """Compare the application optimizer with a directly authored wave schedule."""
    source = work / 'application.rs'
    source.write_text('''#![recursion_limit = "512"]
fn main() {
    let rows = [(1i32,)];
    let mut result: Vec<_> = include!("application.expr").collect();
    result.sort_unstable();
    assert_eq!(result, [(1,), (2,), (3,), (4,), (5,)]);
}
''')
    command = rustc(outputs, source, 'cq_datalog', 'mini_linq', 'cq_storage')
    def expand(name):
        (work / 'application.expr').write_bytes((emitted / f'{name}.expr').read_bytes())
        return subprocess.check_output([*command, '-Zunpretty=expanded'], cwd=ROOT,
                                       env={**os.environ, 'RUSTC_BOOTSTRAP': '1'})
    direct = expand('direct')
    if expand('chosen') != direct:
        raise SystemExit('Application optimizer changed expansion for the same wave partition')
    subprocess.run([*command, '-o', work / 'application'], cwd=ROOT, check=True)
    subprocess.run([work / 'application'], cwd=work, check=True)
    print(f'Application and direct wave expansions match ({len(direct)} bytes); CPU produced five rows.')


def order_policy(work, outputs):
    """An application linked against the local MiniLinq analysis API."""
    build = rustc(outputs, ROOT / 'tools/order_policy.rs', 'cq_cost_model', 'cq_cost',
                  'cq_evidence', 'cq_schedule', 'serde_json', 'syn')
    guide = (ROOT / 'doc/pipeline.md').read_text().split('### Replacing valuation search and prices\n', 1)[1]
    pricing = work / 'pricing.rs'
    pricing.write_text('{\n' + guide.split('```rust\n', 1)[1].split('\n```', 1)[0] + '\n}\n')
    subprocess.run([*build, '-o', work / 'policy'], cwd=ROOT, check=True,
                   env={**os.environ, 'CQ_POLICY_GUIDE': str(pricing)})
    subprocess.run([work / 'policy'], cwd=work, check=True)
    source = work / 'paths.rs'
    command = rustc(outputs, source, 'cq_datalog', 'mini_linq', 'cq_storage')
    for name in ('left', 'right'):
        pipeline = (work / f'{name}.pipeline').read_text()
        source.write_text(f'''#![recursion_limit = "512"]
fn main() {{
    let edges: [(i32, i32); {len(EDGES)}] = {EDGES};
    let mut rows: Vec<_> = cq_datalog::datalog! {{
        {pipeline}
        struct Paths;
        relation Edge(x:i32,y:i32) = (edges);
        relation Path(x:i32,y:i32);
        output Path;
        Two: Path(*x,*z) :- Edge(x,y), Edge(y,z);
    }}.collect();
    rows.sort_unstable();
    assert_eq!(rows, [(0,2),(1,3),(2,4)]);
}}
''')
        subprocess.run([*command, '-o', work / name], cwd=ROOT, check=True)
        subprocess.run([work / name], cwd=work, check=True)
    print('Both application-selected physical orders returned the expected paths.')


def joint_selection(work, outputs, compiler, backend):
    """Search export, rule and backend choices together, then check separate planning."""
    work.mkdir()
    guide = (ROOT / 'doc/pipeline.md').read_text().split('### Searching across export\n', 1)[1]
    graph, strategy = (s.split('\n```', 1)[0] for s in guide.split('```text\n')[1:3])
    (work / 'build.dl').write_text(graph)
    (work / 'strategy.dl').write_text(strategy)
    query = SOURCE.replace('Reach(y,z);', 'Reach(y,z), where y > 1i32;')
    (work / 'query.dl').write_text(query.format(binding=''))
    (work / 'Edge.csv').write_text(''.join(f'{x},{y}\n' for x, y in EDGES))
    left, right = [f'filters.Transitive.Reach@{i}.where@2' for i in range(2)]
    command = [outputs['cq-compile'], '--source', 'query.dl', '--graph', 'build.dl',
               '--compiler-hash', compiler]
    plans = [*command, '--emit', 'plans']
    pipeline = [*command, '--emit', 'pipeline', '--schedule', 'strategy.dl']

    def reject(cmd, *args):
        result = subprocess.run([*cmd, '--out', 'rejected', *args], cwd=work, capture_output=True)
        if not result.returncode or (work / 'rejected').exists() or result.stdout:
            raise SystemExit(f'Invalid selection published an artifact: {cmd} {args}')
        return result.stderr.decode()

    # Bind target rates to the consumed-record configuration, not a different
    # compiler invocation. No external CQ/VO files are used in this test.
    first = ['--bind', f'{left}=materialize']
    second = ['--bind', f'{right}=inline']
    reject(plans, *first)
    reject(pipeline)
    subprocess.run([*plans, *first, *second, '--out', 'unbound.json'], cwd=work, check=True)
    subprocess.run([work.parent / 'evidence'], cwd=work, check=True)
    facts = (work / 'facts.json').read_text()
    binding = f'declared_evidence r##"{facts}"## {{ Edge = "Edge" full [x="x",y="y"]; }}'
    (work / 'query.dl').write_text(query.format(binding=binding))

    def select(filename, *args):
        return json.loads(subprocess.check_output([*pipeline, '--out', filename, *args], cwd=work))

    # Two placements after one pin, two deliveries and two assembly graphs.
    (work / 'strategy.dl').write_text(backend + strategy)
    if 'more than 7 plans' not in reject(pipeline, *first, '--max-plans', '7'):
        raise SystemExit('Joint plan limit did not cover all three stages')
    best = select('best.rs', *first, '--max-plans', '8')
    if 'without an eligible incumbent' not in reject(pipeline, *first, '--anytime', '0'):
        raise SystemExit('Budget zero is not an infeasibility result')
    reject(pipeline, *first, '--anytime', '1', '--max-plans', '8')
    early = select('early.rs', *first, '--anytime', '1')
    (work / 'early.json').write_text(json.dumps(early))
    if early.pop('cutoff_after', None) != 1:
        raise SystemExit('Joint cutoff lost its incomplete status')
    reject(pipeline, '--replay-selection', 'early.json', '--anytime', '1')
    if (select('early-replay.rs', '--replay-selection', 'early.json') != early
            or (work / 'early-replay.rs').read_bytes() != (work / 'early.rs').read_bytes()):
        raise SystemExit('Cutoff incumbent did not replay exactly')
    # The guide already pins the seed in each rule arm. Reopening its
    # singleton creates no choice; open a recursive variant instead.
    fixed = select('fixed.rs', *first, '--explore', 'delivery:0', '--max-plans', '8')
    if fixed != best:
        raise SystemExit('Opening an already pinned family changed its receipt')
    opened = ['--explore', 'delivery:1']
    if 'more than 15 plans' not in reject(pipeline, *first, *opened, '--max-plans', '15'):
        raise SystemExit('Physical decisions must share the export, rule and graph budget')
    joint = select('opened.rs', *first, *opened, '--max-plans', '16')
    if dict(joint['bindings']).get('delivery:1') != 'pull' or joint['pipeline_hash'] != best['pipeline_hash']:
        raise SystemExit(f'Unpriced physical alternatives changed the incumbent: {joint}')
    (work / 'opened.json').write_text(json.dumps(joint))
    if select('again.rs', *opened, '--replay-selection', 'opened.json') != joint:
        raise SystemExit('Replay lost a physical decision')
    reject(plans, *opened)
    choices = dict(best['bindings'])
    if (set(choices) != {left, right, 'delivery', 'assembly'}
            or choices[left] != 'materialize' or choices['assembly'] != 'fused'):
        raise SystemExit(f'Missing cross-stage receipt: {choices}')
    saved = work / 'receipt.json'
    saved.write_text(json.dumps(best))
    replay = ['--replay-selection', saved]
    if select('replay.rs', *replay) != best or (work / 'best.rs').read_bytes() != (work / 'replay.rs').read_bytes():
        raise SystemExit('Joint selection replay changed the pipeline or receipt')
    reject(pipeline, *replay, '--bind', f'{left}=inline')
    reject(pipeline, *replay, '--max-plans', '8')
    for key in ('input_hash', 'pipeline_hash'):
        saved.write_text(json.dumps(dict(best, **{key: 'other'})))
        reject(pipeline, *replay)
    # Force a non-default specialization. Independently replay the graph
    # into a stored input, then let cq-cost resolve the same rule schedule.
    (work / 'strategy.dl').write_text(strategy)
    selected = select('partial.rs', *first, *second, '--max-plans', '2')
    identity = subprocess.check_output([*plans, *first, *second, '--out', 'plans.json'], cwd=work).decode().strip()
    if selected['input_hash'] != identity:
        raise SystemExit('Selected export differs from direct replay')
    subprocess.run([outputs['cq-cost'], 'plan', '--plans', 'plans.json', '--evidence', 'facts.json',
                    '--schedule', 'strategy.dl', '--out', 'report.json', '--pipeline', 'separate.rs'],
                   cwd=work, check=True)
    standalone = [outputs['cq-cost'], 'plan', '--plans', 'plans.json', '--evidence', 'facts.json',
                  '--schedule', 'strategy.dl']
    stopped = subprocess.run([*standalone, '--anytime', '1', '--save-selection', 'short.json',
                              '--out', 'short-report.json', '--pipeline', 'short.rs'],
                             cwd=work, capture_output=True, check=True)
    if (json.loads((work / 'short.json').read_text()).get('cutoff_after') != 1
            or b'stopped after 1' not in stopped.stderr):
        raise SystemExit('Standalone cutoff was not reported')
    subprocess.run([*standalone, '--replay-selection', 'short.json', '--out', 'exact-report.json',
                    '--pipeline', 'exact.rs'], cwd=work, check=True)
    if (work / 'short.rs').read_bytes() != (work / 'exact.rs').read_bytes():
        raise SystemExit('Standalone cutoff changed on replay')
    reject(standalone, '--pipeline', 'unused.rs', '--anytime', '1', '--replay-selection', 'short.json')
    reject(standalone, '--pipeline', 'unused.rs', '--max-plans', '2', '--anytime', '1')
    packet = (work / 'partial.rs').read_text()
    if packet != (work / 'separate.rs').read_text() or 'only' not in packet:
        raise SystemExit('Stock projection lost the selected filter placement')
    source = work / 'joint.rs'
    source.write_text(f'''#![recursion_limit = "512"]
fn main() {{
    let edges: [(i32, i32); {len(EDGES)}] = {EDGES};
    let mut rows: Vec<_> = cq_datalog::datalog! {{
        {packet}
        {query.format(binding='')}
    }}.collect();
    rows.sort_unstable();
    assert_eq!(rows, [(0,1),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]);
}}
''')
    build = rustc(outputs, source, 'cq_datalog', 'mini_linq', 'cq_storage')
    subprocess.run([*build, '-o', work / 'joint'], cwd=ROOT, check=True)
    subprocess.run([work / 'joint'], cwd=work, check=True)
    # Replacing the known fork with an independent custom route may be
    # exportable, but a stock planner must never silently erase that route.
    (work / 'build.dl').write_text(graph.replace('fork(l)', 'fork[routes = [0 => pipeline { stage = ::mini_linq::passes::vectorize(batch(32)); }];](l)'))
    if 'incumbent' not in reject(pipeline, *first, *second):
        raise SystemExit('Expected an explicit rejection of a non-replayable graph')
    print('Export, rule and backend choices: one budget and receipt, exact replay, identical separate pipeline, seven CPU rows.')


def program_selection(work, outputs, compiler, backend):
    """One cost search across different sources. Execute the selected macro body."""
    guide = (ROOT / 'doc/pipeline.md').read_text().split('### Planning a rewritten program\n', 1)[1]
    graph = guide.split('```text\n', 1)[1].split('\n```', 1)[0]
    query = guide.split('```datalog\n', 1)[1].split('\n```', 1)[0]
    (work / 'reuse.dl').write_text(graph)
    facts = (work / 'facts.json').read_text()
    binding = f'declared_evidence r##"{facts}"## {{ Edge = "Edge" full [x="x",y="y"]; }}'
    (work / 'paths.dl').write_text(query.replace('output Reach;', binding + '\noutput Reach;'))
    cmd = [outputs['cq-compile'], '--graph', 'reuse.dl', '--source', 'paths.dl',
           '--compiler-hash', compiler, '--schedule', 'strategy.dl']
    pin = ['--bind', 'reuse.Reach=Path(x,y)']

    def select(out, *args):
        return json.loads(subprocess.check_output(
            [*cmd, '--emit', 'program', '--out', out, *args], cwd=work))

    def reject(mode, *args):
        failed = subprocess.run([*cmd, '--emit', mode, '--out', 'invalid.rs', *args],
                                cwd=work, capture_output=True)
        if not failed.returncode or failed.stdout or (work / 'invalid.rs').exists():
            raise SystemExit('Invalid program search published a result')
        return failed.stderr.decode()

    if 'different source' not in reject('pipeline', *pin):
        raise SystemExit('Pipeline-only mode must not detach a rewrite from its query')
    if 'more than 3 plans' not in reject('program', '--max-plans', '3'):
        raise SystemExit('Source and delivery choices must share the plan limit')
    best = select('best-body.rs', '--max-plans', '4')
    chosen = select('body.rs', *pin, '--max-plans', '2')
    inline = select('inline.rs', '--bind', 'reuse.Reach=inline')
    if (chosen['input_hash'] == inline['input_hash'] or best not in (chosen, inline)
            or dict(chosen['bindings'])['reuse.Reach'] != 'Path(x,y)'):
        raise SystemExit('Wrong source or bindings on joint plan')
    packet = (work / 'body.rs').read_text()
    if 'declared_evidence' in packet or 'Step :' in packet or 'Step :' not in (work / 'inline.rs').read_text():
        raise SystemExit('Expected just the selected rules, without planning evidence')
    replay = ['--replay-selection', 'choice.json']
    saved = work / 'choice.json'
    saved.write_text(json.dumps(chosen))
    if select('body-replay.rs', *replay) != chosen or packet != (work / 'body-replay.rs').read_text():
        raise SystemExit('Program replay did not reproduce the selected rules and pipeline')
    saved.write_text(json.dumps(dict(chosen, input_hash=inline['input_hash'])))
    if 'another input' not in reject('program', *replay):
        raise SystemExit('A different source identity must invalidate replay')
    strategy = work / 'strategy.dl'
    strategy.write_text(backend + strategy.read_text())
    via_backend = select('backend-body.rs', *pin, '--max-plans', '4')
    if via_backend['input_hash'] != chosen['input_hash'] or (work / 'backend-body.rs').read_text() != packet:
        raise SystemExit('Backend search lost the selected source')

    # Same input and delivery strategy, but introduce a new recursive IDB.
    # Program mode must carry it through export, costing, replay and execution.
    (work / 'reuse.dl').write_text(graph.replace('views::projections[reuse]', 'views::factor[joins]'))
    site = 'joins.Step@0..2'
    materialize = ['--bind', f'{site}=materialize']
    if 'different source' not in reject('pipeline', *materialize):
        raise SystemExit('A private definition escaped in pipeline-only mode')
    factored = select('factored.rs', *materialize)
    original = select('unfactored.rs', '--bind', f'{site}=inline')
    winner = select('factor-best.rs')
    if (winner not in (original, factored) or original['input_hash'] != inline['input_hash']
            or factored['input_hash'] == original['input_hash']
            or dict(factored['bindings'])[site] != 'materialize'):
        raise SystemExit('Incorrect factored program identity or selection')
    saved.write_text(json.dumps(factored))
    shared = (work / 'factored.rs').read_text()
    if select('factor-replay.rs', *replay) != factored or (work / 'factor-replay.rs').read_text() != shared:
        raise SystemExit('Program replay lost the synthesized relation')

    # The third head needs y, but sharing only Step and Extend need not keep it.
    with_third = query + '\nAlso: Path(*x,*y) :- Reach(x,y), Edge(y,z);\n'
    (work / 'paths.dl').write_text(with_third.replace('output Reach;', binding + '\noutput Reach;'))
    pair = 'materialize(Step@0..2,Extend@0..2)'
    for invalid in ('materialize(Extend@0..2,Step@0..2)', 'materialize(Step@0..2)',
                    'materialize(Step@0..2,Extend@0..2,Also@0..2)'):
        reject('program', '--bind', f'{site}={invalid}')
    selected = select('pair.rs', '--bind', f'{site}={pair}')
    if dict(selected['bindings'])[site] != pair:
        raise SystemExit('Caller selection lost its exact binding')
    saved.write_text(json.dumps(selected))
    partial = (work / 'pair.rs').read_text()
    if select('pair-replay.rs', *replay) != selected or (work / 'pair-replay.rs').read_text() != partial:
        raise SystemExit('Caller selection did not replay exactly')

    # The intervening read in Step needs y even though neither head returns it.
    sparse_guide = (ROOT / 'doc/pipeline.md').read_text().split('#### Sharing noncontiguous reads\n', 1)[1]
    interposed = sparse_guide.split('```datalog\n', 1)[1].split('\n```', 1)[0]
    (work / 'paths.dl').write_text(interposed.replace('output Reach;', binding + '\noutput Reach;'))
    sparse = ['--bind', 'joins.Step@0+2=materialize']
    reject('program', *sparse)
    operation = sparse_guide.split('`views::factor[', 1)[1].split('`', 1)[0]
    sparse_graph = graph.replace('views::projections[reuse]', 'views::factor[' + operation)
    (work / 'reuse.dl').write_text(sparse_graph.replace('subsets(2, 7)', 'subsets(2, 6)'))
    if 'factor subset limit exceeded' not in reject('program', *sparse):
        raise SystemExit('Incomplete subset discovery must not publish a plan')
    (work / 'reuse.dl').write_text(sparse_graph)
    reject('program', *materialize)
    selected = select('interposed.rs', *sparse)
    if dict(selected['bindings'])['joins.Step@0+2'] != 'materialize':
        raise SystemExit('Lost selected noncontiguous reads')
    saved.write_text(json.dumps(selected))
    interposed_body = (work / 'interposed.rs').read_text()
    if (select('interposed-replay.rs', *replay) != selected
            or (work / 'interposed-replay.rs').read_text() != interposed_body):
        raise SystemExit('Noncontiguous factor did not replay exactly')

    unordered = sparse_guide.split('#### Sharing reads in different orders\n', 1)[1]
    reverse = unordered.split('instead reads `', 1)[1].split('`', 1)[0]
    operation = unordered.split('`views::factor[', 1)[1].split('`', 1)[0]
    flipped = interposed.replace('Reach(x,y), Edge(t,x), Edge(y,z)', reverse)
    if flipped == interposed:
        raise SystemExit('Missing reversed caller')
    (work / 'paths.dl').write_text(flipped.replace('output Reach;', binding + '\noutput Reach;'))
    reject('program', *sparse)
    unordered_graph = graph.replace('views::projections[reuse]', 'views::factor[' + operation)
    (work / 'reuse.dl').write_text(unordered_graph.replace('unordered(2, 9)', 'unordered(2, 8)'))
    if 'factor order limit exceeded' not in reject('program', *sparse):
        raise SystemExit('Incomplete permutation discovery must not publish a plan')
    (work / 'reuse.dl').write_text(unordered_graph)
    selected = select('unordered.rs', *sparse)
    saved.write_text(json.dumps(selected))
    unordered_body = (work / 'unordered.rs').read_text()
    if (select('unordered-replay.rs', *replay) != selected
            or (work / 'unordered-replay.rs').read_text() != unordered_body):
        raise SystemExit('Reversed caller did not replay exactly')

    # Redirect Extra to Path before factoring the remaining two joins.
    # Extra feeds back into Reach. A premature negative read admits extra rows.
    signed = flipped.replace('output Reach;', 'relation Extra(x:i32,y:i32);\n'
                             'relation Visible(x:i32,y:i32);\n' + binding + '\noutput Visible;')
    signed += f'\nDuplicate: Extra(*x,*z) :- {reverse};\n'
    signed += 'Back: Reach(*x,*y) :- Extra(x,y);\nVisible(*x,*y) :- Reach(x,y), !Extra(x,y);\n'
    (work / 'paths.dl').write_text(signed)
    composed = graph.replace('views::projections[reuse](src)',
                             'views::projections[reuse, Path](src);\n'
                             '    shared <- views::factor[' + operation + '(chosen)')
    composed = composed.replace('stratify(chosen)', 'stratify(shared)')
    (work / 'reuse.dl').write_text(composed)
    selected = select('signed.rs', '--bind', 'reuse.Extra=Path(x,y)', *sparse)
    signed_body = (work / 'signed.rs').read_text()
    saved.write_text(json.dumps(selected))
    if (select('signed-replay.rs', *replay) != selected
            or (work / 'signed-replay.rs').read_text() != signed_body):
        raise SystemExit('Factoring below negation did not replay exactly')

    source = work / 'paths.rs'
    source.write_text(f'''#![recursion_limit = "512"]
fn main() {{
    let edges: [(i32, i32); {len(EDGES)}] = {EDGES};
    let mut rows: Vec<_> = cq_datalog::datalog! {{ {packet} }}.collect();
    let mut shared: Vec<_> = cq_datalog::datalog! {{ {shared} }}.collect();
    let mut partial: Vec<_> = cq_datalog::datalog! {{ {partial} }}.collect();
    let mut interposed: Vec<_> = cq_datalog::datalog! {{ {interposed_body} }}.collect();
    interposed.sort_unstable();
    let mut unordered: Vec<_> = cq_datalog::datalog! {{ {unordered_body} }}.collect();
    unordered.sort_unstable();
    assert_eq!(unordered, interposed);
    let mut visible: Vec<_> = cq_datalog::datalog! {{ {signed_body} }}.collect();
    visible.sort_unstable();
    assert_eq!(visible, [(0,1), (0,2), (0,3), (0,4), (1,2), (2,3), (3,4)]);
    rows.sort_unstable();
    shared.sort_unstable();
    partial.sort_unstable();
    assert_eq!(partial, rows);
    assert_eq!(interposed, rows);
    assert_eq!(rows, {[(x, y) for x in range(4) for y in range(x + 1, 5)]});
    assert_eq!(shared, rows);
}}
''')
    build = rustc(outputs, source, 'cq_datalog', 'mini_linq', 'cq_storage')
    subprocess.run([*build, '-o', work / 'paths'], cwd=ROOT, check=True)
    subprocess.run([work / 'paths'], cwd=work, check=True)
    print('Projection and shared joins: exact replay, ten CPU rows each; seven after stratified negation.')


def target_selection(work, outputs, compiler):
    """Exercise target-specific graph results and planning, without GPU execution."""
    guide = (ROOT / 'doc/pipeline.md').read_text().split('### Parallel and GPU graph results\n', 1)[1]
    for target, block in zip(('cpu-par', 'gpu'), guide.split('```text\n')[1:3], strict=True):
        directory = work / target
        directory.mkdir()
        graph = block.split('\n```', 1)[0]
        (directory / 'build.dl').write_text(graph)
        (directory / 'Edge.csv').write_text(''.join(f'{x},{y}\n' for x, y in EDGES))
        query = directory / 'query.dl'
        query.write_text(SOURCE.format(binding=''))
        cmd = [outputs['cq-compile'], '--source', 'query.dl', '--graph', 'build.dl',
               '--target', target, '--compiler-hash', compiler]
        def run(emit, out, *args):
            return subprocess.check_output([*cmd, '--emit', emit, '--out', out, *args], cwd=directory)
        run('plans', 'unbound.json')
        subprocess.run([work / 'evidence'], cwd=directory, check=True)
        facts = (directory / 'facts.json').read_text()
        query.write_text(SOURCE.format(binding=f'declared_evidence r##"{facts}"## {{ Edge = "Edge" full [x="x",y="y"]; }}'))
        identity = run('plans', 'plans.json').decode().strip()
        receipt = run('pipeline', 'joint.rs', '--max-plans', '1')
        if json.loads(receipt)['input_hash'] != identity:
            raise SystemExit(f'{target} joint search changed the recorded input')
        (directory / 'selection.json').write_bytes(receipt)
        run('pipeline', 'replay.rs', '--replay-selection', 'selection.json')
        subprocess.run([outputs['cq-cost'], 'plan', '--plans', 'plans.json', '--evidence', 'facts.json',
                        '--out', 'report.json', '--pipeline', 'separate.rs'], cwd=directory, check=True)
        if len({(directory / path).read_bytes() for path in ('joint.rs', 'replay.rs', 'separate.rs')}) != 1:
            raise SystemExit(f'{target} replay changed macro configuration')
        report = json.loads((directory / 'report.json').read_text())
        if target == 'cpu-par':
            site = 'scan:' + next(iter(report['parallel']['variants']))
        else:
            site = 'maintenance:' + next(iter(report['maintenance']))
        opened = ['--explore', site]
        chosen = run('pipeline', 'opened.rs', *opened, '--max-plans', '256')
        (directory / 'opened.json').write_bytes(chosen)
        if site not in dict(json.loads(chosen)['bindings']):
            raise SystemExit(f'{target} did not expose {site}')
        run('pipeline', 'opened-again.rs', *opened, '--replay-selection', 'opened.json')
        if len({(directory / path).read_bytes() for path in ('joint.rs', 'opened.rs', 'opened-again.rs')}) != 1:
            raise SystemExit(f'{target} exploration changed the local winner or replay')
        print(f'{target}: direct and joint planning and replay produced identical macro configurations.')


def verify(work, outputs, check_policy):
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

    if check_policy:
        order_policy(work, outputs)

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

    def expand(result, first, second, basis='pinned'):
        for delta, delivery in enumerate((first, second)):
            decision = result['serial'][variants[delta]]
            if decision['delivery'] != delivery or decision['basis'] != basis:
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

    strategy.write_text(SYMBOLIC.replace('stream => { require execution_model == push; } iter => { require execution_model == pull; }',
                                         'iter => { require execution_model == pull; } stream => { require execution_model == push; }'))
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
        return result.stderr.decode()

    # Physical decisions are provided by the backend after order solving.
    # No hand-written parameter, match or rule schedule is needed.
    left, right = (f'delivery:{variants[i]}' for i in (0, 1))
    physical = ('--explore', left, '--explore', right)
    opened = formula(*physical, '--bind', right + '=push', '--save-selection', 'physical.json')
    if expand(opened, 'pull', 'push', 'whole-plan selection') != reference:
        raise SystemExit('Physical search changed the reference expansion')
    if formula(*physical, '--replay-selection', 'physical.json') != opened:
        raise SystemExit('Physical replay changed the selected implementation')
    reject(*physical, '--max-plans', '3')
    reject(*physical, '--explore', left)
    reject('--explore', 'delivery:999999')
    reject('--explore', 'scan:0')
    reject('--explore', right, '--replay-selection', 'physical.json')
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
    for constraint in ['delta(Reach) { require execution_model == push; }',
                       'require join_order == [Reach, Reach];',
                       'require join_order == [Reach@1, Reach@1];',
                       'require join_order == [Reach@0, Reach@2];']:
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
    strategy.write_text(SYMBOLIC.replace('require execution_model == pull', 'require execution_model == push'))
    reject(*replay_flags)
    for invalid in ['a <- {}; match a {}', 'a <- {x}; match a { x => {} x => {} }',
                    'a <- {x}; a <- {y}; match a { x => {} }']:
        strategy.write_text(invalid)
        reject(*named)

    # The guide supplies just the backend. Keep the same rule pin and reference:
    # the two equivalent graphs double the search, not the emitted program.
    guide = (ROOT / 'doc/pipeline.md').read_text().split('### Backend choices in the CLI\n', 1)[1]
    backend = guide.split('\n### ', 1)[0].split('```text\n', 1)[1].split('\n```', 1)[0] + '\n'
    strategy.write_text(backend + SYMBOLIC)
    search = (*named, '--bind', 'reach::right=stream')
    if 'more than 3 plans' not in reject(*search, '--max-plans', '3'):
        raise SystemExit('Backend choices did not count against the rule plan limit')
    for arm, limit, pins in [('split', '2', ('--bind', 'assembly=split')), ('fused', '4', ())]:
        result = formula(*search, *pins, '--max-plans', limit, '--save-selection', receipt)
        bindings = [['assembly', arm], *saved['bindings']]
        if json.loads(receipt.read_text()) != dict(saved, bindings=bindings):
            raise SystemExit(f'Unexpected backend selection for {arm}')
        if result['pipeline'] != selected['pipeline']:
            raise SystemExit(f'{arm} assembly changed the selected pipeline')
    replayed = formula(*replay_flags)
    if replayed != result or expand(replayed, 'pull', 'push') != reference:
        raise SystemExit('Backend replay changed the plan or expanded Rust')
    for invalid in [saved['bindings'], [['assembly', 'unknown'], *saved['bindings']]]:
        receipt.write_text(json.dumps(dict(saved, bindings=invalid)))
        reject(*replay_flags)

    # Pretty-printing alone doesn't type-check, link or execute the macro output.
    subprocess.run([*command, '-o', work / 'replay'], cwd=ROOT, check=True)
    subprocess.run([work / 'replay'], cwd=work, check=True)
    joint_selection(work / 'joint', outputs, compiler, backend)
    program_selection(work / 'joint', outputs, compiler, backend)
    target_selection(work, outputs, compiler)
    nested(work, outputs, expected)
    specialization(work, outputs)
    filter_edges(work, outputs)
    print(f'Identical numeric, direct, symbolic, editable and backend replay expansions ({len(reference)} bytes); swapped plan differs; '
          f'CPU closure returned {len(expected)} expected rows.')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('build_messages', type=Path)
    parser.add_argument('--order-policy', action='store_true',
                        help='also check an external order policy (requires the sibling MiniLinq build)')
    parser.add_argument('--application', type=Path, metavar='DIR',
                        help='compare Round implementations emitted by the application test into CQ_APPLICATION_DIR')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        outputs = artifacts(args.build_messages)
        if args.application:
            application(Path(tmp), outputs, args.application)
        verify(Path(tmp), outputs, args.order_policy)


if __name__ == '__main__':
    main()
