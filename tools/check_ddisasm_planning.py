"""Check full generated DDisasm planning on the CPU, without loading a dataset.

    python3 tools/check_ddisasm_planning.py target/debug/cq-cost
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
GENERATED = ROOT / 'applications/ddisasm-full/src/generated.rs'
SEED = 'r_no_value_reg_limit_input'


def digest(value):
    canonical = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return 'sha256:' + hashlib.sha256(canonical).hexdigest()


def evidence(configuration):
    """Declare one missing-as-empty input and unit row prices; leave other sizes unknown."""
    domain = {'kind': 'signed_integer'}
    schema = {SEED: dict(semantics='set', columns={'c0': domain}, null_handling='reject',
                         set_certification='input_unique')}
    file = dict(role='data', missing_as_empty=True, content_hash=None, encoding_hash=digest(schema))
    manifest = dict(schema=schema, formulation='DDisasm', dictionaries={}, files={SEED: file},
                    loader_options=dict(hash_mode='typed-row-stream-v1', missing_files='empty'))
    dataset = dict(name='DDisasm planning fixture', date='2026-12-18', formulation='DDisasm',
                   manifest=manifest, hash=digest(manifest), schema_hash=digest(schema))

    def fact(name, unit, value):
        provenance = dict(producer='DDisasm fixture', method='declared empty seed and unit prices',
                          locator=Path(__file__).name)
        return dict(id=name, source='declared', claim='equal', unit=unit, value=value,
                    dataset_hash=dataset['hash'], provenance=provenance)

    relation = dict(scope='input', semantics='set', columns={'c0': dict(domain=domain)},
                    rows=fact('seed.rows', 'rows', 0))
    one = dict(numerator='1', denominator='1')
    cpu = dict(configuration_hash=configuration, unit='declared-row-work',
               build_per_row_h=fact('cpu.h', 'declared-row-work', one),
               merge_per_row_m=fact('cpu.m', 'declared-row-work', one))
    return json.dumps(dict(schema='mini-linq.planner-evidence.v1', dataset=dataset,
                           relations={SEED: relation}, targets={'cpu': cpu}))


def expansion(work, outputs, source, pipeline):
    # Expansion only: the fixture needs the actual Datalog inputs, not a
    # dataset, a word dictionary or a second build of the full application.
    from check_schedule_expansion import rustc
    program = work / 'ddisasm.rs'
    program.write_text(f'''#![recursion_limit = "4096"]
fn query<A, B, C>(facts: A, consts: B, words: C) {{
    let _ = cq_datalog::datalog! {{
        {pipeline.decode()}
        {source}
    }};
}}
''')
    command = rustc(outputs, program, 'cq_datalog', 'mini_linq', 'cq_storage')
    with tempfile.TemporaryFile() as expanded:
        subprocess.run([*command, '--crate-type=lib', '-Zunpretty=expanded', '--error-format=short'],
                       env={**os.environ, 'RUSTC_BOOTSTRAP': '1'}, cwd=ROOT, check=True, stdout=expanded)
        size = expanded.tell()
        expanded.seek(0)
        return size, hashlib.file_digest(expanded, 'sha256').hexdigest()


def verify(work, cost, messages):
    # Keep the full generated Source, not the Rust wrapper or its pipeline parameter.
    generated = GENERATED.read_text()
    start = generated.index('struct DdisasmFull;')
    source = generated[start:generated.index('\n    };', start)]
    with cost.open('rb') as binary:
        compiler = 'sha256:' + hashlib.file_digest(binary, 'sha256').hexdigest()

    def export(query):
        (work / 'query.dl').write_text(query)
        return subprocess.check_output([cost, 'export', '--language', 'datalog', '--source', 'query.dl',
                                        '--compiler-hash', compiler, '--out', 'plans.json'],
                                       cwd=work, text=True).strip()

    # Ask this binary for the exact target identity before binding its prices.
    export(source)
    configuration = json.loads((work / 'plans.json').read_bytes())['record']['identity']['configuration_hash']
    facts = evidence(configuration)
    (work / 'facts.json').write_text(facts)
    binding = f'declared_evidence r##"{facts}"## {{ {SEED} = "{SEED}" full [c0="c0"]; }}'
    identity = export(source.replace('output ', binding + '\n        output ', 1))
    explore = ('--explore', 'delivery:0')

    def plan(name, *flags):
        pipeline = work / f'{name}.rs'
        subprocess.run([cost, 'plan', '--plans', 'plans.json', '--evidence', 'facts.json',
                        '--expected-input-hash', identity, '--phased', '0', '--out', 'report.json',
                        '--pipeline', pipeline, *flags], cwd=work, check=True)
        return pipeline.read_bytes()

    def select(name, *flags):
        receipt = work / f'{name}.json'
        pipeline = plan(name, *explore, '--save-selection', receipt, *flags)
        saved = json.loads(receipt.read_bytes())
        report = json.loads((work / 'report.json').read_bytes())
        model = report['serial']['0']['delivery']
        if model not in ('pull', 'push') or saved['bindings'] != [['delivery:0', model]]:
            raise SystemExit(f'{name}: selection disagrees with delivery {model}: {saved}')
        # The receipt hashes the residual, not publish()'s final newline.
        residual = report['pipeline'].encode()
        if pipeline != residual + b'\n' or saved['input_hash'] != identity or (
                saved['pipeline_hash'] != 'sha256:' + hashlib.sha256(residual).hexdigest()):
            raise SystemExit(f'{name}: receipt does not identify the exported input and emitted pipeline: {saved}')
        rules = [h['origin'] for h in report['report']['holes'] if h['origin']['kind'] == 'rule']
        if len({o['source_rule'] for o in rules}) != source.count(' :- ') or not any(o['original_delta'] is not None for o in rules):
            raise SystemExit(f'{name}: expected every generated rule and recursive variants')
        return model, pipeline

    model, automatic = select('auto', '--max-plans', '2')
    manual, tuned = select('tuned', '--bind', 'delivery:0=push', '--max-plans', '1',
                           '--save-schedule', 'editable.dl')
    if manual != 'push' or (automatic == tuned) != (model == manual):
        raise SystemExit('Tuning delivery:0 did not produce the corresponding pipeline')
    if plan('replay', *explore, '--replay-selection', 'tuned.json') != tuned:
        raise SystemExit('Exact DDisasm selection replay changed the pipeline')
    direct = plan('replan', '--schedule', 'editable.dl')
    if direct != tuned:
        raise SystemExit('Replanning the editable DDisasm schedule changed the pipeline')
    if messages:
        from check_schedule_expansion import artifacts
        outputs = artifacts(messages)
        if outputs['cq-cost'].resolve() != cost:
            raise SystemExit('Expansion must use the same build as the planner')
        size, digest = expansion(work, outputs, source, tuned)
        if (size, digest) != expansion(work, outputs, source, direct):
            raise SystemExit('DDisasm physical search and fixed schedule produced different Rust')
        print(f'DDisasm: identical expanded Rust ({size} bytes, sha256:{digest}).')
    print(f"DDisasm: {source.count(' :- ')} rules, delivery:0 auto={model}, tuned={manual}; "
          f'exact replay and editable replan match all {len(tuned)} pipeline bytes.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('cq_cost', type=Path)
    parser.add_argument('--build-messages', type=Path, help='compare expanded Rust using the schedule-check build')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        verify(Path(tmp), args.cq_cost.resolve(), args.build_messages)
