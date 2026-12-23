"""Check the MiniLinq pin and planning kernel boundaries across all workspaces."""
import json
from pathlib import Path
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = 'git+https://github.com/lian-project/mini-linq.git'

# Providers, compilers and applications may depend on these kernels, not vice versa.
KERNELS = {
    'cq-dependencies': set(),
    'cq-schedule': set(),
    'cq-schedule-graph': {'cq-schedule'},
    'cq-stage-schedule': {'cq-schedule', 'cq-schedule-graph'},
}
# Only the stage interpreter links MiniLinq, through its stage ABI.
STAGE_ABI = {
    'cq-stage-schedule': {'cq-stage'},
    'cq-stage': {'cq-syntax'},
    'cq-syntax': {'cq-evidence'},
}


def mini_linq(package):
    name, source = package['name'], package['source']
    return (name in ('mini-linq', 'gpu-relational-runtime') or name.startswith('cq-')
            or source == REPOSITORY or source.startswith((f'{REPOSITORY}?', f'{REPOSITORY}#')))


def check_kernel_edge(workspace, parent, dependency):
    if dependency['source'] is None:
        allowed = KERNELS
    elif mini_linq(dependency):
        allowed = STAGE_ABI
    else:
        return  # Ordinary third-party dependency.
    if dependency['name'] not in allowed.get(parent, ()):
        raise SystemExit(f"{workspace}: forbidden planning dependency: {parent} -> {dependency['name']}")


def check_kernels(workspace, data):
    packages = {p['id']: p for p in data['packages']}
    nodes = {n['id']: n for n in data['resolve']['nodes']}
    roots = [p for p in packages.values() if p['source'] is None and p['name'] in KERNELS]
    if workspace == '.':
        members = {packages[p]['name'] for p in data['workspace_members']}
        missing = KERNELS.keys() - members
        if missing:
            raise SystemExit(f'{workspace}: missing planning kernels: {sorted(missing)}')

    # Declarations include disabled options and other targets. Cargo's `name`
    # is the package, not its local alias. Test-only consumers are not shipped.
    for root in roots:
        for dep in root['dependencies']:
            if dep['kind'] != 'dev':
                check_kernel_edge(workspace, root['name'], dep)

    # Follow the actual package IDs too: patches and indirect dependencies
    # (including build scripts) must not pull the stock compiler back in.
    pending = [root['id'] for root in roots]
    visited = set()
    while pending:
        parent = pending.pop()
        if parent in visited:
            continue
        visited.add(parent)
        for edge in nodes[parent]['deps']:
            if any(kind['kind'] != 'dev' for kind in edge['dep_kinds']):
                child = edge['pkg']
                check_kernel_edge(workspace, packages[parent]['name'], packages[child])
                pending.append(child)


def check_solver():
    backends = {'cq-datalog-partition', 'cq-gpu-datalog-core', 'cq-lang-gpu',
                'cq-datalog-optimizations'}
    for features, forbidden in [
        ([], backends | {'cq-schedule', 'cq-schedule-graph'}),
        (['--features', 'providers'], backends),
    ]:
        tree = subprocess.check_output([
            'cargo', 'tree', '--locked', '-p', 'cq-cost', '--no-default-features', *features,
            '--edges', 'normal,build', '--prefix', 'none', '--format', '{p}',
        ], cwd=ROOT, text=True)
        leaked = forbidden.intersection(line.split()[0] for line in tree.splitlines() if line.strip())
        if leaked:
            mode = 'providers' if features else 'order solver'
            raise SystemExit(f'backend dependencies in {mode}: {sorted(leaked)}')


def main():
    with (ROOT / 'Cargo.toml').open('rb') as manifest:
        pin = tomllib.load(manifest)['workspace']['dependencies']['mini-linq']['rev']
    expected = f'{REPOSITORY}?rev={pin}#{pin}'
    for workspace in ('.', 'backends/gpu', 'applications/doop-full/planner'):
        data = json.loads(subprocess.check_output([
            'cargo', 'metadata', '--locked', '--format-version', '1',
            '--manifest-path', ROOT / workspace / 'Cargo.toml',
        ], cwd=ROOT))
        sources = set()
        for package in data['packages']:
            name, source = package['name'], package['source']
            if source is None:
                if not Path(package['manifest_path']).resolve().is_relative_to(ROOT):
                    raise SystemExit(f'{workspace}: external path dependency: {name}')
            elif mini_linq(package):
                sources.add(source)
        if sources != {expected}:
            raise SystemExit(f'{workspace}: expected {expected}, resolved {sorted(sources)}')
        check_kernels(workspace, data)
        print(f'{workspace}: MiniLinq {pin}')
    check_solver()


if __name__ == '__main__':
    main()
