"""Require a single pinned MiniLinq instance across host, planner and GPU builds."""
import json
from pathlib import Path
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = 'https://github.com/lian-project/mini-linq.git'


def main():
    with (ROOT / 'Cargo.toml').open('rb') as manifest:
        pin = tomllib.load(manifest)['workspace']['dependencies']['mini-linq']['rev']
    expected = f'git+{REPOSITORY}?rev={pin}#{pin}'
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
            elif name == 'mini-linq' or name.startswith('cq-') or name == 'gpu-relational-runtime':
                sources.add(source)
            elif source.startswith(f'git+{REPOSITORY}?'):
                sources.add(source)
        if sources != {expected}:
            raise SystemExit(f'{workspace}: expected {expected}, resolved {sorted(sources)}')
        print(f'{workspace}: MiniLinq {pin}')


if __name__ == '__main__':
    main()
