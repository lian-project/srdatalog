#!/usr/bin/env python3
"""Build raw DOOP input facts or compare complete Soufflé output directories."""
import argparse
import mmap
import os
import re
import subprocess
import sys
import tempfile
from itertools import zip_longest
from pathlib import Path


# Union of the .input filenames (including optimized-away relations) in the
# pinned verify/bench/programs/*.souffle-noplan.dl. No source checkout needed.
_INPUTS = """
ActualParam AnnotationElement ApplicationClass ApplicationPackage ArrayAllocation
ArrayInsnIndex ArrayNumIndex ArrayType AssignBinop AssignCast AssignCastNull
AssignCastNumConstant AssignHeapAllocation AssignInstanceOf AssignLocal AssignNull
AssignNumConstant AssignOperFrom AssignOperFromConstant AssignPhantomInvoke AssignReturnValue
AssignUnop BootstrapParam BreakpointStmt Class-Artifact ClassHeap ClassModifier ClassType
ComponentType DirectSuperclass DirectSuperinterface DummyIfVar DynamicMethodInvocation
DynamicMethodInvocation-ParamType EmptyArray EnterMonitor ExceptionHandler
ExceptionHandler-FormalParam ExceptionHandler-Previous ExitMonitor Field Field-Annotation
Field-Modifier FormalParam Goto If IfConstant IfVar InterfaceType KeepClass KeepClassMembers
KeepClassesWithMembers KeepMethod LoadArrayIndex LoadInstanceField LoadStaticField
LookupSwitch LookupSwitch-Default LookupSwitch-Target MainClass Method Method-Annotation
Method-DeclaresException Method-Modifier MethodHandleConstant MethodInvocation-Line
MethodTypeConstant MethodTypeConstantParam NativeLibEntryPoint NativeMethodId
NativeMethodTypeCandidate NativeNameCandidate NativeReturnVar NativeXRef NormalHeap
NumConstantRaw OperatorAt Param-Annotation PhantomBasedMethod PhantomMethod PhantomType
PolymorphicInvocation Properties Return ReturnVoid RootCodeElement SpecialMethodInvocation
StaticMethodInvocation StoreArrayIndex StoreInstanceField StoreStaticField StringConstant
StringRaw SuperMethodInvocation TableSwitch TableSwitch-Default TableSwitch-Target ThisVar
Throw ThrowNull Type-Annotation UnsupportedInstruction Var-DeclaringMethod Var-SimpleName
Var-Type VirtualMethodInvocation XMLNode XMLNodeAttribute XMLNodeData
""".split()


def make_fixture(path: Path, fanout: int = 0) -> None:
    """Write one small Java program's fact database, including empty input files."""
    main = '<Tiny: void main(java.lang.String[])>'
    echo = '<Tiny: Base echo(Base)>'
    boot = '<Tiny: java.lang.invoke.CallSite boot(java.lang.invoke.MethodHandles$Lookup,java.lang.String,java.lang.invoke.MethodType)>'
    base = '<Base: Base self()>'
    impl = '<Worker: Base self()>'
    link = '<Base: Base link>'
    root = '<Tiny: Base root>'
    obj = 'java.lang.Object'
    classes = ('Tiny', 'Base', 'Worker', 'TinyError', 'java.lang.Throwable', 'java.lang.String', obj)
    variables = {
        main: {'args': 'java.lang.String[]', 'left': 'Base', 'right': 'Base',
               'leftResult': 'Base', 'rightResult': 'Base', 'echoResult': 'Base',
               'linked': 'Base', 'fromRoot': 'Base', 'err0': 'TinyError', 'err1': 'TinyError'},
        impl: {'selfThis': 'Worker'}, echo: {'arg': 'Base'},
        boot: {'lookup': 'java.lang.invoke.MethodHandles$Lookup', 'name': 'java.lang.String',
               'methodType': 'java.lang.invoke.MethodType'},
    }
    facts = {
        'MainClass': [('Tiny',)], 'ApplicationClass': [(c,) for c in classes[:4]],
        'ClassType': [(c,) for c in classes], 'ClassModifier': [('abstract', 'Base')],
        'DirectSuperclass': [('Tiny', obj), ('Base', obj), ('Worker', 'Base'),
                             ('TinyError', 'java.lang.Throwable'), ('java.lang.Throwable', obj),
                             ('java.lang.String', obj)],
        'ArrayType': [('java.lang.String[]',)], 'ComponentType': [('java.lang.String[]', 'java.lang.String')],
        'Method': [(main, 'main', 'java.lang.String[]', 'Tiny', 'void', '([Ljava/lang/String;)V', 1),
                   (base, 'self', '', 'Base', 'Base', '()LBase;', 0),
                   (impl, 'self', '', 'Worker', 'Base', '()LBase;', 0),
                   (echo, 'echo', 'Base', 'Tiny', 'Base', '(LBase;)LBase;', 1),
                   (boot, 'boot', ','.join(variables[boot].values()), 'Tiny', 'java.lang.invoke.CallSite',
                    '(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/String;Ljava/lang/invoke/MethodType;)Ljava/lang/invoke/CallSite;', 3)],
        'Method-Modifier': [('public', main), ('static', main), ('public', base), ('abstract', base),
                            ('public', impl), ('static', echo), ('static', boot)],
        'ThisVar': [(impl, 'selfThis')],
        'FormalParam': [(0, main, 'args'), (0, echo, 'arg'), (0, boot, 'lookup'),
                        (1, boot, 'name'), (2, boot, 'methodType')],
        # Bootstrap parameter 2 needs a constructed method type. Parameter 0
        # then needs a second string whose demand depends on that first answer.
        'DynamicMethodInvocation': [('dyn', 10, boot, 'get', 'Base', 0, '', 6, main)],
        'Var-Type': [(v, t) for vs in variables.values() for v, t in vs.items()],
        'Var-DeclaringMethod': [(v, m) for m, vs in variables.items() for v in vs],
        # Two ordinary, unmerged receivers, plus two exception heaps of the same type.
        # The exception order in NormalHeap differs from BOTH lexical order and
        # AssignHeapAllocation order, to exercise min ord(heap) rather than min(heap).
        'NormalHeap': [('worker/L', 'Worker'), ('worker/R', 'Worker'),
                       ('error/Z', 'TinyError'), ('error/A', 'TinyError')],
        'AssignHeapAllocation': [('newLeft', 0, 'worker/L', 'left', main, 1),
                                 ('newRight', 1, 'worker/R', 'right', main, 2),
                                 ('newErrA', 2, 'error/A', 'err0', main, 3),
                                 ('newErrZ', 3, 'error/Z', 'err1', main, 4)],
        'VirtualMethodInvocation': [('callL', 4, base, 'left', main), ('callR', 5, base, 'right', main)],
        'StaticMethodInvocation': [('callEcho', 6, echo, main)],
        'ActualParam': [(0, 'callEcho', 'leftResult')],
        'AssignReturnValue': [('callL', 'leftResult'), ('callR', 'rightResult'), ('callEcho', 'echoResult')],
        'Return': [('returnSelf', 0, 'selfThis', impl), ('returnArg', 0, 'arg', echo)],
        'ReturnVoid': [('done', 11, main)],
        'Field': [(link, 'Base', 'link', 'Base'), (root, 'Tiny', 'root', 'Base')],
        'Field-Modifier': [('static', root)],
        'StoreInstanceField': [('storeLink', 7, 'rightResult', 'echoResult', link, main)],
        'LoadInstanceField': [('loadLink', 8, 'linked', 'left', link, main)],
        'StoreStaticField': [('storeRoot', 9, 'linked', root, main)],
        'LoadStaticField': [('loadRoot', 10, 'fromRoot', root, main)],
    }
    # Distinct sources and targets on a single hot field. The join of
    # load/store locations has fanout² witnesses, but only O(fanout) answers.
    if fanout < 0:
        raise ValueError('fanout must be nonnegative')
    for i in range(fanout):
        src, dst = f'src{i}', f'dst{i}'
        for v in (src, dst):
            facts['Var-Type'].append((v, 'Base'))
            facts['Var-DeclaringMethod'].append((v, main))
        at = 12 + 3 * i
        facts.setdefault('AssignLocal', []).append((f'copy{i}', at, 'right', src, main))
        facts['StoreInstanceField'].append((f'write{i}', at + 1, src, 'left', link, main))
        facts['LoadInstanceField'].append((f'read{i}', at + 2, dst, 'left', link, main))
    path.mkdir(parents=True, exist_ok=True)
    for name in _INPUTS:
        with (path / (name + '.facts')).open('w', encoding='utf-8', newline='\n') as out:
            for row in facts.get(name, ()):
                out.write('\t'.join(map(str, row)) + '\n')


def ycsb_slice(source: Path, dest: Path):
    """A bounded differential input, not a complete Cassandra benchmark.

    Include the YCSB package and a few JDK roots. The cached corpus does
    not ship the five keep-root files; the slice defines those to be empty
    if absent. Never fill missing files in an actual analysis directory.
    """
    if dest.exists():
        raise ValueError(f'refusing to overwrite an existing directory: {dest}')
    roots = {'KeepClass', 'KeepClassMembers', 'KeepClassesWithMembers', 'KeepMethod', 'RootCodeElement'}
    jdk = re.compile(rb'java\.lang\.(Object|String|String\[\]|Throwable)(\s|$)')
    dest.mkdir(parents=True)
    for name in _INPUTS:
        path = source / (name + '.facts')
        with (dest / path.name).open('wb') as out:
            if name in roots and not path.exists():
                continue
            with path.open('rb') as rows:
                out.writelines(row for row in rows if b'site.ycsb' in row or jdk.match(row))


def symbol_plan(path: Path) -> tuple[list[str], list[str]]:
    """Get input execution order and initial symbols of the compiled Soufflé program.

    Both commands only translate the program; no .facts or result relations are
    consulted. The interpreter may assign different IDs to its string literals.
    """
    def run(*opts):
        return subprocess.run(['souffle', '-j1', '-w', *opts, path], check=True,
                              capture_output=True)

    ram = run('--show=initial-ram').stdout
    routines, sep, main = ram.partition(b'\n BEGIN MAIN\n')
    if not sep:
        raise ValueError('missing main input schedule in Soufflé RAM')
    # An SCC's subroutine name need not be the name of its input relation.
    loads = {}
    for name, body in re.findall(rb'^ SUBROUTINE (\S+)\n(.*?)^ END SUBROUTINE$', routines, re.M | re.S):
        loads[name] = re.findall(rb'^ +IO (\S+) \([^\n]*,operation="input"[,)]', body, re.M)
    inputs = [name.decode() for call in re.findall(rb'^ +CALL stratum_(\S+)$', main, re.M)
              for name in loads[call]]
    with tempfile.TemporaryDirectory() as tmp:
        cpp = Path(tmp) / 'analysis.cpp'
        run('-g', cpp)
        # Parse the generated initializer, not an approximation from AST
        # traversal. C++ raw-string contents are literal, including whitespace.
        with cpp.open('rb') as src, mmap.mmap(src.fileno(), 0, access=mmap.ACCESS_READ) as code:
            start = re.search(rb'^symTable\(\{', code, re.M)
            if start is None:
                raise ValueError('missing generated Soufflé symTable initializer')
            literal = re.compile(rb'\s*R"([^ ()"\\\s]{0,16})\((.*?)\)\1",', re.S)
            pos = start.end()
            symbols = []
            while (match := literal.match(code, pos)) is not None:
                symbols.append(match[2].decode())
                pos = match.end()
            if not re.compile(rb'\s*\}\),').match(code, pos):
                raise ValueError('unrecognized literal in generated Soufflé symTable')
    return inputs, symbols


def _unterminated_row(path: Path):
    """GNU sort appends a missing last LF; preserve the identity of that row."""
    with path.open('rb') as src:
        end = src.seek(0, os.SEEK_END)
        if not end:
            return None
        src.seek(end - 1)
        if src.read(1) == b'\n':
            return None
        while end:
            start = max(0, end - 8192)
            src.seek(start)
            i = src.read(end - start).rfind(b'\n')
            if i >= 0:
                src.seek(start + i + 1)
                return src.read()
            end = start
        src.seek(0)
        return src.read()


def _sort(path, dest):
    subprocess.run(['sort', '--parallel=1', '-S', '32M', '--', path], stdout=dest,
                   env={**os.environ, 'LC_ALL': 'C'}, check=True)
    dest.seek(0)


def compare(expected: Path, actual: Path) -> bool:
    """Compare all .csv files, ignoring row order only. Report differences to stderr."""
    def csvs(directory):
        return {p.name for p in directory.iterdir() if p.is_file() and p.suffix == '.csv'}

    want, got = csvs(expected), csvs(actual)
    if not want:
        raise ValueError(f'no reference .csv files in {expected}')
    for name in sorted(want - got):
        print(f'missing file: {name}', file=sys.stderr)
    for name in sorted(got - want):
        print(f'unexpected file: {name}', file=sys.stderr)
    ok = want == got
    for name in sorted(want & got):
        ref, ours = expected / name, actual / name
        if _unterminated_row(ref) != _unterminated_row(ours):
            print(f'{name}: unterminated final row differs', file=sys.stderr)
            ok = False
            continue
        if not ref.stat().st_size and not ours.stat().st_size:
            continue
        # C byte collation, duplicates retained, memory bounded even for the
        # large points-to outputs. Check both sort exits before comparing.
        with tempfile.TemporaryFile() as src, tempfile.TemporaryFile() as dst:
            _sort(ref, src)
            _sort(ours, dst)
            for i, (a, b) in enumerate(zip_longest(src, dst), 1):
                if a != b:
                    print(f'{name}: sorted row {i}: expected {a!r}, got {b!r}', file=sys.stderr)
                    ok = False
                    break
    return ok


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(required=True, dest='command')
    fixture = commands.add_parser('fixture')
    fixture.add_argument('dir', type=Path)
    fixture.add_argument('--fanout', type=int, default=0)
    subset = commands.add_parser('ycsb-slice')
    subset.add_argument('source', type=Path)
    subset.add_argument('dest', type=Path)
    cmp = commands.add_parser('compare')
    cmp.add_argument('expected', type=Path)
    cmp.add_argument('actual', type=Path)
    args = cli.parse_args()
    try:
        if args.command == 'fixture':
            make_fixture(args.dir, args.fanout)
            return 0
        if args.command == 'ycsb-slice':
            ycsb_slice(args.source, args.dest)
            return 0
        return 0 if compare(args.expected, args.actual) else 1
    except (ValueError, OSError, subprocess.CalledProcessError) as e:
        cli.exit(2, f'{cli.prog}: {e}\n')


if __name__ == '__main__':
    raise SystemExit(main())
