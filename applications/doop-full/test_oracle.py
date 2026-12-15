"""Use DOOP_PROGRAMS to point to the pinned verify/bench/programs checkout."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from contextlib import redirect_stderr
from io import StringIO

from oracle import compare, make_fixture


class OutputComparison(unittest.TestCase):
    def test_only_row_order_is_ignored(self):
        with tempfile.TemporaryDirectory() as tmp, redirect_stderr(StringIO()):
            a, b = (Path(tmp) / n for n in ('expected', 'actual'))
            a.mkdir()
            b.mkdir()
            row = b'[x, y]\t tail \n'
            (a / 'R.csv').write_bytes(row * 2 + b'\n')
            (b / 'R.csv').write_bytes(b'\n' + row * 2)
            self.assertTrue(compare(a, b))
            for changed in (row + b'\n', row * 2, row.replace(b', ', b',') * 2 + b'\n',
                            row.replace(b' \n', b'\n') * 2 + b'\n'):
                (b / 'R.csv').write_bytes(changed)
                self.assertFalse(compare(a, b))
            # GNU sort alone normalizes both files to exactly `a\nb\n`.
            (a / 'R.csv').write_bytes(b'a\nb')
            (b / 'R.csv').write_bytes(b'b\na')
            self.assertFalse(compare(a, b))
            (b / 'R.csv').write_bytes((a / 'R.csv').read_bytes())
            self.assertTrue(compare(a, b))
            (a / 'Empty.csv').touch()
            self.assertFalse(compare(a, b))
            (b / 'Empty.csv').touch()
            (b / 'Extra.csv').touch()
            self.assertFalse(compare(a, b))


class FixtureIntegration(unittest.TestCase):
    @unittest.skipUnless(shutil.which('souffle'), 'requires the Soufflé interpreter')
    def test_dispatch_points_to_and_ord(self):
        if 'DOOP_PROGRAMS' not in os.environ:
            self.skipTest('set DOOP_PROGRAMS to the pinned verify/bench/programs directory')
        programs = Path(os.environ['DOOP_PROGRAMS'])
        families = ('context-insensitive', '2-object-sensitive+heap', '2-call-site-sensitive+heap')
        with tempfile.TemporaryDirectory() as tmp:
            facts = Path(tmp) / 'facts'
            make_fixture(facts, fanout=3)
            for family in families:
                with self.subTest(family=family):
                    out = Path(tmp) / family
                    out.mkdir()
                    run = subprocess.run(['souffle', '-j1', '-w', '-F', facts, '-D', out,
                                          programs / (family + '.souffle-noplan.dl')],
                                         capture_output=True, text=True, timeout=40)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertNotIn('Error loading', run.stderr)

                    def rows(name):
                        return [r.split('\t') for r in (out / (name + '.csv')).read_text().splitlines()]

                    calls = rows('CallGraphEdge')
                    self.assertEqual({m for _, site, _, m in calls if site == 'callEcho'},
                                     {'<Tiny: Base echo(Base)>'})
                    virtual = [(site, ctx, m) for _, site, ctx, m in calls if site in ('callL', 'callR')]
                    self.assertEqual({(site, m) for site, _, m in virtual},
                                     {(site, '<Worker: Base self()>') for site in ('callL', 'callR')})
                    context_sensitive = family != 'context-insensitive'
                    self.assertEqual(len({ctx for _, ctx, _ in virtual}), 2 if context_sensitive else 1)
                    points = rows('VarPointsTo')
                    self.assertEqual({(v, h) for _, h, _, v in points if v in ('methodType', 'lookup')},
                                     {('methodType', '<method type ()Base>'),
                                      ('lookup', '<mock method handles lookup object for type Tiny>')})
                    self.assertEqual({(v, h) for _, h, _, v in points if v.startswith('dst')},
                                     {(f'dst{i}', h) for i in range(3) for h in
                                      (['worker/R'] if context_sensitive else ['worker/L', 'worker/R'])})
                    self.assertEqual({(v, h) for _, h, _, v in points if v in ('err0', 'err1')},
                                     {('err0', 'error/Z'), ('err1', 'error/Z')})
                    expected = {'worker/R'} if context_sensitive else {'worker/L', 'worker/R'}
                    self.assertEqual({h for _, h, _, v in points if v == 'fromRoot'}, expected)
                    self.assertEqual({h for _, h, f in rows('StaticFieldPointsTo')
                                      if f == '<Tiny: Base root>'}, expected)
                    if engines := os.environ.get('DOOP_ENGINES'):
                        actual = Path(tmp) / f'actual-{family}'
                        subprocess.run([Path(engines) / family, facts, actual], check=True, timeout=40)
                        self.assertTrue(compare(out, actual))


if __name__ == '__main__':
    unittest.main()
