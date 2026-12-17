import subprocess
import sys
import unittest
from pathlib import Path


class PlanningOptions(unittest.TestCase):
    def reject(self, *options):
        result = subprocess.run(
            [sys.executable, '-B', Path(__file__).with_name('translate.py'),
             'checkout', 'context-insensitive', 'out', *options],
            text=True, capture_output=True)
        self.assertEqual(result.returncode, 2, result.stderr)
        return result.stderr

    def test_profile_cannot_be_silently_ignored(self):
        for mode in ([], ['--planner-source', 'stage.dl'], ['--manual-gpu']):
            with self.subTest(mode=mode):
                error = self.reject('--gpu', *mode, '--profile', 'profile.json')
                self.assertIn('--profile requires --advice', error)

    def test_schedule_requires_checked_gpu_advice(self):
        for mode in ([], ['--planner-source', 'stage.dl'], ['--manual-gpu']):
            with self.subTest(mode=mode):
                error = self.reject('--gpu', *mode, '--schedule', 'strategy.dl')
                self.assertIn('--schedule requires --advice', error)
        error = self.reject('--advice', 'plans', 'facts', 'hash', '--schedule', 'strategy.dl',
                            '--bind', 'left=stream', '--bind', 'right=pull')
        self.assertIn('require --gpu', error)

    def test_strategy_options_do_not_mix(self):
        advice = ['--gpu', '--advice', 'plans', 'facts', 'hash', '--tuning', 'constraints.json']
        self.assertIn('not allowed with argument --tuning', self.reject(*advice, '--schedule', 's.dl'))
        self.assertIn('--bind requires --schedule', self.reject(*advice, '--bind', 'left=stream'))

    def test_profile_does_not_bypass_gpu_requirement(self):
        error = self.reject('--advice', 'plans', 'facts', 'hash', '--profile', 'profile.json')
        self.assertIn('require --gpu', error)

    def test_resident_inputs_require_an_ordinary_gpu_program(self):
        self.assertIn('--resident-inputs requires --gpu', self.reject('--resident-inputs'))
        for mode in (['--baseline'], ['--manual-gpu'], ['--planner-source', 'stage.dl'],
                     ['--advice', 'plans', 'facts', 'hash']):
            with self.subTest(mode=mode):
                error = self.reject('--gpu', '--resident-inputs', *mode)
                self.assertIn('not allowed with argument --resident-inputs', error)

    def test_parallel_host_cannot_be_silently_disabled(self):
        error = self.reject('--baseline', '--parallel-host')
        self.assertIn('--parallel-host requires rule rewrites', error)

    def test_manual_overrides_cannot_mix_with_planning(self):
        for mode in (['--advice', 'plans', 'facts', 'hash'], ['--planner-source', 'stage.dl']):
            with self.subTest(mode=mode):
                error = self.reject('--gpu', '--manual-gpu', '--values16', *mode)
                self.assertIn('not allowed with argument --manual-gpu', error)


if __name__ == '__main__':
    unittest.main()
