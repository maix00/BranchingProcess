#!/usr/bin/env python3
"""Windows compatibility tests for the verified-check tooling.

These tests do not run Lean. They pin the three platform properties the Windows
port needs: the check driver imports without the POSIX-only `resource` module,
Lake target names use dots on every platform, and the lint-style driver keeps
every module while staying below the Windows command-line limit.
"""

from importlib import util
from pathlib import Path, PurePosixPath, PureWindowsPath
import subprocess
import sys
import unittest


SCRIPTS = Path(__file__).resolve().parent


def load(name: str, filename: str):
    """Import a dashed script filename as a module object."""
    spec = util.spec_from_file_location(name, SCRIPTS / filename)
    module = util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class CheckDriverTests(unittest.TestCase):
    def test_help_succeeds_without_resource_module(self):
        """`--help` imports the driver, which used to fail on Windows at `import resource`."""
        result = subprocess.run(
            [sys.executable, str(SCRIPTS / 'check.py'), '--help'],
            capture_output=True, text=True,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('usage', result.stdout.lower())

    def test_unavailable_cpu_time_is_labeled_not_invented(self):
        check = load('check_driver', 'check.py')
        self.assertEqual(check.child_cpu_seconds() is None, check.resource is None)
        if check.resource is None:
            text = check.format_child_cpu(None)
            self.assertIn('unavailable', text)
            self.assertNotIn('0.00s', text)


class TestRunnerTests(unittest.TestCase):
    def test_target_names_are_dotted_on_every_platform(self):
        runner = load('test_runner', 'run-all-lean-tests.py')
        for path in (PurePosixPath('BranchingProcessTest/Branching/Line.lean'),
                     PureWindowsPath(r'BranchingProcessTest\Branching\Line.lean'),
                     Path('BranchingProcessTest/Branching/Line.lean')):
            name = runner.module_name(path)
            self.assertEqual(name, 'BranchingProcessTest.Branching.Line')
            self.assertNotIn('\\', name)
            self.assertNotIn('/', name)
            self.assertNotIn('.lean', name)


class LintStyleTests(unittest.TestCase):
    def setUp(self):
        self.lint = load('lint_style', 'run-mathlib-lint-style.py')

    def test_batches_cover_every_module_exactly_once(self):
        modules = self.lint.project_modules()
        self.assertTrue(modules)
        groups = self.lint.batches(modules, budget=24000)
        self.assertEqual([m for group in groups for m in group], modules)
        self.assertEqual(len(set(id(g) for g in groups)), len(groups))

    def test_batches_respect_the_command_line_budget(self):
        modules = self.lint.project_modules()
        for budget in (500, 24000):
            for group in self.lint.batches(modules, budget=budget):
                self.assertLessEqual(len(' '.join(group)), budget)

    def test_single_module_stays_in_one_batch(self):
        self.assertEqual(self.lint.batches(['BranchProc.lean']), [['BranchProc.lean']])


if __name__ == '__main__':
    unittest.main()
