"""Reject floating/ambiguous cache identities without any dependency checkout."""
import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location('dependency_revision',
    Path(__file__).with_name('dependency-revision.py'))
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


class DependencyRevisionTests(unittest.TestCase):
    def test_exact_git_pin(self):
        self.assertEqual(module.revision('mathlib', {'packages': [
            {'name': 'mathlib', 'type': 'git', 'rev': 'a' * 40}]}), 'a' * 40)

    def test_floating_missing_and_ambiguous_pins_are_rejected(self):
        entries = [[], [{'name': 'mathlib', 'type': 'path'}],
                   [{'name': 'mathlib', 'type': 'git', 'rev': 'main'}],
                   [{'name': 'mathlib', 'type': 'git', 'rev': 'a' * 40}] * 2]
        for packages in entries:
            with self.subTest(packages=packages), self.assertRaises(ValueError):
                module.revision('mathlib', {'packages': packages})
