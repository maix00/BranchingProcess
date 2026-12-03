"""Check cache writer isolation and post-verification persistence without a CI VM."""

import os
from pathlib import Path
import re
import subprocess
import tempfile
import textwrap
import unittest

ROOT = Path(__file__).resolve().parents[1]
ACTION = ROOT / '.github/actions/prepare-lean/action.yml'


class WorkspaceCacheTests(unittest.TestCase):
    def test_cache_keys_separate_writers_and_prioritize_same_source_required_build(self):
        source = ACTION.read_text()
        script = textwrap.dedent(re.search(r'      run: \|\n(.*?)(?=    - name:)', source, re.S)[1])
        outputs = {}
        with tempfile.TemporaryDirectory() as directory:
            for category in ['required', 'advisory']:
                output = Path(directory) / category
                env = dict(os.environ, CACHE_CATEGORY=category, TOOLCHAIN_HASH='toolchain',
                           MANIFEST_HASH='manifest', RUNNER_OS='Linux', RUNNER_ARCH='X64',
                           GITHUB_SHA='a' * 40, SOURCE_SHA='', GITHUB_OUTPUT=str(output))
                subprocess.run(['bash', '-c', script], cwd=ROOT, env=env, check=True, capture_output=True)
                outputs[category] = output.read_text().splitlines()
        required_key = outputs['required'][0].removeprefix('key=')
        advisory_key = outputs['advisory'][0].removeprefix('key=')
        self.assertNotEqual(required_key, advisory_key)
        self.assertIn('-required-', required_key)
        self.assertIn('-advisory-', advisory_key)
        self.assertEqual(outputs['advisory'][2], required_key)
        self.assertTrue(required_key.endswith('-' + 'a' * 40))

    def test_cache_key_can_target_the_exact_workflow_run_source(self):
        source = ACTION.read_text()
        script = textwrap.dedent(re.search(r'      run: \|\n(.*?)(?=    - name:)', source, re.S)[1])
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'cache-key'
            env = dict(os.environ, CACHE_CATEGORY='required', TOOLCHAIN_HASH='toolchain',
                       MANIFEST_HASH='manifest', RUNNER_OS='Linux', RUNNER_ARCH='X64',
                       GITHUB_SHA='workflow-run-default-branch-sha', SOURCE_SHA='a' * 40,
                       GITHUB_OUTPUT=str(output))
            subprocess.run(['bash', '-c', script], cwd=ROOT, env=env, check=True, capture_output=True)
            self.assertTrue(output.read_text().splitlines()[0].endswith('-' + 'a' * 40))

    def test_cache_key_rejects_non_commit_source_identifiers(self):
        source = ACTION.read_text()
        script = textwrap.dedent(re.search(r'      run: \|\n(.*?)(?=    - name:)', source, re.S)[1])
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'cache-key'
            env = dict(os.environ, CACHE_CATEGORY='required', TOOLCHAIN_HASH='toolchain',
                       MANIFEST_HASH='manifest', RUNNER_OS='Linux', RUNNER_ARCH='X64',
                       GITHUB_SHA='a' * 40, SOURCE_SHA='not-a-sha', GITHUB_OUTPUT=str(output))
            result = subprocess.run(['bash', '-c', script], cwd=ROOT, env=env, capture_output=True)
            self.assertNotEqual(result.returncode, 0)

    def test_early_lean_action_cache_save_is_disabled(self):
        source = ACTION.read_text()
        self.assertIn('use-github-cache: false', source)
        self.assertNotIn('actions/cache/save@', source)
        self.assertIn('dependency-revision.py mathlib', source)
        self.assertIn('dependency-revision.py BrownianMotion', source)

    def test_git_dependency_checkouts_precede_separate_build_cache_restore(self):
        action = ACTION.read_text()
        self.assertLess(action.index('Restore completed workspace build'),
                        action.index('Materialize pinned Git dependencies'))
        self.assertIn('run: lake env true', action)
        for file in ['build.yml']:
            source = (ROOT / '.github/workflows' / file).read_text()
            self.assertNotRegex(source, r'with:[ \t]*\n[ \t]*- ',
                                'checkout must not retain an empty with block')
            self.assertNotIn('submodules: recursive', source)
            self.assertNotIn('Vendor/', source)
            self.assertLess(source.index('name: Prepare pinned Lean workspace'),
                            source.index('name: Identify the pinned Mathlib revision'))

    def test_workflows_save_verified_workspaces_after_their_checks(self):
        for file, check_name, category in [
            ('build.yml', 'Unified required checks', 'required'),
        ]:
            with self.subTest(workflow=file):
                source = (ROOT / '.github/workflows' / file).read_text()
                self.assertIn('uses: ./.github/actions/prepare-lean', source)
                self.assertIn(f'category: {category}', source)
                self.assertLess(source.index(check_name), source.index('uses: actions/cache/save@v5'))
                self.assertIn("steps.checks.outcome == 'success'", source)
                self.assertIn('key: ${{ steps.workspace.outputs.cache-key }}', source)


if __name__ == '__main__':
    unittest.main()
