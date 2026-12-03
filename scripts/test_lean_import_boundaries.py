import importlib.util
from pathlib import Path
import tempfile
import unittest


SCRIPTS = Path(__file__).resolve().parent


def load_script(name: str, filename: str):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / filename)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"could not load {filename}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


imports = load_script("lean_import_check", "check-lean-import-boundaries.py")
axioms = load_script("lean_axiom_check", "check-lean-axioms.py")


class ImportBoundaryCheckTests(unittest.TestCase):
    def test_vendor_and_cache_trees_are_not_parsed_but_external_edges_remain(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            owned = root / 'BranchProc/Probability/Owned.lean'
            owned.parent.mkdir(parents=True)
            owned.write_text('module\nimport Mathlib.Foo\n')
            for folder in ['Vendor/Dependency', '.lake/packages/Dependency', '.git/cache']:
                bad = root / folder / 'Broken.lean'
                bad.parent.mkdir(parents=True)
                bad.write_text('module\nimport\n')
            graph, issues = imports.load_import_graph(root)
        self.assertEqual(issues, [])
        self.assertEqual(graph, {'BranchProc.Probability.Owned': ['Mathlib.Foo']})

    def test_advisory_header_failure_is_not_a_required_parse_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            required = root / 'BranchProc/Probability/Valid.lean'
            advisory = root / 'LiteratureProofTest/Citation/Broken.lean'
            required.parent.mkdir(parents=True)
            advisory.parent.mkdir(parents=True)
            required.write_text('module\n')
            advisory.write_text('module\nimport\n')
            graph, issues = imports.load_import_graph(root)
            self.assertIn('BranchProc.Probability.Valid', graph)
            self.assertEqual(issues, [])
            self.assertNotIn('LiteratureProofTest.Citation.Broken', graph)
            _, advisory_issues = imports.load_import_graph(root, include_advisory=True)
            self.assertTrue(advisory_issues)

    def test_required_modules_cannot_import_advisory_proofs(self):
        graph = {
            'BranchProc.Probability.Example': ["LiteratureProofTest.Citation.Result"],
            "BranchingProcessTest.Example": ["LiteratureProofTest.Citation.Result"],
            "LiteratureProofTest.Citation.Result": ['BranchProc.Probability.Generic'],
        }
        issues = imports.inspect_literature_test_boundaries(graph)
        self.assertEqual(len(issues), 2)
        self.assertTrue(all("Required module" in issue for issue in issues))

    def test_feedback_module_stems_are_forbidden(self):
        for name in (
            'BranchProc.Probability.Process.Stable.SmallDeviation.Blocks.Lower.FeedbackEntrance',
            'BranchProc.Probability.Process.Stable.SmallDeviation.Blocks.Lower.FeedbackTube',
            'BranchProc.Probability.Process.Stable.SmallDeviation.Blocks.Lower.FeedbackProbability',
        ):
            with self.subTest(name=name):
                self.assertIsNotNone(imports.forbidden_import_reason(name))

    def test_finite_time_entrance_is_allowed(self):
        self.assertIsNone(imports.forbidden_import_reason(
            'BranchProc.Probability.Process.Stable.SmallDeviation.Blocks.Lower.Entrance.FiniteTime'
        ))

    def test_unit_time_all_indices_entrance_is_forbidden(self):
        self.assertIsNotNone(imports.forbidden_import_reason(
            'BranchProc.Probability.Process.Stable.SmallDeviation.Blocks.ShiftComparison.AllIndices'
        ))

    def test_escape_rate_layers_are_public_entries(self):
        for name in (
            'BranchProc.Probability.Process.Stable.Corridor.Law',
            'BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Basic',
            'BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Corridor',
            'BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Endpoint',
            'BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Law',
        ):
            with self.subTest(name=name):
                self.assertIn(name, imports.ENTRY_MODULES)

    def test_subtree_rule_and_import_parser(self):
        self.assertIsNotNone(imports.forbidden_import_reason(
            'BranchProc.Probability.Process.Path.Skorokhod.Corridor.Support.Dense'
        ))
        self.assertEqual(
            imports.imported_modules(
                "module\n"
                "public import Baz.Quux\n"
                "meta import Meta.Module\n"
                "public meta import PublicMeta.Module\n"
                "import all Private.Module\n"
                "import\n  Multiline.Module\n"
                "/- outer comment\n"
                "import No.Block\n"
                "/- nested public meta import No.Nested -/\n"
                "-/\n"
                "import Actual.Module -- import No.Parse\n"
            ),
            [
                "Baz.Quux",
                "Meta.Module",
                "PublicMeta.Module",
                "Private.Module",
                "Multiline.Module",
                "Actual.Module",
            ],
        )

    def test_import_parser_rejects_incomplete_import(self):
        with self.assertRaises(imports.ImportParseError):
            imports.imported_modules("module\npublic meta import all\n")

    def test_lean_parser_reports_module_system_header(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with_module = root / "WithModule.lean"
            without_module = root / "WithoutModule.lean"
            with_module.write_text("module\npublic import Foo.Bar\n")
            without_module.write_text("import Foo.Bar\n")
            flags, issues = imports.parse_module_headers_from_paths(
                [with_module, without_module]
            )
        self.assertEqual(issues, [])
        self.assertTrue(flags[with_module.resolve()])
        self.assertFalse(flags[without_module.resolve()])

    def test_required_production_modules_use_module_header(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for module in imports.MODULE_SYSTEM_REQUIRED_MODULES:
                path = imports.source_path(module, root)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("module\nimport Foo.Bar\n")
            missing = imports.source_path(imports.MODULE_SYSTEM_REQUIRED_MODULES[-1], root)
            missing.write_text("import Foo.Bar\n")
            count, issues = imports.inspect_required_module_headers(root)
        self.assertEqual(count, len(imports.MODULE_SYSTEM_REQUIRED_MODULES))
        self.assertEqual(len(issues), 1)
        self.assertIn(str(missing.relative_to(root)), issues[0])

    def test_same_line_extra_module_name_is_not_an_import(self):
        # Lean's grammar allows one module identifier per import command. A second
        # identifier is an invalid command, so the dependency parser must not
        # invent a second edge from it.
        self.assertEqual(
            imports.imported_modules("import Foo.Bar Extra.Module\n"),
            ["Foo.Bar"],
        )

    def test_missing_entry_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            counts, issues = imports.inspect_entries(
                ["Public.Entry"], Path(directory)
            )
        self.assertFalse(counts)
        self.assertTrue(any("missing public entry module" in issue for issue in issues))

    def test_entry_graph_checks_transitive_imports(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            entry = root / "Public" / "Entry.lean"
            dep = root / "Public" / "Dep.lean"
            entry.parent.mkdir(parents=True)
            entry.write_text("import Public.Dep\n")
            dep.write_text(
                'import BranchProc.Probability.Process.Stable.SmallDeviation.Blocks.Lower.FeedbackTube\n'
            )
            counts, issues = imports.inspect_entries(["Public.Entry"], root)
        self.assertEqual(counts["Public.Entry"], 2)
        self.assertTrue(any("FeedbackTube" in issue for issue in issues))

    def test_unit_interval_time_coordinates_avoid_probability_imports(self):
        for module in (
            'BranchProc.Topology.Order.UnitInterval.Time',
            'BranchProc.Topology.Order.UnitInterval.Rational',
        ):
            with self.subTest(module=module):
                self.assertEqual(
                    imports.GENERAL_LAYER_BOUNDARIES[module], ('BranchProc.Probability',)
                )

    def test_declared_general_layer_boundaries_pass(self):
        self.assertEqual(imports.inspect_general_layer_boundaries(), [])

    def test_process_random_walk_subtree_avoids_branching_layers(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            entry = root / 'BranchProc/Probability' / "Process" / "RandomWalk" / "Path.lean"
            dep = root / "Shared" / "Dep.lean"
            entry.parent.mkdir(parents=True)
            dep.parent.mkdir(parents=True)
            entry.write_text("import Shared.Dep\n")
            dep.write_text('import BranchProc.Combinatorics.BranchingWalk.Walk.Basic\n')
            issues = imports.inspect_general_layer_boundaries(
                root=root,
                import_graph={
                    'BranchProc.Probability.Process.RandomWalk.Path': ["Shared.Dep"],
                    "Shared.Dep": ['BranchProc.Combinatorics.BranchingWalk.Walk.Basic'],
                },
            )
        self.assertTrue(any('BranchProc.Combinatorics.BranchingWalk' in issue for issue in issues))

    def test_additive_path_subtree_avoids_probability_and_branching_layers(self):
        forbidden = (
            'BranchProc.Probability.Process.RandomWalk.Path.Basic',
            'BranchProc.Combinatorics.BranchingWalk.Walk.Basic',
        )
        entries = (
            'BranchProc.Algebra.BigOperators.AdditivePath.Block',
            'BranchProc.Algebra.Order.BigOperators.AdditivePath',
        )
        for entry_module in entries:
            for dependency in forbidden:
                with self.subTest(entry=entry_module, dependency=dependency):
                    with tempfile.TemporaryDirectory() as directory:
                        root = Path(directory)
                        entry = root / Path(*entry_module.split(".")).with_suffix(".lean")
                        dep = root / "Shared" / "Dep.lean"
                        entry.parent.mkdir(parents=True)
                        dep.parent.mkdir(parents=True)
                        entry.write_text("import Shared.Dep\n")
                        dep.write_text(f"import {dependency}\n")
                        issues = imports.inspect_general_layer_boundaries(
                            root=root,
                            import_graph={
                                entry_module: ["Shared.Dep"],
                                "Shared.Dep": [dependency],
                            },
                        )
                    self.assertTrue(any(dependency in issue for issue in issues))

    def test_generic_mogulskii_path_classes_avoid_random_walk_layer(self):
        modules = (
            'BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Boundary.Basic',
            'BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Basic',
            'BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.Energy',
            'BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.Approximation',
            'BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Rate.FiniteUnion',
            'BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Rate.Approximation',
        )
        forbidden = 'BranchProc.Probability.Process.RandomWalk.Path.Basic'
        for module in modules:
            with self.subTest(module=module):
                with tempfile.TemporaryDirectory() as directory:
                    root = Path(directory)
                    entry = root / Path(*module.split(".")).with_suffix(".lean")
                    dep = root / "Shared" / "Dep.lean"
                    entry.parent.mkdir(parents=True)
                    dep.parent.mkdir(parents=True)
                    entry.write_text("import Shared.Dep\n")
                    dep.write_text(f"import {forbidden}\n")
                    issues = imports.inspect_general_layer_boundaries(
                        root=root,
                        import_graph={
                            module: ["Shared.Dep"],
                            "Shared.Dep": [forbidden],
                        },
                    )
                self.assertTrue(any(forbidden in issue for issue in issues))

    def test_recently_lowered_measure_and_analysis_layers_are_protected(self):
        expected = {
            'BranchProc.Analysis.Asymptotics.Scale.Basic': ('BranchProc.Probability',),
            'BranchProc.Analysis.Asymptotics.Scale.Inverse.Basic': ('BranchProc.Probability',),
            'BranchProc.Analysis.Asymptotics.Scale.Inverse.LevelMultiplicity': (
                'BranchProc.Probability',
            ),
            'BranchProc.Analysis.Asymptotics.Scale.Inverse.Superquadratic': (
                'BranchProc.Probability',
            ),
            'BranchProc.Analysis.Asymptotics.Scale.Block.Length': ('BranchProc.Probability',),
            'BranchProc.Analysis.Asymptotics.Scale.Block.Partition': ('BranchProc.Probability',),
            'BranchProc.Analysis.Asymptotics.Scale.Block.Count': ('BranchProc.Probability',),
            'BranchProc.MeasureTheory.Measure.Levy.Basic': ('BranchProc.Probability',),
            'BranchProc.MeasureTheory.Measure.CharacteristicFunction.Convolution': (
                'BranchProc.Probability',
            ),
            'BranchProc.MeasureTheory.Measure.CharacteristicFunction.PositiveDefinite': (
                'BranchProc.Probability',
            ),
        }
        for module, forbidden in expected.items():
            with self.subTest(module=module):
                self.assertEqual(imports.GENERAL_LAYER_BOUNDARIES[module], forbidden)

    def test_generic_path_measure_layers_avoid_process_imports(self):
        expected = {
            'BranchProc.MeasureTheory.Measure.CadlagPath.ContinuityTimes': ('BranchProc.Probability',),
            'BranchProc.MeasureTheory.Measure.CadlagPath.Support.Corridor': ('BranchProc.Probability',),
            'BranchProc.MeasureTheory.Measure.CadlagPath.FiniteDimensional.Dense': (
                'BranchProc.Probability',
            ),
            'BranchProc.MeasureTheory.Measure.CadlagPath.Tightness': ('BranchProc.Probability',),
            'BranchProc.MeasureTheory.Measure.CadlagPath.RangeCover': ('BranchProc.Probability',),
            'BranchProc.MeasureTheory.Measure.CadlagPath.Corridor.Weight': ('BranchProc.Probability',),
            'BranchProc.MeasureTheory.MeasurableSpace.ContinuousMap.Oscillation': (
                'BranchProc.Probability',
            ),
            'BranchProc.MeasureTheory.Measure.ContinuousMap.RangeOscillation': (
                'BranchProc.Probability',
            ),
            'BranchProc.Probability.ConvergenceInDistribution.ContinuousMap.Corridor': (
                'BranchProc.Probability.Process',
            ),
            'BranchProc.Probability.ConvergenceInDistribution.ContinuousMap.Oscillation': (
                'BranchProc.Probability.Process',
            ),
            'BranchProc.MeasureTheory.Measure.ContinuousMap.Tightness.Oscillation': (
                'BranchProc.Probability',
            ),
            'BranchProc.MeasureTheory.Measure.ContinuousMap.Tightness.Criteria': (
                'BranchProc.Probability',
            ),
        }
        for module, forbidden in expected.items():
            with self.subTest(module=module):
                self.assertEqual(
                    imports.GENERAL_LAYER_BOUNDARIES[module], forbidden
                )

    def test_generic_recurrence_layer_avoids_probability_imports(self):
        self.assertEqual(
            imports.GENERAL_LAYER_BOUNDARIES[
                'BranchProc.Algebra.Order.Monoid.Recurrence'
            ],
            ('BranchProc.Probability',),
        )

    def test_offspring_modules_are_covered_by_application_boundaries(self):
        for module in (
            'BranchProc.Probability.BranchingProcess.Offspring.Law',
            'BranchProc.Probability.BranchingProcess.Offspring.Map',
            'BranchProc.Probability.BranchingProcess.Offspring.Count',
            'BranchProc.Probability.BranchingProcess.Offspring.PointMeasure',
            'BranchProc.Probability.BranchingProcess.Offspring.FieldLaw',
        ):
            with self.subTest(module=module):
                self.assertEqual(
                    imports.GENERAL_LAYER_BOUNDARIES[module],
                    (
                        'BranchProc.Probability.BranchingRandomWalk',
                        'BranchProc.Probability.BranchingProcess.GaltonWatson',
                    ),
                )

    def test_general_layer_boundary_checks_transitive_imports(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            entry = root / "Public" / "Entry.lean"
            dep = root / "Public" / "Dep.lean"
            entry.parent.mkdir(parents=True)
            entry.write_text("import Public.Dep\n")
            dep.write_text('import BranchProc.Probability.BranchingRandomWalk.Law\n')
            issues = imports.inspect_general_layer_boundaries(
                {"Public.Entry": ('BranchProc.Probability.BranchingRandomWalk',)}, root
            )
        self.assertTrue(any('Public.Dep -> BranchProc.Probability.BranchingRandomWalk' in issue
                            for issue in issues))

    def test_offspring_boundary_checks_transitive_galton_watson_imports(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            entry = root / 'BranchProc/Probability' / "BranchingProcess" / "Offspring" / "Law.lean"
            dep = root / "Shared" / "Dep.lean"
            entry.parent.mkdir(parents=True)
            dep.parent.mkdir(parents=True)
            entry.write_text("import Shared.Dep\n")
            dep.write_text('import BranchProc.Probability.BranchingProcess.GaltonWatson.Law\n')
            issues = imports.inspect_general_layer_boundaries(
                {
                    'BranchProc.Probability.BranchingProcess.Offspring.Law': (
                        'BranchProc.Probability.BranchingRandomWalk',
                        'BranchProc.Probability.BranchingProcess.GaltonWatson',
                    ),
                },
                root,
            )
        self.assertTrue(any("GaltonWatson" in issue for issue in issues))

    def test_stable_distribution_characteristic_function_layers_avoid_levy_and_branching(
        self,
    ):
        boundaries = {
            'BranchProc.Probability.Distributions.Stable.Basic': (
                'BranchProc.Probability.Distributions.Stable.Levy.Khintchine',
                'BranchProc.Probability.Process.Stable.JumpModel',
                'BranchProc.Probability.BranchingRandomWalk',
                'BranchProc.Combinatorics.BranchingWalk',
            ),
            'BranchProc.Probability.Distributions.Stable.CharacteristicFunction.Modulus': (
                'BranchProc.Probability.Distributions.Stable.Levy.Khintchine',
                'BranchProc.Probability.Process.Stable.JumpModel',
                'BranchProc.Probability.BranchingRandomWalk',
                'BranchProc.Combinatorics.BranchingWalk',
            ),
            'BranchProc.Probability.Distributions.Stable.Attraction.CharacteristicFunction': (
                'BranchProc.Probability.Distributions.Stable.Levy.Khintchine',
                'BranchProc.Probability.Process.Stable.JumpModel',
                'BranchProc.Probability.BranchingRandomWalk',
                'BranchProc.Combinatorics.BranchingWalk',
            ),
        }
        self.assertEqual(imports.inspect_general_layer_boundaries(boundaries), [])

    def test_cosine_defect_bridge_does_not_import_inverse_tauberian_layer(self):
        self.assertEqual(
            imports.inspect_general_layer_boundaries(
                {
                    'BranchProc.Probability.Distributions.CharacteristicFunction.Symmetrization.RegularVariation': (
                        'BranchProc.Probability.Distributions.CharacteristicFunction.Tauberian',
                        'BranchProc.Probability.Distributions.Stable.Attraction',
                        'BranchProc.Analysis.Fourier.CosineTauberian.Inversion',
                        'BranchProc.Analysis.Fourier.CosineTauberian.Mellin',
                    ),
                }
            ),
            [],
        )

    def test_probability_tauberian_adapters_avoid_unrelated_upper_layers(self):
        boundaries = {
            'BranchProc.Probability.Distributions.CharacteristicFunction.CosineDefect': (
                'BranchProc.Probability.Distributions.CharacteristicFunction.Tauberian',
                'BranchProc.Analysis.Fourier.CosineTauberian',
            ),
            'BranchProc.Probability.Distributions.CharacteristicFunction.Symmetrization.Tail': (
                'BranchProc.Probability.Distributions.CharacteristicFunction.Tauberian',
                'BranchProc.Analysis.Fourier.CosineTauberian.Inversion',
                'BranchProc.Analysis.Fourier.CosineTauberian.Mellin',
            ),
            'BranchProc.Probability.Distributions.CharacteristicFunction.Tauberian.SecondTail': (
                'BranchProc.Probability.Distributions.CharacteristicFunction.Tauberian.Kernel',
                'BranchProc.Probability.Distributions.Stable.Attraction',
                'BranchProc.Probability.BranchingRandomWalk',
                'BranchProc.Combinatorics.BranchingWalk',
            ),
        }
        self.assertEqual(imports.inspect_general_layer_boundaries(boundaries), [])

    def test_analysis_cosine_tauberian_layers_avoid_probability(self):
        boundaries = {
            'BranchProc.Analysis.Fourier.CosineTauberian.Kernel': ('BranchProc.Probability',),
            'BranchProc.Analysis.Fourier.CosineTauberian.Inversion': ('BranchProc.Probability',),
            'BranchProc.Analysis.Fourier.CosineTauberian.Mellin': ('BranchProc.Probability',),
            'BranchProc.Analysis.Fourier.CosineTauberian.RegularVariation': ('BranchProc.Probability',),
        }
        self.assertEqual(imports.inspect_general_layer_boundaries(boundaries), [])

    def test_poisson_general_layers_are_covered(self):
        for module in (
            'BranchProc.Probability.Distributions.Poisson.Moments',
            'BranchProc.Probability.RandomMeasure.Poisson.PointFamily.Basic',
            'BranchProc.Probability.RandomMeasure.Poisson.RandomMeasure.Basic',
            'BranchProc.Probability.RandomMeasure.Poisson.Integration.Integral',
        ):
            with self.subTest(module=module):
                self.assertIn(module, imports.GENERAL_LAYER_BOUNDARIES)

    def test_poisson_boundary_checks_transitive_process_imports(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            entry = root / 'BranchProc/Probability' / "RandomMeasure" / "Poisson" / "Integration" / "Integral.lean"
            dep = root / "Shared" / "Dep.lean"
            entry.parent.mkdir(parents=True)
            dep.parent.mkdir(parents=True)
            entry.write_text("import Shared.Dep\n")
            dep.write_text('import BranchProc.Probability.Process.Stable.JumpModel\n')
            issues = imports.inspect_general_layer_boundaries(
                {
                    'BranchProc.Probability.RandomMeasure.Poisson.Integration.Integral': (
                        'BranchProc.Probability.Process.Stable',
                    ),
                },
                root,
            )
        self.assertTrue(
            any('Shared.Dep -> BranchProc.Probability.Process.Stable' in issue for issue in issues)
        )


class LeanAxiomCheckTests(unittest.TestCase):
    def test_native_zero_axiom_report_is_accepted(self):
        output = "'True.intro' does not depend on any axioms\n"
        self.assertEqual(axioms.parse_axiom_reports(output), [('True.intro', set())])
        self.assertEqual(axioms.check_output(output, ['True.intro']), [])
        self.assertTrue(axioms.check_output(output, []))

    def test_mixed_zero_and_nonzero_reports_remain_strict(self):
        output = ("'True.intro' does not depend on any axioms\n"
                  "'Example.bad' depends on axioms: [sorryAx]\n")
        self.assertTrue(axioms.check_output(output, ['True.intro', 'Example.bad']))
        duplicate = "'True.intro' does not depend on any axioms\n" * 2
        self.assertTrue(axioms.check_output(duplicate, ['True.intro']))

    def test_required_runner_checks_unexpected_zero_axiom_report(self):
        import subprocess
        import sys
        import io
        from contextlib import redirect_stdout, redirect_stderr
        from unittest.mock import patch
        runner = load_script('zero_axiom_runner', 'run-all-lean-tests.py')
        with tempfile.TemporaryDirectory() as directory:
            test = Path(directory) / 'EmptyInventory.lean'
            test.write_text('#print axioms True.intro\n')

            def run(command, **kwargs):
                if command[:2] == ['lake', 'build']:
                    return subprocess.CompletedProcess(command, 0)
                if command[:3] == ['lake', 'env', 'lean']:
                    return subprocess.CompletedProcess(command, 0,
                        "'True.intro' does not depend on any axioms\n")
                if command[1] == 'scripts/check-lean-axioms.py':
                    expected = command[command.index('--expected') + 1:]
                    issues = axioms.check_output(Path(command[2]).read_text(), expected)
                    return subprocess.CompletedProcess(command, int(bool(issues)))
                self.fail(f'Unexpected command: {command}')

            with patch.object(runner, 'working_tree_tests', return_value=[test]), \
                 patch.object(runner, 'registry_entries', return_value={str(test): {'category': 'required'}}), \
                 patch.object(runner, 'expected_declarations', return_value=()), \
                 patch.object(runner.subprocess, 'run', side_effect=run), \
                 patch.object(sys, 'argv', ['run-all-lean-tests.py']), \
                 redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                self.assertEqual(runner.main(), 1)

    def test_allowlist_is_a_ceiling_not_an_exact_requirement(self):
        output = "'Example.theorem' depends on axioms: [Classical.choice]\n"
        self.assertEqual(axioms.check_output(output, ["Example.theorem"]), [])

    def test_declaration_name_can_contain_a_prime(self):
        output = "'Example.value'_theorem' depends on axioms: [propext]\n"
        self.assertEqual(
            axioms.check_output(output, ["Example.value'_theorem"]), []
        )

    def test_unexpected_axiom_is_rejected(self):
        output = "'Example.theorem' depends on axioms: [propext, sorryAx]\n"
        self.assertTrue(axioms.check_output(output, ["Example.theorem"]))

    def test_missing_duplicate_and_unexpected_declarations_are_reported(self):
        output = (
            "'Example.theorem' depends on axioms: [propext]\n"
            "'Example.theorem' depends on axioms: [Classical.choice]\n"
            "'Unexpected.theorem' depends on axioms: []\n"
        )
        issues = axioms.check_output(
            output, ["Example.theorem", "Missing.theorem"]
        )
        self.assertTrue(any("missing axiom report" in issue for issue in issues))
        self.assertTrue(any("duplicate axiom reports" in issue for issue in issues))
        self.assertTrue(
            any("unexpected declaration reports" in issue for issue in issues)
        )


if __name__ == "__main__":
    unittest.main()
