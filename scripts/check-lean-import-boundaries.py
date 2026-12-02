#!/usr/bin/env python3
"""Check architectural import boundaries in the local Lean module graph."""

from pathlib import Path
import os
import subprocess
import sys
import tempfile


LEAN_ROOT = Path(__file__).resolve().parents[1]
ENTRY_MODULES = (
    "Probability.Process.Stable.Corridor.Law",
    "Probability.Process.Stable.SmallDeviation.ShiftedCorridor",
    "Probability.Process.Stable.SmallDeviation.RangeComparison",
    "Probability.Process.IndepIncrements.Corridor.Blocks",
    "Probability.Process.IndepIncrements.Corridor.Concatenation",
    "Probability.Process.IndepIncrements.Corridor.EndpointBlocks",
    "Probability.Process.Stable.SmallDeviation.Blocks.Upper.ArbitraryHorizon",
    "Probability.Process.Stable.SmallDeviation.EndpointComparison",
    "Probability.Process.Stable.SmallDeviation.EscapeRate.Basic",
    "Probability.Process.Stable.SmallDeviation.EscapeRate.Corridor",
    "Probability.Process.Stable.SmallDeviation.EscapeRate.Endpoint",
    "Probability.Process.Stable.SmallDeviation.EscapeRate.Law",
)
FORBIDDEN_PREFIXES = (
    "Probability.Process.Stable.JumpModel",
    "Probability.Process.Stable.SmallDeviation.Blocks.ShiftComparison",
    "Probability.Process.Stable.SmallDeviation.Blocks.Lower.Feedback",
    "Probability.Process.Stable.SmallDeviation.Blocks.Lower.Entrance.PathSupport",
    "Probability.Process.Path.Skorokhod.Corridor.Support",
)
FEEDBACK_MODULE_STEM = (
    "Probability.Process.Stable.SmallDeviation.Blocks.Lower.Feedback"
)
GENERAL_LAYER_BOUNDARIES = {
    "Probability.Process.IndepIncrements.Corridor.Blocks": (
        "Probability.Process.Stable", "Probability.Process.Levy",
        "Probability.Process.RandomWalk", "Probability.BranchingRandomWalk",
    ),
    "Probability.Process.IndepIncrements.Corridor.Concatenation": (
        "Probability.Process.Stable", "Probability.Process.Levy",
        "Probability.Process.RandomWalk", "Probability.BranchingRandomWalk",
    ),
    "Probability.Process.IndepIncrements.Corridor.EndpointBlocks": (
        "Probability.Process.Stable", "Probability.Process.Levy",
        "Probability.Process.RandomWalk", "Probability.BranchingRandomWalk",
    ),
    "Probability.BranchingRandomWalk.Population.Processes.Causal.Path.Survival": (
        "Probability.Process.RandomWalk.SmallDeviation",
        "Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation",
    ),
    "Probability.BranchingRandomWalk.Population.Processes.Causal.Capacity.FamilySelection": (
        "Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation",
        "Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed",
    ),
    "Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.UpperTail.SpinalWeight": (
        "Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.SecondStage",
        "Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.UpperTail.PositiveInitialExponent",
        "Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.UpperTail.SingleRoot",
        "Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed",
    ),
    "Analysis.Asymptotics.Scale.Power.Basic": (
        "Probability", "MeasureTheory", "Combinatorics",
    ),
    "Probability.BranchingRandomWalk.Spine.Path.ManyToOne.FamilySelection": (
        "Probability.Process.RandomWalk.SmallDeviation",
        "Probability.BranchingRandomWalk.Selection.NSelection",
    ),
    "Probability.BranchingRandomWalk.Spine.Tube.Corridor.FamilySelection": (
        "Probability.BranchingRandomWalk.Selection.NSelection",
    ),
    "Probability.Kernel.Step.Noise.QuadraticTail": (
        "Probability.BranchingProcess", "Probability.BranchingRandomWalk",
        "Probability.Process.RandomWalk",
    ),
    "Combinatorics.BranchingWalk.Selection.Family.Path": (
        "Probability",
    ),
    "Probability.Kernel.Step.Noise.Map": (
        "Probability.BranchingProcess", "Probability.BranchingRandomWalk",
        "Probability.Process.RandomWalk",
    ),
    "Probability.Kernel.Step.Noise.Restriction": (
        "Probability.BranchingProcess", "Probability.BranchingRandomWalk",
        "Probability.Process.RandomWalk",
    ),
    "Probability.Kernel.Survival.Return.NoiseRestriction": (
        "Probability.BranchingProcess", "Probability.BranchingRandomWalk",
        "Probability.Process.RandomWalk",
    ),
    "Combinatorics.UlamHarris.Mark.Path": (
        "Probability", "MeasureTheory",
    ),
    "MeasureTheory.Measure.Pi.WeightedPairs": (
        "Probability", "Combinatorics",
    ),
    "Probability.Process.Tree.Path.WeightedRecords": (
        "Probability.BranchingProcess", "Probability.BranchingRandomWalk",
    ),
    "Probability.BranchingProcess.Spine.Tree.Density.AdaptedPayoff": (
        "Probability.BranchingRandomWalk", "Probability.Process.Tree.Line",
    ),
    "Probability.BranchingProcess.Spine.StoppingLine.ManyToOne": (
        "Probability.BranchingRandomWalk",
    ),
    "Probability.BranchingProcess.Spine.StoppingLine.Martingale": (
        "Probability.BranchingRandomWalk",
    ),
    "Probability.BranchingProcess.State.Observation.History": (
        "Probability.BranchingProcess.Spine", "Probability.BranchingRandomWalk",
    ),
    "Probability.BranchingProcess.State.StrongBranching": (
        "Probability.BranchingProcess.Spine", "Probability.BranchingRandomWalk",
    ),
    "Probability.Process.Tree.Line.ConditionalExpectation": (
        "Probability.BranchingProcess", "Probability.BranchingRandomWalk",
    ),
    "Probability.Process.Tree.Line.Information.Boundary": (
        "Probability.BranchingProcess", "Probability.BranchingRandomWalk",
    ),
    "Probability.Process.Tree.Line.Information.Localization": (
        "Probability.BranchingProcess", "Probability.BranchingRandomWalk",
    ),
    "Probability.Kernel.ConditionalExpectation": (
        "Probability.BranchingProcess", "Probability.BranchingRandomWalk",
        "Probability.Process.Tree",
    ),
    "MeasureTheory.Function.ConditionalExpectation.FiniteProduct": (
        "Probability.BranchingProcess", "Probability.BranchingRandomWalk",
        "Probability.Process.Tree",
    ),
    "Probability.BranchingProcess.Spine.Tree.Density.Conditional": (
        "Probability.BranchingRandomWalk",
    ),
    "Probability.Process.Tree.Line.Information.Pasting": (
        "Probability.BranchingProcess", "Probability.BranchingRandomWalk",
    ),
    "Combinatorics.UlamHarris.Line.Supremum": (
        "MeasureTheory", "Probability",
    ),
    "Probability.Process.Tree.Line.Supremum": (
        "Probability.BranchingProcess", "Probability.BranchingRandomWalk",
    ),
    "Probability.BranchingProcess.State.Descendants.Disintegration": (
        "Probability.BranchingProcess.Spine", "Probability.BranchingRandomWalk",
    ),
    "Probability.BranchingProcess.Spine.Tree.BranchingProperty": (
        "Probability.BranchingRandomWalk",
    ),
    "Probability.Kernel.IonescuTulcea.Map": (
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
    ),
    "Probability.BranchingProcess.State.Map": (
        "Probability.BranchingProcess.Spine",
        "Probability.BranchingRandomWalk",
    ),
    "Probability.BranchingProcess.Spine.Tree.Normal": (
        "Probability.BranchingRandomWalk",
    ),
    "Probability.BranchingProcess.State.Support": (
        "Probability.BranchingProcess.Spine",
        "Probability.BranchingRandomWalk",
    ),
    "Probability.BranchingProcess.Spine.Tree.Ray": (
        "Probability.BranchingRandomWalk",
    ),
    "Probability.BranchingProcess.Spine.Tree.FirstGeneration": (
        "Probability.BranchingRandomWalk",
    ),
    "Probability.Kernel.DoobTransform.Basic": (
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.Kernel.Sum": (
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.BranchingProcess.Spine.Tree.Construction": (
        "Probability.BranchingRandomWalk",
    ),
    "Probability.Process.Tree.Line.FirstEntrance": (
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.Process.Tree.Line.Truncation": (
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.Process.Tree.Line.PathHitting": (
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.Process.Tree.Line.Pasting": (
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.Process.Tree.Line.Information.Observations": (
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.Process.Tree.Line.Ancestral": (
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.Process.Tree.Line.Information.Stopped": (
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Combinatorics.UlamHarris.Line.Order": (
        "Combinatorics.BranchingWalk",
        "MeasureTheory",
        "Probability",
    ),
    "Combinatorics.UlamHarris.Ray": (
        "Combinatorics.BranchingWalk",
        "MeasureTheory",
        "Probability",
    ),
    "Order.Filter.SlowDiagonal": (
        "Analysis",
        "MeasureTheory",
        "Probability",
    ),
    "Combinatorics.Sequence.Block": (
        "Probability",
        "Algebra.BigOperators.AdditivePath",
    ),
    "Probability.Sequence.Block": (
        "Probability.Process.RandomWalk",
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
    ),
    "Probability.Sequence.Filtration": (
        "Probability.Process.RandomWalk",
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
    ),
    "Probability.Sequence.IID.Blocks.StoppingTime": (
        "Algebra.BigOperators.AdditivePath",
        "Probability.Process.RandomWalk",
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
    ),
    "Probability.Sequence.IndependentPrefix": (
        "Probability.Process.RandomWalk",
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
    ),
    "Probability.Sequence.IID.Blocks.Prefix": (
        "Algebra.BigOperators.AdditivePath",
        "Algebra.Order.BigOperators.AdditivePath",
        "Probability.Process.RandomWalk",
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
    ),
    "Probability.Sequence.IID.Blocks.Consecutive": (
        "Algebra.BigOperators.AdditivePath",
        "Algebra.Order.BigOperators.AdditivePath",
        "Probability.Process.RandomWalk",
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
    ),
    "Analysis.Asymptotics.Scale.Basic": (
        "Probability",
    ),
    "Analysis.Asymptotics.Scale.Inverse.Basic": (
        "Probability",
    ),
    "Analysis.Asymptotics.Scale.Inverse.LevelMultiplicity": (
        "Probability",
    ),
    "Analysis.Asymptotics.Scale.Inverse.Superquadratic": (
        "Probability",
    ),
    "Analysis.Asymptotics.Scale.Block.Length": (
        "Probability",
    ),
    "Analysis.Asymptotics.Scale.Block.Partition": (
        "Probability",
    ),
    "Analysis.Asymptotics.Scale.Block.Count": (
        "Probability",
    ),
    "MeasureTheory.Measure.Levy.Basic": (
        "Probability",
    ),
    "MeasureTheory.Measure.CharacteristicFunction.Convolution": (
        "Probability",
    ),
    "MeasureTheory.Measure.CharacteristicFunction.PositiveDefinite": (
        "Probability",
    ),
    "Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Boundary.Basic": (
        "Probability.Process.RandomWalk",
        "Probability.BranchingRandomWalk",
        "Probability.Process.Stable",
    ),
    "Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Basic": (
        "Probability.Process.RandomWalk",
        "Probability.BranchingRandomWalk",
        "Probability.Process.Stable",
    ),
    "MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.Energy": (
        "Probability",
        "Probability.Process.RandomWalk",
        "Probability.BranchingRandomWalk",
        "Probability.Process.Stable",
    ),
    "MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.Approximation": (
        "Probability",
        "Probability.Process.RandomWalk",
        "Probability.BranchingRandomWalk",
        "Probability.Process.Stable",
    ),
    "Probability.Process.Path.PathClass.StepCorridor.Probability.Rate.FiniteUnion": (
        "Probability.Process.RandomWalk",
        "Probability.BranchingRandomWalk",
        "Probability.Process.Stable",
    ),
    "Probability.Process.Path.PathClass.StepCorridor.Probability.Rate.Approximation": (
        "Probability.Process.RandomWalk",
        "Probability.BranchingRandomWalk",
        "Probability.Process.Stable",
    ),
    "Topology.Order.UnitInterval.Time": (
        "Probability",
    ),
    "Topology.Order.UnitInterval.Rational": (
        "Probability",
    ),
    "Topology.Cadlag.Skorokhod.Path.TerminalLeft": (
        "Probability",
    ),
    "MeasureTheory.MeasurableSpace.CadlagPath.TerminalLeft": (
        "Probability.Process",
    ),
    "MeasureTheory.MeasurableSpace.CadlagPath.PathClass.StepCorridor.Boundary": (
        "Probability",
    ),
    "MeasureTheory.Measure.CadlagPath.ContinuityTimes": (
        "Probability",
    ),
    "MeasureTheory.Measure.CadlagPath.Support.Corridor": (
        "Probability",
    ),
    "MeasureTheory.Measure.CadlagPath.FiniteDimensional.Dense": (
        "Probability",
    ),
    "MeasureTheory.Measure.CadlagPath.Tightness": (
        "Probability",
    ),
    "MeasureTheory.Measure.CadlagPath.RangeCover": (
        "Probability",
    ),
    "MeasureTheory.Measure.CadlagPath.Corridor.Weight": (
        "Probability",
    ),
    "MeasureTheory.MeasurableSpace.ContinuousMap.Oscillation": (
        "Probability",
    ),
    "MeasureTheory.Measure.ContinuousMap.RangeOscillation": (
        "Probability",
    ),
    "Probability.ConvergenceInDistribution.ContinuousMap.Corridor": (
        "Probability.Process",
    ),
    "Probability.ConvergenceInDistribution.ContinuousMap.Oscillation": (
        "Probability.Process",
    ),
    "MeasureTheory.Measure.ContinuousMap.Tightness.Oscillation": (
        "Probability",
    ),
    "MeasureTheory.Measure.ContinuousMap.Tightness.Criteria": (
        "Probability",
    ),
    "Algebra.Order.Monoid.Recurrence": (
        "Probability",
    ),
    "Probability.ConvergenceInDistribution.ContinuousMap.FiniteDimensional": (
        "Probability.Process",
    ),
    "Probability.ConvergenceInDistribution.CadlagPath.FiniteDimensional": (
        "Probability.Process",
    ),
    "Analysis.Fourier.PositiveDefinite": (
        "MeasureTheory.Measure.CharacteristicFunction",
        "Probability",
    ),
    "Analysis.Fourier.CosineTauberian.Kernel": (
        "Probability",
    ),
    "Analysis.Fourier.CosineTauberian.Inversion": (
        "Probability",
    ),
    "Analysis.Fourier.CosineTauberian.Mellin": (
        "Probability",
    ),
    "Analysis.Fourier.CosineTauberian.RegularVariation": (
        "Probability",
    ),
    "Probability.Distributions.CharacteristicFunction.Symmetrization.RegularVariation": (
        "Probability.Distributions.CharacteristicFunction.Tauberian",
        "Probability.Distributions.Stable.Attraction",
        "Analysis.Fourier.CosineTauberian.Inversion",
        "Analysis.Fourier.CosineTauberian.Mellin",
    ),
    "Probability.Distributions.CharacteristicFunction.CosineDefect": (
        "Probability.Distributions.CharacteristicFunction.Tauberian",
        "Analysis.Fourier.CosineTauberian",
    ),
    "Probability.Distributions.CharacteristicFunction.Symmetrization.Tail": (
        "Probability.Distributions.CharacteristicFunction.Tauberian",
        "Analysis.Fourier.CosineTauberian.Inversion",
        "Analysis.Fourier.CosineTauberian.Mellin",
    ),
    "Probability.Distributions.CharacteristicFunction.Tauberian.SecondTail": (
        "Probability.Distributions.Stable.Attraction",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "MeasureTheory.Measure.CharacteristicFunction.Nondegenerate": (
        "Probability.Distributions.Stable",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.Distributions.DomainOfAttraction.Basic": (
        "Probability.Distributions.Stable",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.Distributions.DomainOfAttraction.CharacteristicFunction": (
        "Probability.Distributions.Stable",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.Distributions.DomainOfAttraction.Block": (
        "Probability.Distributions.Stable",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.Distributions.Poisson.Moments": (
        "Probability.RandomMeasure",
        "Probability.Process",
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.RandomMeasure.Poisson.PointFamily.Basic": (
        "Probability.Process.Levy",
        "Probability.Process.Stable",
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
    ),
    "Probability.RandomMeasure.Poisson.RandomMeasure.Basic": (
        "Probability.Process.Levy",
        "Probability.Process.Stable",
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
    ),
    "Probability.RandomMeasure.Poisson.Integration.Integral": (
        "Probability.Process.Levy",
        "Probability.Process.Stable",
        "Probability.BranchingProcess",
        "Probability.BranchingRandomWalk",
    ),
    "Probability.Distributions.Moments.Truncated.TailIntegral": (
        "Probability.Distributions.Stable",
        "Probability.BranchingRandomWalk",
        "Combinatorics.BranchingWalk",
    ),
    "Probability.BranchingProcess.Offspring.Law": (
        "Probability.BranchingRandomWalk",
        "Probability.BranchingProcess.GaltonWatson",
    ),
    "Probability.BranchingProcess.Offspring.Map": (
        "Probability.BranchingRandomWalk",
        "Probability.BranchingProcess.GaltonWatson",
    ),
    "Probability.BranchingProcess.Offspring.Count": (
        "Probability.BranchingRandomWalk",
        "Probability.BranchingProcess.GaltonWatson",
    ),
    "Probability.BranchingProcess.Offspring.PointMeasure": (
        "Probability.BranchingRandomWalk",
        "Probability.BranchingProcess.GaltonWatson",
    ),
    "Probability.BranchingProcess.Offspring.FieldLaw": (
        "Probability.BranchingRandomWalk",
        "Probability.BranchingProcess.GaltonWatson",
    ),
}
RANDOM_WALK_LAYER_PREFIX = "Probability.Process.RandomWalk"
RANDOM_WALK_FORBIDDEN_PREFIXES = (
    "Combinatorics.Branching",
    "Combinatorics.BranchingWalk",
    "Probability.BranchingProcess",
    "Probability.BranchingRandomWalk",
)
ADDITIVE_PATH_LAYER_PREFIXES = (
    "Algebra.BigOperators.AdditivePath",
    "Algebra.Order.BigOperators.AdditivePath",
)
ADDITIVE_PATH_FORBIDDEN_PREFIXES = (
    "Probability",
    "Combinatorics.BranchingWalk",
)
LEAN_IMPORT_PARSER = Path(__file__).resolve().with_name("parse_lean_imports.lean")
MODULE_SYSTEM_REQUIRED_MODULES = (
    "Probability.Process.Stable.SmallDeviation.EscapeRate.Basic",
    "Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Basic",
    "Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer",
)


class ImportParseError(RuntimeError):
    """Raised when Lean cannot parse one or more module headers."""


def source_path(module: str, root: Path = LEAN_ROOT) -> Path:
    return root / (module.replace(".", "/") + ".lean")


def parse_header_records_from_paths(
    paths: list[Path],
) -> tuple[dict[Path, list[str]], dict[Path, bool], list[str]]:
    """Parse imports and module-system flags with Lean's header parser."""
    normalized = [path.resolve() for path in paths]
    imports = {path: [] for path in normalized}
    module_flags: dict[Path, bool] = {}
    if not normalized:
        return imports, module_flags, []

    try:
        result = subprocess.run(
            ["lake", "env", "lean", "--run", str(LEAN_IMPORT_PARSER)],
            cwd=LEAN_ROOT,
            input="".join(f"{path}\n" for path in normalized),
            text=True,
            capture_output=True,
            check=False,
        )
    except OSError as error:
        raise ImportParseError(f"could not start Lean's import parser: {error}") from error

    issues: list[str] = []
    if result.returncode:
        details = result.stderr.strip() or result.stdout.strip()
        issues.append(f"Lean import parser exited with {result.returncode}: {details}")

    for line in result.stdout.splitlines():
        parts = line.split("\t", maxsplit=2)
        if len(parts) != 3 or parts[0] not in {"H", "I", "E"}:
            issues.append(f"unrecognized Lean import parser output: {line}")
            continue
        _, source_path, value = parts
        path = Path(source_path).resolve()
        if path not in imports:
            issues.append(f"Lean import parser returned an unknown source path: {source_path}")
            continue
        if parts[0] == "E":
            issues.append(f"could not parse imports in {source_path}: {value}")
        elif parts[0] == "H":
            if value not in {"true", "false"}:
                issues.append(f"invalid module-header flag for {source_path}: {value}")
            else:
                module_flags[path] = value == "true"
        else:
            imports[path].append(value)
    missing_flags = set(normalized) - set(module_flags)
    issues.extend(f"Lean import parser returned no module-header flag for {path}" for path in sorted(missing_flags))
    return imports, module_flags, issues


def parse_imports_from_paths(
    paths: list[Path],
) -> tuple[dict[Path, list[str]], list[str]]:
    imports, _, issues = parse_header_records_from_paths(paths)
    return imports, issues


def parse_module_headers_from_paths(
    paths: list[Path],
) -> tuple[dict[Path, bool], list[str]]:
    _, module_flags, issues = parse_header_records_from_paths(paths)
    return module_flags, issues


def inspect_required_module_headers(
    root: Path = LEAN_ROOT,
) -> tuple[int, list[str]]:
    """Require module headers on selected production files using that contract."""
    root = root.resolve()
    required_paths = [
        source_path(module, root) for module in MODULE_SYSTEM_REQUIRED_MODULES
    ]
    issues = [
        f"missing production module required by the module contract: {path.relative_to(root)}"
        for path in required_paths
        if not path.is_file()
    ]
    paths = [path for path in required_paths if path.is_file()]
    module_flags, parse_issues = parse_module_headers_from_paths(paths)
    issues.extend(parse_issues)
    for path, has_module in module_flags.items():
        if not has_module:
            issues.append(
                f"production Lean source is missing a `module` header: "
                f"{path.relative_to(root)}"
            )
    return len(paths), issues


def imported_modules(source: str) -> list[str]:
    """Parse imports in a source snippet using Lean's actual module-header parser."""
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Snippet.lean"
        path.write_text(source)
        imports, issues = parse_imports_from_paths([path])
    if issues:
        raise ImportParseError("; ".join(issues))
    return imports[path.resolve()]


def project_source_paths(root: Path, include_advisory: bool = False) -> list[Path]:
    """Do not descend into dependency, cache or excluded advisory directories."""
    excluded = {"Vendor", ".lake", ".git", "__pycache__"}
    if not include_advisory:
        excluded.add("LiteratureProofTest")
    paths = []
    for directory, subdirectories, filenames in os.walk(root, followlinks=False):
        subdirectories[:] = sorted(name for name in subdirectories if name not in excluded)
        paths.extend(Path(directory) / name for name in filenames if name.endswith(".lean"))
    return sorted(paths)


def load_import_graph(root: Path, include_advisory: bool = False) -> tuple[dict[str, list[str]], list[str]]:
    """Parse owned headers; dependency imports remain terminal graph edges."""
    root = root.resolve()
    parsed, issues = parse_imports_from_paths(project_source_paths(root, include_advisory))
    graph = {
        ".".join(path.relative_to(root).with_suffix("").parts): imports
        for path, imports in parsed.items()
    }
    return graph, issues


def forbidden_import_reason(module: str) -> str | None:
    if module.startswith(FEEDBACK_MODULE_STEM):
        return "legacy Feedback* proof route"
    for prefix in FORBIDDEN_PREFIXES:
        if module == prefix or module.startswith(prefix + "."):
            return prefix
    return None


def inspect_entries(
    entries: tuple[str, ...] | list[str],
    root: Path = LEAN_ROOT,
    import_graph: dict[str, list[str]] | None = None,
    parse_issues: list[str] | None = None,
) -> tuple[dict[str, int], list[str]]:
    counts: dict[str, int] = {}
    issues: list[str] = list(parse_issues or [])
    if import_graph is None:
        import_graph, graph_issues = load_import_graph(root)
        issues.extend(graph_issues)
    for entry in entries:
        entry_path = source_path(entry, root)
        if not entry_path.is_file():
            issues.append(f"missing public entry module: {entry} ({entry_path})")
            continue

        seen: set[str] = set()
        pending = [entry]
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            path = source_path(module, root)
            if not path.is_file():
                continue
            for imported in import_graph.get(module, []):
                reason = forbidden_import_reason(imported)
                if reason is not None:
                    issues.append(f"forbidden import: {module} -> {imported} ({reason})")
                if source_path(imported, root).is_file():
                    pending.append(imported)
        counts[entry] = len(seen)
    return counts, issues


def inspect_general_layer_boundaries(
    boundaries: dict[str, tuple[str, ...]] | None = None,
    root: Path = LEAN_ROOT,
    import_graph: dict[str, list[str]] | None = None,
    parse_issues: list[str] | None = None,
) -> list[str]:
    """Check transitive imports against each module's declared boundaries."""
    issues: list[str] = list(parse_issues or [])
    if import_graph is None:
        import_graph, graph_issues = load_import_graph(root)
        issues.extend(graph_issues)
    if boundaries is None:
        boundaries = dict(GENERAL_LAYER_BOUNDARIES)
        for module in import_graph:
            if module == RANDOM_WALK_LAYER_PREFIX or module.startswith(
                RANDOM_WALK_LAYER_PREFIX + "."
            ):
                boundaries[module] = tuple(dict.fromkeys((
                    *boundaries.get(module, ()),
                    *RANDOM_WALK_FORBIDDEN_PREFIXES,
                )))
            if any(
                module == prefix or module.startswith(prefix + ".")
                for prefix in ADDITIVE_PATH_LAYER_PREFIXES
            ):
                boundaries[module] = tuple(dict.fromkeys((
                    *boundaries.get(module, ()),
                    *ADDITIVE_PATH_FORBIDDEN_PREFIXES,
                )))
    for entry, forbidden_prefixes in boundaries.items():
        if not source_path(entry, root).is_file():
            issues.append(f"missing general-layer module: {entry}")
            continue
        seen: set[str] = set()
        pending = [entry]
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            path = source_path(module, root)
            if not path.is_file():
                continue
            for imported in import_graph.get(module, []):
                for prefix in forbidden_prefixes:
                    if imported == prefix or imported.startswith(prefix + "."):
                        issues.append(
                            f"general-layer dependency crosses boundary: "
                            f"{module} -> {imported} ({prefix})"
                        )
                if source_path(imported, root).is_file():
                    pending.append(imported)
    return issues


def inspect_literature_test_boundaries(import_graph: dict[str, list[str]]) -> list[str]:
    """Required production and regression modules cannot depend on advisory proofs."""
    required_roots = {"Algebra", "Analysis", "Combinatorics", "LinearAlgebra",
                      "MeasureTheory", "Order", "Probability", "Topology", "BranchingProcessTest"}
    return [
        f"Required module imports advisory literature proof: {module} -> {imported}"
        for module, dependencies in import_graph.items()
        if module.split(".")[0] in required_roots
        for imported in dependencies
        if imported == "LiteratureProofTest" or imported.startswith("LiteratureProofTest.")
    ]


def main() -> int:
    import_graph, parse_issues = load_import_graph(LEAN_ROOT)
    counts, issues = inspect_entries(
        ENTRY_MODULES, import_graph=import_graph, parse_issues=parse_issues
    )
    issues.extend(inspect_general_layer_boundaries(import_graph=import_graph))
    issues.extend(inspect_literature_test_boundaries(import_graph))
    module_count, module_issues = inspect_required_module_headers(LEAN_ROOT)
    issues.extend(module_issues)
    if issues:
        for issue in issues:
            print(issue, file=sys.stderr)
        return 1
    total = sum(counts.values())
    for entry, count in counts.items():
        print(f"{entry}: {count} local modules; forbidden proof routes absent")
    print(f"Checked {len(counts)} public entries ({total} graph visits).")
    print(
        "Checked module headers in "
        f"{module_count} selected production modules using the module system."
    )
    print("General attraction modules have no branching-walk dependencies.")
    print("Cosine Tauberian analysis modules have no probability dependencies.")
    print(
        "Offspring-law modules have no branching-random-walk or "
        "Galton--Watson dependencies."
    )
    print(
        "Poisson distribution and random-measure modules avoid "
        "application-layer dependencies."
    )
    print(
        "Mogulskii path-class modules have no branching-random-walk or "
        "stable-process dependencies."
    )
    print("Process random-walk modules have no branching-layer dependencies.")
    print("AdditivePath modules have no probability or branching-walk dependencies.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
