#!/usr/bin/env python3
"""Check architectural import boundaries in the local Lean module graph."""

from pathlib import Path
import os
import subprocess
import sys
import tempfile


LEAN_ROOT = Path(__file__).resolve().parents[1]
ENTRY_MODULES = (
    'BranchProc.Probability.Process.Stable.Corridor.Law',
    'BranchProc.Probability.Process.Stable.SmallDeviation.ShiftedCorridor',
    'BranchProc.Probability.Process.Stable.SmallDeviation.RangeComparison',
    'BranchProc.Probability.Process.IndepIncrements.Corridor.Blocks',
    'BranchProc.Probability.Process.IndepIncrements.Corridor.Concatenation',
    'BranchProc.Probability.Process.IndepIncrements.Corridor.EndpointBlocks',
    'BranchProc.Probability.Process.Stable.SmallDeviation.Blocks.Upper.ArbitraryHorizon',
    'BranchProc.Probability.Process.Stable.SmallDeviation.EndpointComparison',
    'BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Basic',
    'BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Corridor',
    'BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Endpoint',
    'BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Law',
)
FORBIDDEN_PREFIXES = (
    'BranchProc.Probability.Process.Stable.JumpModel',
    'BranchProc.Probability.Process.Stable.SmallDeviation.Blocks.ShiftComparison',
    'BranchProc.Probability.Process.Stable.SmallDeviation.Blocks.Lower.Feedback',
    'BranchProc.Probability.Process.Stable.SmallDeviation.Blocks.Lower.Entrance.PathSupport',
    'BranchProc.Probability.Process.Path.Skorokhod.Corridor.Support',
)
FEEDBACK_MODULE_STEM = (
    'BranchProc.Probability.Process.Stable.SmallDeviation.Blocks.Lower.Feedback'
)
GENERAL_LAYER_BOUNDARIES = {
    'BranchProc.Probability.Process.IndepIncrements.Corridor.Blocks': (
        'BranchProc.Probability.Process.Stable', 'BranchProc.Probability.Process.Levy',
        'BranchProc.Probability.Process.RandomWalk', 'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Process.IndepIncrements.Corridor.Concatenation': (
        'BranchProc.Probability.Process.Stable', 'BranchProc.Probability.Process.Levy',
        'BranchProc.Probability.Process.RandomWalk', 'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Process.IndepIncrements.Corridor.EndpointBlocks': (
        'BranchProc.Probability.Process.Stable', 'BranchProc.Probability.Process.Levy',
        'BranchProc.Probability.Process.RandomWalk', 'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Path.Survival': (
        'BranchProc.Probability.Process.RandomWalk.SmallDeviation',
        'BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation',
    ),
    'BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Capacity.FamilySelection': (
        'BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation',
        'BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed',
    ),
    'BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.UpperTail.SpinalWeight': (
        'BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.SecondStage',
        'BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.UpperTail.PositiveInitialExponent',
        'BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.UpperTail.SingleRoot',
        'BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed',
    ),
    'BranchProc.Analysis.Asymptotics.Scale.Power.Basic': (
        'BranchProc.Probability', 'BranchProc.MeasureTheory', 'BranchProc.Combinatorics',
    ),
    'BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.FamilySelection': (
        'BranchProc.Probability.Process.RandomWalk.SmallDeviation',
        'BranchProc.Probability.BranchingRandomWalk.Selection.NSelection',
    ),
    'BranchProc.Probability.BranchingRandomWalk.Spine.Tube.Corridor.FamilySelection': (
        'BranchProc.Probability.BranchingRandomWalk.Selection.NSelection',
    ),
    'BranchProc.Probability.Kernel.Step.Noise.QuadraticTail': (
        'BranchProc.Probability.BranchingProcess', 'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.Process.RandomWalk',
    ),
    'BranchProc.Combinatorics.BranchingWalk.Selection.Family.Path': (
        'BranchProc.Probability',
    ),
    'BranchProc.Probability.Kernel.Step.Noise.Map': (
        'BranchProc.Probability.BranchingProcess', 'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.Process.RandomWalk',
    ),
    'BranchProc.Probability.Kernel.Step.Noise.Restriction': (
        'BranchProc.Probability.BranchingProcess', 'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.Process.RandomWalk',
    ),
    'BranchProc.Probability.Kernel.Survival.Return.NoiseRestriction': (
        'BranchProc.Probability.BranchingProcess', 'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.Process.RandomWalk',
    ),
    'BranchProc.Combinatorics.UlamHarris.Mark.Path': (
        'BranchProc.Probability', 'BranchProc.MeasureTheory',
    ),
    'BranchProc.MeasureTheory.Measure.Pi.WeightedPairs': (
        'BranchProc.Probability', 'BranchProc.Combinatorics',
    ),
    'BranchProc.Probability.Process.Tree.Path.WeightedRecords': (
        'BranchProc.Probability.BranchingProcess', 'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.BranchingProcess.Spine.Tree.Density.AdaptedPayoff': (
        'BranchProc.Probability.BranchingRandomWalk', 'BranchProc.Probability.Process.Tree.Line',
    ),
    'BranchProc.Probability.BranchingProcess.Spine.StoppingLine.ManyToOne': (
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.BranchingProcess.Spine.StoppingLine.Martingale': (
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.BranchingProcess.State.Observation.History': (
        'BranchProc.Probability.BranchingProcess.Spine', 'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.BranchingProcess.State.StrongBranching': (
        'BranchProc.Probability.BranchingProcess.Spine', 'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Process.Tree.Line.ConditionalExpectation': (
        'BranchProc.Probability.BranchingProcess', 'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Process.Tree.Line.Information.Boundary': (
        'BranchProc.Probability.BranchingProcess', 'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Process.Tree.Line.Information.Localization': (
        'BranchProc.Probability.BranchingProcess', 'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Kernel.ConditionalExpectation': (
        'BranchProc.Probability.BranchingProcess', 'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.Process.Tree',
    ),
    'BranchProc.MeasureTheory.Function.ConditionalExpectation.FiniteProduct': (
        'BranchProc.Probability.BranchingProcess', 'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.Process.Tree',
    ),
    'BranchProc.Probability.BranchingProcess.Spine.Tree.Density.Conditional': (
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Process.Tree.Line.Information.Pasting': (
        'BranchProc.Probability.BranchingProcess', 'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Combinatorics.UlamHarris.Line.Supremum': (
        'BranchProc.MeasureTheory', 'BranchProc.Probability',
    ),
    'BranchProc.Probability.Process.Tree.Line.Supremum': (
        'BranchProc.Probability.BranchingProcess', 'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.BranchingProcess.State.Descendants.Disintegration': (
        'BranchProc.Probability.BranchingProcess.Spine', 'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.BranchingProcess.Spine.Tree.BranchingProperty': (
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Kernel.IonescuTulcea.Map': (
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.BranchingProcess.State.Map': (
        'BranchProc.Probability.BranchingProcess.Spine',
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.BranchingProcess.Spine.Tree.Normal': (
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.BranchingProcess.State.Support': (
        'BranchProc.Probability.BranchingProcess.Spine',
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.BranchingProcess.Spine.Tree.Ray': (
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.BranchingProcess.Spine.Tree.FirstGeneration': (
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Kernel.DoobTransform.Basic': (
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.Kernel.Sum': (
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.BranchingProcess.Spine.Tree.Construction': (
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Process.Tree.Line.FirstEntrance': (
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.Process.Tree.Line.Truncation': (
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.Process.Tree.Line.PathHitting': (
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.Process.Tree.Line.Pasting': (
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.Process.Tree.Line.Information.Observations': (
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.Process.Tree.Line.Ancestral': (
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.Process.Tree.Line.Information.Stopped': (
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Combinatorics.UlamHarris.Line.Order': (
        'BranchProc.Combinatorics.BranchingWalk',
        'BranchProc.MeasureTheory',
        'BranchProc.Probability',
    ),
    'BranchProc.Combinatorics.UlamHarris.Ray': (
        'BranchProc.Combinatorics.BranchingWalk',
        'BranchProc.MeasureTheory',
        'BranchProc.Probability',
    ),
    'BranchProc.Order.Filter.SlowDiagonal': (
        'BranchProc.Analysis',
        'BranchProc.MeasureTheory',
        'BranchProc.Probability',
    ),
    'BranchProc.Combinatorics.Sequence.Block': (
        'BranchProc.Probability',
        'BranchProc.Algebra.BigOperators.AdditivePath',
    ),
    'BranchProc.Probability.Sequence.Block': (
        'BranchProc.Probability.Process.RandomWalk',
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Sequence.Filtration': (
        'BranchProc.Probability.Process.RandomWalk',
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Sequence.IID.Blocks.StoppingTime': (
        'BranchProc.Algebra.BigOperators.AdditivePath',
        'BranchProc.Probability.Process.RandomWalk',
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Sequence.IndependentPrefix': (
        'BranchProc.Probability.Process.RandomWalk',
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Sequence.IID.Blocks.Prefix': (
        'BranchProc.Algebra.BigOperators.AdditivePath',
        'BranchProc.Algebra.Order.BigOperators.AdditivePath',
        'BranchProc.Probability.Process.RandomWalk',
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Sequence.IID.Blocks.Consecutive': (
        'BranchProc.Algebra.BigOperators.AdditivePath',
        'BranchProc.Algebra.Order.BigOperators.AdditivePath',
        'BranchProc.Probability.Process.RandomWalk',
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Analysis.Asymptotics.Scale.Basic': (
        'BranchProc.Probability',
    ),
    'BranchProc.Analysis.Asymptotics.Scale.Inverse.Basic': (
        'BranchProc.Probability',
    ),
    'BranchProc.Analysis.Asymptotics.Scale.Inverse.LevelMultiplicity': (
        'BranchProc.Probability',
    ),
    'BranchProc.Analysis.Asymptotics.Scale.Inverse.Superquadratic': (
        'BranchProc.Probability',
    ),
    'BranchProc.Analysis.Asymptotics.Scale.Block.Length': (
        'BranchProc.Probability',
    ),
    'BranchProc.Analysis.Asymptotics.Scale.Block.Partition': (
        'BranchProc.Probability',
    ),
    'BranchProc.Analysis.Asymptotics.Scale.Block.Count': (
        'BranchProc.Probability',
    ),
    'BranchProc.MeasureTheory.Measure.Levy.Basic': (
        'BranchProc.Probability',
    ),
    'BranchProc.MeasureTheory.Measure.CharacteristicFunction.Convolution': (
        'BranchProc.Probability',
    ),
    'BranchProc.MeasureTheory.Measure.CharacteristicFunction.PositiveDefinite': (
        'BranchProc.Probability',
    ),
    'BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Boundary.Basic': (
        'BranchProc.Probability.Process.RandomWalk',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.Process.Stable',
    ),
    'BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Basic': (
        'BranchProc.Probability.Process.RandomWalk',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.Process.Stable',
    ),
    'BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.Energy': (
        'BranchProc.Probability',
        'BranchProc.Probability.Process.RandomWalk',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.Process.Stable',
    ),
    'BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.Approximation': (
        'BranchProc.Probability',
        'BranchProc.Probability.Process.RandomWalk',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.Process.Stable',
    ),
    'BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Rate.FiniteUnion': (
        'BranchProc.Probability.Process.RandomWalk',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.Process.Stable',
    ),
    'BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Rate.Approximation': (
        'BranchProc.Probability.Process.RandomWalk',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.Process.Stable',
    ),
    'BranchProc.Topology.Order.UnitInterval.Time': (
        'BranchProc.Probability',
    ),
    'BranchProc.Topology.Order.UnitInterval.Rational': (
        'BranchProc.Probability',
    ),
    'BranchProc.Topology.Cadlag.Skorokhod.Path.TerminalLeft': (
        'BranchProc.Probability',
    ),
    'BranchProc.MeasureTheory.MeasurableSpace.CadlagPath.TerminalLeft': (
        'BranchProc.Probability.Process',
    ),
    'BranchProc.MeasureTheory.MeasurableSpace.CadlagPath.PathClass.StepCorridor.Boundary': (
        'BranchProc.Probability',
    ),
    'BranchProc.MeasureTheory.Measure.CadlagPath.ContinuityTimes': (
        'BranchProc.Probability',
    ),
    'BranchProc.MeasureTheory.Measure.CadlagPath.Support.Corridor': (
        'BranchProc.Probability',
    ),
    'BranchProc.MeasureTheory.Measure.CadlagPath.FiniteDimensional.Dense': (
        'BranchProc.Probability',
    ),
    'BranchProc.MeasureTheory.Measure.CadlagPath.Tightness': (
        'BranchProc.Probability',
    ),
    'BranchProc.MeasureTheory.Measure.CadlagPath.RangeCover': (
        'BranchProc.Probability',
    ),
    'BranchProc.MeasureTheory.Measure.CadlagPath.Corridor.Weight': (
        'BranchProc.Probability',
    ),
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
    'BranchProc.Algebra.Order.Monoid.Recurrence': (
        'BranchProc.Probability',
    ),
    'BranchProc.Probability.ConvergenceInDistribution.ContinuousMap.FiniteDimensional': (
        'BranchProc.Probability.Process',
    ),
    'BranchProc.Probability.ConvergenceInDistribution.CadlagPath.FiniteDimensional': (
        'BranchProc.Probability.Process',
    ),
    'BranchProc.Analysis.Fourier.PositiveDefinite': (
        'BranchProc.MeasureTheory.Measure.CharacteristicFunction',
        'BranchProc.Probability',
    ),
    'BranchProc.Analysis.Fourier.CosineTauberian.Kernel': (
        'BranchProc.Probability',
    ),
    'BranchProc.Analysis.Fourier.CosineTauberian.Inversion': (
        'BranchProc.Probability',
    ),
    'BranchProc.Analysis.Fourier.CosineTauberian.Mellin': (
        'BranchProc.Probability',
    ),
    'BranchProc.Analysis.Fourier.CosineTauberian.RegularVariation': (
        'BranchProc.Probability',
    ),
    'BranchProc.Probability.Distributions.CharacteristicFunction.Symmetrization.RegularVariation': (
        'BranchProc.Probability.Distributions.CharacteristicFunction.Tauberian',
        'BranchProc.Probability.Distributions.Stable.Attraction',
        'BranchProc.Analysis.Fourier.CosineTauberian.Inversion',
        'BranchProc.Analysis.Fourier.CosineTauberian.Mellin',
    ),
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
        'BranchProc.Probability.Distributions.Stable.Attraction',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.MeasureTheory.Measure.CharacteristicFunction.Nondegenerate': (
        'BranchProc.Probability.Distributions.Stable',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.Distributions.DomainOfAttraction.Basic': (
        'BranchProc.Probability.Distributions.Stable',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.Distributions.DomainOfAttraction.CharacteristicFunction': (
        'BranchProc.Probability.Distributions.Stable',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.Distributions.DomainOfAttraction.Block': (
        'BranchProc.Probability.Distributions.Stable',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.Distributions.Poisson.Moments': (
        'BranchProc.Probability.RandomMeasure',
        'BranchProc.Probability.Process',
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.RandomMeasure.Poisson.PointFamily.Basic': (
        'BranchProc.Probability.Process.Levy',
        'BranchProc.Probability.Process.Stable',
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.RandomMeasure.Poisson.RandomMeasure.Basic': (
        'BranchProc.Probability.Process.Levy',
        'BranchProc.Probability.Process.Stable',
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.RandomMeasure.Poisson.Integration.Integral': (
        'BranchProc.Probability.Process.Levy',
        'BranchProc.Probability.Process.Stable',
        'BranchProc.Probability.BranchingProcess',
        'BranchProc.Probability.BranchingRandomWalk',
    ),
    'BranchProc.Probability.Distributions.Moments.Truncated.TailIntegral': (
        'BranchProc.Probability.Distributions.Stable',
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Combinatorics.BranchingWalk',
    ),
    'BranchProc.Probability.BranchingProcess.Offspring.Law': (
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.BranchingProcess.GaltonWatson',
    ),
    'BranchProc.Probability.BranchingProcess.Offspring.Map': (
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.BranchingProcess.GaltonWatson',
    ),
    'BranchProc.Probability.BranchingProcess.Offspring.Count': (
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.BranchingProcess.GaltonWatson',
    ),
    'BranchProc.Probability.BranchingProcess.Offspring.PointMeasure': (
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.BranchingProcess.GaltonWatson',
    ),
    'BranchProc.Probability.BranchingProcess.Offspring.FieldLaw': (
        'BranchProc.Probability.BranchingRandomWalk',
        'BranchProc.Probability.BranchingProcess.GaltonWatson',
    ),
}
RANDOM_WALK_LAYER_PREFIX = 'BranchProc.Probability.Process.RandomWalk'
RANDOM_WALK_FORBIDDEN_PREFIXES = (
    'BranchProc.Combinatorics.Branching',
    'BranchProc.Combinatorics.BranchingWalk',
    'BranchProc.Probability.BranchingProcess',
    'BranchProc.Probability.BranchingRandomWalk',
)
ADDITIVE_PATH_LAYER_PREFIXES = (
    'BranchProc.Algebra.BigOperators.AdditivePath',
    'BranchProc.Algebra.Order.BigOperators.AdditivePath',
)
ADDITIVE_PATH_FORBIDDEN_PREFIXES = (
    'BranchProc.Probability',
    'BranchProc.Combinatorics.BranchingWalk',
)
LEAN_IMPORT_PARSER = Path(__file__).resolve().with_name("parse_lean_imports.lean")
MODULE_SYSTEM_REQUIRED_MODULES = (
    'BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Basic',
    'BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Basic',
    'BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer',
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
    required_roots = {"BranchProc", "BranchingProcessTest"}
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
