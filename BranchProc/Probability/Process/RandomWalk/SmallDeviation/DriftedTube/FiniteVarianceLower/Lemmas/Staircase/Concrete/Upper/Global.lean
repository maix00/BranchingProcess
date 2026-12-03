/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import BranchProc.Algebra.BigOperators.AdditivePath.Basic
import BranchProc.Probability.Distributions.Moments.Real
import BranchProc.Probability.Sequence.Filtration
import BranchProc.Probability.Sequence.IID.Basic
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.DriftedTube.FiniteVarianceLower.Lemmas.Staircase.Setup.Binning
import BranchProc.Combinatorics.Sequence.TailMergedBlock
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.DriftedTube.FiniteVarianceLower.Lemmas.Staircase.Setup.BlockTube
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.DriftedTube.FiniteVarianceLower.Lemmas.Staircase.Setup.EndpointWindow
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.DriftedTube.EndpointWindow.Basic
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.DriftedTube.EndpointWindow.Reflection
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Entrance.Robust.Event
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.DriftedTube.FiniteVarianceLower.Lemmas.Staircase.Concrete.Upper.Entrance
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.DriftedTube.FiniteVarianceLower.Lemmas.Staircase.GlobalConditions

namespace BranchProc

/-!
# Upper-endpoint bound from global staircase conditions

## Internal proof declarations

The supporting lemma in this file is:

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.DriftedTube.exists_concreteStaircaseUpperEndpointLowerBound_of_globalConditions`:
  global block-width, time, rate, and endpoint inequalities together
  with the entrance bound imply
  $\mathbb P(E_{\rm upper})\ge\exp(-d'L/\Delta^2)$.

This is the common-threshold form of the symmetric construction in
Wang Yiyang, *Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*, Chapter 3, proof of Lemma 3.5.
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Entrance

namespace ProbabilityTheory.RandomWalk.SmallDeviation.DriftedTube
open _root_.ProbabilityTheory

/-- Global staircase conditions imply the upper-endpoint lower bound. -/
lemma exists_concreteStaircaseUpperEndpointLowerBound_of_globalConditions
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {sigma narrowedRate uInterior vInterior uFinal vFinal : ℝ}
    (hν : IsCenteredSecondMoment ν (sigma ^ 2))
    (hsigma : 0 < sigma)
    (m : ℕ) (hm : 2 ≤ m)
    (huInterior : 0 < uInterior)
    (huvInterior : uInterior < vInterior)
    (hvInterior : vInterior < 1)
    (huFinal : 0 < uFinal)
    (huvFinal : uFinal < vFinal)
    (hvFinal : vFinal < 1)
    (hrate : (Real.pi ^ 2 / 2) * sigma ^ 2 < narrowedRate) :
    ∃ width₀ ratio₀ : ℕ,
      ∀ (entrance horizon blockLength : ℕ)
        (margin globalWidth drift base endpointFraction
          blockRate totalRate : ℝ),
        entrance + 2 * blockLength ≤ horizon →
        0 < blockLength → 0 < globalWidth → 0 < margin →
        0 ≤ drift → 0 ≤ endpointFraction → 0 ≤ blockRate →
        10 * drift * (blockLength : ℝ) < globalWidth ^ 3 →
        width₀ ≤ ⌊staircaseBinWidth m * (globalWidth / 2)⌋₊ →
        1 / margin ≤ staircaseBinWidth m * (globalWidth / 2) →
        ratio₀ * ⌊staircaseBinWidth m * globalWidth⌋₊ ^ 2 ≤
          blockLength →
        narrowedRate * globalWidth ^ 2 ≤
          blockRate *
            (⌊staircaseBinWidth m *
              (globalWidth - 2 * drift * (blockLength : ℝ) /
                globalWidth ^ 2)⌋₊ : ℝ) ^ 2 →
        ((globalWidth / 3 +
            (2 / 3 : ℝ) *
              (2 * drift * (blockLength : ℝ) / globalWidth ^ 2)) /
            (globalWidth -
              2 * drift * (blockLength : ℝ) / globalWidth ^ 2)) /
          staircaseBinWidth m + margin ≤ uInterior →
        vInterior + margin ≤
          ((2 / 3 : ℝ) - 1 / (3 * (m : ℝ))) /
            staircaseBinWidth m →
        (max (1 - endpointFraction) 0 * globalWidth /
            (globalWidth -
              2 * drift * (blockLength : ℝ) / globalWidth ^ 2)) /
          staircaseBinWidth m + margin ≤ uFinal →
        vFinal + margin ≤
          (1 - 1 / (3 * (m : ℝ))) /
            staircaseBinWidth m →
        Real.exp (-(totalRate - blockRate) * (horizon : ℝ) /
          globalWidth ^ 2) ≤
          (iidSequenceLaw ν).real
            (robustMovingTransitionEvent entrance globalWidth drift
              (-base)) →
        Real.exp (-totalRate * (horizon : ℝ) / globalWidth ^ 2) ≤
          (iidSequenceLaw ν).real
            (driftedTubeUpperEndpointWindowEvent horizon globalWidth
              drift base endpointFraction) := by
  obtain ⟨width₀, ratio₀, hfinite⟩ :=
    exists_concreteStaircaseUpperEndpointLowerBound_of_robustEntrance
      hν hsigma m hm huInterior huvInterior hvInterior
        huFinal huvFinal hvFinal hrate
  refine ⟨width₀, ratio₀, ?_⟩
  intro entrance horizon blockLength margin globalWidth drift base
    endpointFraction blockRate totalRate hremaining hblockLength
    hglobalWidth hmargin hdrift hendpoint hblockRate hcost
    hfloorThreshold hmarginWidth htime hrate' hinteriorLower
    hinteriorUpper hfinalLower hfinalUpper hentranceProbability
  apply hfinite entrance horizon blockLength margin globalWidth drift
    base endpointFraction blockRate totalRate hremaining hblockLength
    hglobalWidth hmargin hdrift hblockRate hcost
  · exact staircaseUpperEndpointBlockConditions_of_global (by omega)
      hblockLength hm hglobalWidth hdrift hendpoint hblockRate hcost
      hfloorThreshold hmarginWidth htime hrate' hinteriorLower
      hinteriorUpper hfinalLower hfinalUpper
  · exact hentranceProbability

end ProbabilityTheory.RandomWalk.SmallDeviation.DriftedTube

end
