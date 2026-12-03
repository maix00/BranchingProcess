/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import Mathlib.Basic.Real.Basic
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
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.DriftedTube.FiniteVarianceLower.Lemmas.Staircase.Concrete.UpperBound
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.DriftedTube.FiniteVarianceLower.Lemmas.Staircase.Setup.EntranceBridge
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Entrance.Robust.Measurability

namespace BranchProc

/-!
# Upper-endpoint staircase after a robust entrance

## Internal proof declarations

The supporting lemma in this file is:

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.DriftedTube.exists_concreteStaircaseUpperEndpointLowerBound_of_robustEntrance`:
  the robust diffusive entrance event, the shared horizontal-block
  estimates, and the final upper window imply
  $\mathbb P(E_{\rm upper})\ge\exp(-d'L/\Delta^2)$.

This uses the same entrance event as the first part of Wang Yiyang,
*Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*,
Chapter 3, proof of Lemma 3.5.
-/

open _root_.BranchProc.Combinatorics.Sequence

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Entrance

namespace ProbabilityTheory.RandomWalk.SmallDeviation.DriftedTube
open _root_.ProbabilityTheory

/-- A robust entrance and the rising staircase yield the upper-endpoint
finite-width lower bound. -/
lemma exists_concreteStaircaseUpperEndpointLowerBound_of_robustEntrance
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
        0 ≤ drift → 0 ≤ blockRate →
        10 * drift * (blockLength : ℝ) < globalWidth ^ 3 →
        (∀ j, j < tailMergedBlockCount entrance horizon blockLength →
          let width := staircaseTubeWidth globalWidth drift
            (tailMergedBlockLength entrance horizon blockLength) j
          let v₁ := staircaseUpperEndpointLowerFraction
            (tailMergedBlockCount entrance horizon blockLength)
            globalWidth drift endpointFraction
            (tailMergedBlockLength entrance horizon blockLength) j
          let v₂ := staircaseUpperEndpointUpperFraction
            (tailMergedBlockCount entrance horizon blockLength)
            globalWidth drift endpointFraction
            (tailMergedBlockLength entrance horizon blockLength) j
          let narrowedWidth := staircaseBinWidth m * width
          width₀ ≤ ⌊narrowedWidth⌋₊ ∧
          1 / margin ≤ narrowedWidth ∧
          ratio₀ * (⌊narrowedWidth⌋₊) ^ 2 ≤
            tailMergedBlockLength entrance horizon blockLength j ∧
          narrowedRate * globalWidth ^ 2 ≤
            blockRate * (⌊narrowedWidth⌋₊ : ℝ) ^ 2 ∧
          (j + 1 < tailMergedBlockCount entrance horizon blockLength →
            staircaseBinEndpointLowerFraction m v₁ + margin ≤
              uInterior ∧
            vInterior + margin ≤
              staircaseBinEndpointUpperFraction m v₂) ∧
          (¬j + 1 < tailMergedBlockCount entrance horizon blockLength →
            staircaseBinEndpointLowerFraction m v₁ + margin ≤
              uFinal ∧
            vFinal + margin ≤
              staircaseBinEndpointUpperFraction m v₂)) →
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
    exists_concreteStaircaseUpperEndpointLowerBound
      hν hsigma m hm huInterior huvInterior hvInterior
        huFinal huvFinal hvFinal hrate
  refine ⟨width₀, ratio₀, ?_⟩
  intro entrance horizon blockLength margin globalWidth drift base
    endpointFraction blockRate totalRate hremaining hblockLength
    hglobalWidth hmargin hdrift hblockRate hcost hparameters
    hentranceProbability
  let initial := robustMovingTransitionEvent entrance globalWidth drift (-base)
  have hcost' : 2 * drift * (blockLength : ℝ) < globalWidth ^ 3 := by
    have hnonneg : 0 ≤ drift * (blockLength : ℝ) := by positivity
    nlinarith [hcost]
  apply hfinite entrance horizon blockLength initial margin globalWidth
    drift base endpointFraction blockRate totalRate (by omega)
    hblockLength (by omega)
    (measurableSet_robustMovingTransitionEvent entrance globalWidth
      drift (-base))
    hglobalWidth hmargin hdrift hblockRate hcost'
  · intro increment hinc
    exact robustEntrance_entersFirstCentralWindow hremaining
      hblockLength hglobalWidth hdrift hcost hinc
  · exact hparameters
  · intro increment hinc time htime htimeUpper
    exact robustEntrance_staysInTiltedTube hinc time htime htimeUpper
  · exact hentranceProbability

end ProbabilityTheory.RandomWalk.SmallDeviation.DriftedTube

end
