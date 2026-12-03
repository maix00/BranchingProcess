/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import all BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Normal.Tightness.Basic
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.Process
import BranchProc.Probability.Distributions.Stable.Attraction.Normal.Basic
public import BranchProc.Probability.Distributions.Stable.Gaussian.Basic
import BranchProc.Probability.Distributions.Moments.Real
import BranchProc.Probability.Distributions.Rademacher
public import BranchProc.Probability.Process.Stable.Brownian.Basic
public import BranchProc.Topology.Cadlag.Skorokhod.Topology
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import BrownianMotion.Gaussian.BrownianMotion

namespace BranchProc

/-!
# A pre-Brownian process from the Gaussian random-walk path limit

## Public declarations

- `exists_preBrownianReal_cadlag`: there is a probability space carrying a
  càdlàg process $B$ with independent increments
  $B_t-B_s\sim N(0,t-s)$ for $0\le s\le t$.
- `exists_brownianReal`: there is a probability space carrying a measurable
  Brownian process with continuous sample paths.

The construction takes a subsequential path-law limit of the centered
Rademacher walk through normal-domain tightness and the stable-process
existence theorem. This is the Gaussian functional limit used in the proof
of Wang Yiyang, *Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*, Chapter 3, Lemma 3.5. Path continuity is a separate
assertion from these finite-dimensional laws.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.NNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- A probability space carrying Gaussian Brownian finite-dimensional laws
and a càdlàg stable-Lévy realization exists without a Brownian witness as an
input. -/
theorem exists_preBrownianReal_cadlag :
    ∃ (Q : ProbabilityMeasure (ℕ → CadlagPath unitInterval ℝ))
      (B : ℝ≥0 → (ℕ → CadlagPath unitInterval ℝ) → ℝ),
      IsPreBrownianReal B (Q : Measure _) ∧
      IsStableLevyProcess 2 (gaussianReal 0 (1 : ℝ≥0)) B
        (Q : Measure _) := by
  have hRademacher : IsCenteredUnitSecondMoment rademacherMeasure := by
    constructor <;> rw [integral_rademacherMeasure] <;> norm_num
  have hSquare : Integrable (fun x : ℝ => x ^ 2) rademacherMeasure := by
    exact (memLp_two_iff_integrable_sq
      stronglyMeasurable_id.aestronglyMeasurable).mp
        hRademacher.memLp_two
  have hSecondPositive : 0 < ∫ x : ℝ, x ^ 2 ∂rademacherMeasure := by
    rw [hRademacher.2]
    norm_num
  have hDOA : IsInDomainOfAttractionAlong rademacherMeasure
      (gaussianReal 0 1) (fun n => Real.sqrt n) (fun _ => 0) := by
    simpa [hRademacher.2] using
      isInDomainOfAttractionAlong_gaussianReal_zero_one_of_centered_posSecondMoment
        rademacherMeasure hRademacher.1 hSecondPositive
  have hTight :=
    RandomWalk.FunctionalLimit.Normal.isTightMeasureSet_range_normalizedStepPathLaw_of_gaussian
      hDOA
  have hStable : IsStrictlyAlphaStable 2 (gaussianReal 0 1) :=
    isStrictlyAlphaStable_gaussianReal_zero (by norm_num)
  obtain ⟨Q, B, hB⟩ :=
    RandomWalk.FunctionalLimit.Stable.exists_stableLevyProcess_of_tightSource
      hDOA hStable hTight
  letI : IsProbabilityMeasure (Q : Measure (ℕ → CadlagPath unitInterval ℝ)) :=
    Q.property
  exact ⟨Q, B, hB.isPreBrownianReal_of_standardGaussian, hB⟩

/-- The Gaussian random-walk limit followed by BrownianMotion's
Kolmogorov–Chentsov construction supplies a genuine Brownian process. -/
theorem exists_brownianReal :
    ∃ (Q : ProbabilityMeasure (ℕ → CadlagPath unitInterval ℝ))
      (B : ℝ≥0 → (ℕ → CadlagPath unitInterval ℝ) → ℝ),
      IsBrownianReal B (Q : Measure _) ∧
      (∀ t, Measurable (B t)) ∧ ∀ ω, Continuous (B · ω) := by
  obtain ⟨Q, B, hB, _⟩ := exists_preBrownianReal_cadlag
  let Y := hB.mk B
  exact ⟨Q, Y, hB.isBrownianReal_mk, hB.measurable_mk, hB.continuous_mk⟩

end ProbabilityTheory

end
