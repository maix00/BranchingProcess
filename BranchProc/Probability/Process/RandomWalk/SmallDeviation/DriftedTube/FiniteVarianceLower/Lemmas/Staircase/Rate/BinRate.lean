/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.EndpointWindow.RealWidthLower
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.DriftedTube.FiniteVarianceLower.Lemmas.Staircase.Binning.Parameters
import all BranchProc.Probability.Process.RandomWalk.SmallDeviation.DriftedTube.FiniteVarianceLower.Lemmas.Staircase.Setup.Binning

namespace BranchProc
/-!
# Uniform exponential bound for narrowed staircase bins

## Internal proof declarations

For every bin $l<m$, the fixed narrowed tube has the common exponential lower bound

$$
\operatorname{ofReal}\!\left(\exp\!\left(-\frac{d n}{W^2}\right)\right)
\leq \operatorname{horizontalTubeEndpointWindowProbability}(H_l,n),
$$

once the integer width and block length exceed the shared thresholds.
The supporting lemma in this file is:

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.DriftedTube.exists_uniform_staircaseBinProbability_ge_exp`:
  after choosing finitely many narrowed tubes, fixed interior terminal
  fractions, and a common margin, one width and time-ratio threshold
  controls every bin. A quantitative comparison of the rounded narrowed
  width with the global width gives the exponential bound at the latter.

This is the fixed-spatial-bin application of Wang Yiyang,
*Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*,
Chapter 3, Lemma 3.1(ii), inside the proof of Lemma 3.5.
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

namespace ProbabilityTheory.RandomWalk.SmallDeviation.DriftedTube
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube

/-- The finitely many narrowed horizontal tubes have a common real-width
threshold, and their probability bounds use the global width exponent. -/
lemma exists_uniform_staircaseBinProbability_ge_exp
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {sigma d u v : ℝ}
    (hν : IsCenteredSecondMoment ν (sigma ^ 2))
    (hsigma : 0 < sigma)
    (m : ℕ) (hm : 2 ≤ m)
    (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hd : (Real.pi ^ 2 / 2) * sigma ^ 2 < d) :
    ∃ width₀ ratio₀ : ℕ,
      ∀ width v₁ v₂ margin globalWidth target : ℝ,
        0 < width → 0 < margin → 0 < globalWidth →
        width₀ ≤ ⌊width⌋₊ → 1 / margin ≤ width →
        staircaseBinEndpointLowerFraction m v₁ + margin ≤ u →
        v + margin ≤ staircaseBinEndpointUpperFraction m v₂ →
        d * globalWidth ^ 2 ≤ target * (⌊width⌋₊ : ℝ) ^ 2 →
        ∀ horizon : ℕ,
          ratio₀ * (⌊width⌋₊) ^ 2 ≤ horizon →
          ∀ l : ℕ, l < m →
            ENNReal.ofReal (Real.exp
              (-target * (horizon : ℝ) / globalWidth ^ 2)) ≤
            horizontalTubeEndpointWindowProbability
              (iidSequenceLaw ν) (staircaseBinTubeParameter m l)
              width horizon
              (staircaseBinEndpointLowerFraction m v₁)
              (staircaseBinEndpointUpperFraction m v₂) := by
  let parameter : Fin m → ℝ := fun l => staircaseBinTubeParameter m l
  obtain ⟨width₀, ratio₀, huniform⟩ :=
    exists_uniform_finiteRealWidthTubeProbability_ge_exp
      hν hsigma parameter (fun _ => u) (fun _ => v)
        (fun l => staircaseBinTubeParameter_pos hm l.isLt)
        (fun _ => staircaseBinTubeParameter_lt_one hm)
        (fun _ => hu) (fun _ => huv) (fun _ => hv) hd
  refine ⟨max 1 width₀, ratio₀, ?_⟩
  intro width v₁ v₂ margin globalWidth target
    hwidth hmargin hglobalWidth hwidth₀ hwidthMargin
    hmarginLower hmarginUpper hscale horizon hratio l hl
  have hfloor : 0 < (⌊width⌋₊ : ℝ) := by
    have hfloorGe : 1 ≤ ⌊width⌋₊ := by
      exact (le_max_left _ _).trans hwidth₀
    exact_mod_cast hfloorGe
  have hwidth₀' : width₀ ≤ ⌊width⌋₊ :=
    (le_max_right _ _).trans hwidth₀
  have hsource := huniform ⟨l, hl⟩ width
    (staircaseBinEndpointLowerFraction m v₁)
    (staircaseBinEndpointUpperFraction m v₂)
    margin hwidth hmargin hwidth₀' hwidthMargin
    hmarginLower hmarginUpper horizon hratio
  have hrate : d / (⌊width⌋₊ : ℝ) ^ 2 ≤
      target / globalWidth ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hfloor)
      (sq_pos_of_pos hglobalWidth)).2
    nlinarith [hscale]
  have hmul := mul_le_mul_of_nonneg_right hrate
    (Nat.cast_nonneg horizon : 0 ≤ (horizon : ℝ))
  have hexponent :
      -target * (horizon : ℝ) / globalWidth ^ 2 ≤
      -d * (horizon : ℝ) / (⌊width⌋₊ : ℝ) ^ 2 := by
    calc
      -target * (horizon : ℝ) / globalWidth ^ 2 =
          -(target / globalWidth ^ 2 * (horizon : ℝ)) := by ring
      _ ≤ -(d / (⌊width⌋₊ : ℝ) ^ 2 * (horizon : ℝ)) :=
        neg_le_neg hmul
      _ = -d * (horizon : ℝ) / (⌊width⌋₊ : ℝ) ^ 2 := by ring
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexponent)).trans
    hsource

end ProbabilityTheory.RandomWalk.SmallDeviation.DriftedTube

end
