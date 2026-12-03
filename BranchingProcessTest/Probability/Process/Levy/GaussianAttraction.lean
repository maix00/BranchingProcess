/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.PathLaw
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Normal.Tightness.Basic

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Set
open scoped _root_.NNReal _root_.ENNReal _root_.Topology

/-!
Reference variance four means standard deviation two, hence normalization
`2Bₙ`. An explicitly negative finite prefix must remain permitted. The
index-two functional limit call has neither a finite-variance premise for
increments nor a separate normality/variance or tightness input for the limit.
-/

example {ν : Measure ℝ} [IsProbabilityMeasure ν] {B center : ℕ → ℝ}
    (h : IsInDomainOfAttractionAlong ν (gaussianReal 0 4) B center) :
    IsInDomainOfAttractionAlong ν (gaussianReal 0 1) (fun n => 2 * B n) center := by
  have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa only [NNReal.coe_ofNat, hsqrt] using
    h.standardize_gaussian_limit (by norm_num : (4 : ℝ≥0) ≠ 0)

example {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℕ → ℝ}
    (h : IsInDomainOfAttractionAlong ν (gaussianReal 0 1) B (fun _ => 0)) :
    ∃ scale : ℕ → ℝ, (∀ n ≤ 37, scale n = -1) ∧
      IsTightMeasureSet (Set.range fun n =>
        RandomWalk.normalizedStepPathLaw ν scale n) := by
  let scale (n : ℕ) := if n ≤ 37 then -1 else B n
  have heq : B =ᶠ[atTop] scale := by
    filter_upwards [eventually_gt_atTop (37 : ℕ)] with n hn
    simp only [scale, ite_eq_right (not_le_of_gt hn)]
  exact ⟨scale, fun n hn => by simp only [scale, ite_eq_left hn],
    RandomWalk.FunctionalLimit.Normal.isTightMeasureSet_range_normalizedStepPathLaw_of_gaussian
      (h.congr_normalization heq)⟩

example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {Y : ℝ≥0 → Ω' → ℝ} (hY : IsStableLevyProcess 2 (μ : Measure ℝ) Y P')
    {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ) B (fun _ => 0)) :
    Tendsto (fun n : ℕ => (h.unitIntervalPathLaw (n : ℝ≥0)).map
      (Skorokhod.scalePath (B n)⁻¹)) atTop (𝓝 (hY.toIsLevyProcess.unitIntervalPathLaw 1)) := by
  exact h.tendsto_normalizedPathLaw_of_stable_attraction ν μ hν hY hDOA
    (by intro htwo; norm_num at htwo)

#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.congr_normalization
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.standardize_gaussian_limit
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.eventually_shortIncrement_bound_of_discreteMaximum
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.eventually_shortMaximum_bound_of_incrementBound
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.exists_shortMaximum_constants_of_gaussian_attraction
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.isTightMeasureSet_normalizedPathLaws_of_gaussian_attraction
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.exists_eventually_partitionBound_of_shortMaximum
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.isTightMeasureSet_normalizedPathLaws_of_shortMaximum
