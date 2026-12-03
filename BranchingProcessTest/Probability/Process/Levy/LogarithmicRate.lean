/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.LogarithmicRate
public import BranchProc.Probability.MeasureTheory.Asymptotics.LogarithmicRate
public import BranchProc.Probability.Distributions.Gaussian.Interval

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

/-!
The Gaussian endpoint has no additional increment-moment, target-rate,
boundary-nullity, full-prefix positivity or tightness premise. Its two-sided
CDF condition is derived from strict index-two stability. We consume the
actual process log-rate at `kₙ⌊κ(xₙ)⌋`, not just the stable reference rate.
The scalar logarithmic bound also permits eventually finite ENNReal values
larger than one, so it is not restricted to a probability-space wrapper.
-/

example {ι : Type*} {l : Filter ι} {p : ι → ℝ≥0∞} {lower upper : ℝ≥0∞}
    (hl : 0 < lower) (hlTop : lower ≠ ⊤) (hu : 0 < upper) (huTop : upper ≠ ⊤)
    (hf : ∀ᶠ i in l, p i ≠ ⊤)
    (hlo : lower ≤ l.liminf p) (hup : l.limsup p ≤ upper) :
    ∀ᶠ i in l, 0 < p i ∧
      Real.log lower.toReal - Real.log 2 ≤ Real.log (p i).toReal ∧
      Real.log (p i).toReal ≤ Real.log upper.toReal + Real.log 2 :=
  eventually_log_bounds_of_liminf_limsup hl hlTop hu huTop hf hlo hup (by norm_num)

example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {Y : ℝ≥0 → Ω' → ℝ} (hY : IsStableLevyProcess 2 (μ : Measure ℝ) Y P')
    {B scale : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ) B (fun _ => 0))
    (hinverse : Tendsto (fun n => stableScaleTime 2 (ν : Measure ℝ) (B n) / (n : ℝ))
      atTop (nhds 1)) (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / B n) atTop (nhds 0)) :
    ∃ C : ℝ, C < 0 ∧ ∃ k : ℕ → ℕ, (∀ n, 0 < k n) ∧ Monotone k ∧
      Tendsto k atTop atTop ∧ Tendsto (fun n => (k n : ℝ)⁻¹ *
        Real.log (P (fullSegmentCorridorEvent X 0
          ((k n * Asymptotics.floorBlockLength
            (fun n => stableScaleTime 2 (ν : Measure ℝ) (scale n)) n : ℕ) : ℝ≥0)
          (-scale n) (scale n))).toReal) atTop (nhds C) := by
  obtain ⟨v, hv, hμ⟩ := hY.increments.strictlyStable.exists_gaussianReal_zero
  have hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1 := by
    simpa only [hμ] using cdf_gaussianReal_zero_lt_one hv
  obtain ⟨C, hC, _, k, hk, hmono, htop, _, _, _, _, _, _, _, _, hlog, _⟩ :=
    h.exists_slow_inverseTime_corridor_logRate ν μ hν hY hDOA
      (by intro hh; norm_num at hh) hinverse hscale hsmall hcdf
  refine ⟨C, hC, k, hk, hmono, htop, ?_⟩
  have hw (n : ℕ) : ((k n : ℝ) ^ (1 / (2 : ℝ)))⁻¹ ^ (2 : ℝ) = (k n : ℝ)⁻¹ := by
    rw [Real.inv_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (2 : ℝ)]
    congr 1
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  simpa only [hw] using hlog

example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hs : HasStationaryIncrements X P) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {Y : ℝ≥0 → Ω' → ℝ} (hY : IsStableLevyProcess 2 (μ : Measure ℝ) Y P')
    {B scale : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ) B (fun _ => 0))
    (hinverse : Tendsto (fun n => stableScaleTime 2 (ν : Measure ℝ) (B n) / (n : ℝ))
      atTop (nhds 1)) (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / B n) atTop (nhds 0)) :
    ∃ C : ℝ, C < 0 ∧
      (∀ᶠ n : ℕ in atTop,
        0 < P (fullSegmentCorridorEvent X 0 (n : ℝ≥0) (-scale n) (scale n))) ∧
      Tendsto (fun n => stableScaleTime 2 (ν : Measure ℝ) (scale n) / (n : ℝ) *
        Real.log (P (fullSegmentCorridorEvent X 0 (n : ℝ≥0) (-scale n) (scale n))).toReal)
        atTop (nhds C) := by
  obtain ⟨v, hv, hμ⟩ := hY.increments.strictlyStable.exists_gaussianReal_zero
  have hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1 := by
    simpa only [hμ] using cdf_gaussianReal_zero_lt_one hv
  have hH : Tendsto (fun n : ℕ => ((n : ℝ≥0) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [NNReal.coe_natCast, div_self (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
  obtain ⟨C, hC, _, hp, hr⟩ := BranchProc.ProbabilityTheory.HasIndepIncrements.corridor_logRate_of_stable_attraction (h := h) hs h0 hr ν μ hν hY hDOA
    (by intro hh; norm_num at hh) hinverse hscale hsmall hH hcdf
  exact ⟨C, hC, hp, by simpa only [one_mul] using hr⟩

/- The source horizon is n/2+1/3, so no integer-time replacement is available. -/
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hs : HasStationaryIncrements X P) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {Y : ℝ≥0 → Ω' → ℝ} (hY : IsStableLevyProcess 2 (μ : Measure ℝ) Y P')
    {B scale : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ) B (fun _ => 0))
    (hinverse : Tendsto (fun n => stableScaleTime 2 (ν : Measure ℝ) (B n) / (n : ℝ))
      atTop (nhds 1)) (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / B n) atTop (nhds 0)) :
    ∃ C : ℝ, C < 0 ∧
      (∀ᶠ n : ℕ in atTop,
        0 < P (fullSegmentCorridorEvent X 0 ((n : ℝ≥0) / 2 + 1 / 3) (-scale n) (scale n))) ∧
      Tendsto (fun n => stableScaleTime 2 (ν : Measure ℝ) (scale n) / (n : ℝ) *
        Real.log (P (fullSegmentCorridorEvent X 0 ((n : ℝ≥0) / 2 + 1 / 3) (-scale n) (scale n))).toReal)
        atTop (nhds (C / 2)) := by
  obtain ⟨v, hv, hμ⟩ := hY.increments.strictlyStable.exists_gaussianReal_zero
  have hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1 := by
    simpa only [hμ] using cdf_gaussianReal_zero_lt_one hv
  have hsmallTime : Tendsto (fun n : ℕ => (1 / 3 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 3 : ℝ)
  have hH : Tendsto (fun n : ℕ => (((n : ℝ≥0) / 2 + 1 / 3 : ℝ≥0) : ℝ) / (n : ℝ))
      atTop (nhds (1 / 2 : ℝ)) := by
    have hsum := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hsmallTime
    simp only [add_zero] at hsum
    apply hsum.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 1 / 2 + (1 / 3 : ℝ) / (n : ℝ) = ((n : ℝ) / 2 + 1 / 3) / (n : ℝ)
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hnR]
    <;> ring
  obtain ⟨C, hC, _, hp, hr⟩ := BranchProc.ProbabilityTheory.HasIndepIncrements.corridor_logRate_of_stable_attraction (h := h) hs h0 hr ν μ hν hY hDOA
    (by intro hh; norm_num at hh) hinverse hscale hsmall hH hcdf
  exact ⟨C, hC, hp, by simpa only [div_eq_mul_inv, mul_comm, one_mul] using hr⟩

#print axioms BranchProc.ProbabilityTheory.eventually_log_bounds_of_liminf_limsup
#print axioms BranchProc.ProbabilityTheory.HasPowerLawSmallDeviationRate.tendsto_mul_log_of_radius_ratio
#print axioms BranchProc.ProbabilityTheory.HasPowerLawSmallDeviationRate.spatialScale
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.corridor_probability_bounds_of_timeRatio
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.exists_slow_inverseTime_corridor_logRate

#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.corridor_logRate_of_stable_attraction

#print axioms BranchProc.Asymptotics.tendsto_floorBlockCount_mul_length_div_nat
