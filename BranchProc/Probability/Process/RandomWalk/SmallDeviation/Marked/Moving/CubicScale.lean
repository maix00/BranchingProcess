/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.ContinuousLower
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Gaussian
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.EscapeRate
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
public import BranchProc.Probability.Distributions.Gaussian.Interval
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.SpecialCases.IndexTwo
public import BranchProc.Probability.Distributions.Stable.Attraction.Normal.Basic

/-!
# Marked continuous corridor endpoint estimates at the cubic scale

* `eventually_continuousCorridorEndpointLowerRate_of_gaussianDomain`: the Gaussian constant.
* `eventually_continuousCorridorEndpointLowerRate_at_cubic_scale`: the finite-variance
  rate at arbitrary integer horizons with a positive limiting horizon ratio.

See B. Mallein, *Branching random walk with selection at critical rate*,
arXiv:1502.07390v3, Lemmas 2.5 and 3.3, in the reflected convention.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter BranchProc.ProbabilityTheory
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open BranchProc.Skorokhod.PathClass.StepCorridor
open scoped ENNReal NNReal Topology

namespace BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked

/-- Standard Gaussian attraction fixes the full-width marked moving-corridor
rate. No independence is assumed between the increment and its mark. -/
theorem eventually_continuousCorridorEndpointLowerRate_of_gaussianDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) (gaussianReal 0 1) B (fun _ => 0))
    (lower upper : C(unitInterval, ℝ)) (left right terminal radius D : ℝ)
    (hw : ∀ t, lower t < upper t) (hl : lower ⊥ < left) (hlr : left ≤ right)
    (hu : right < upper ⊥) (htl : lower ⊤ < terminal) (htu : terminal < upper ⊤)
    (hradius : 0 < radius)
    (hD : D < -(Real.pi ^ 2) / 2 * continuousBoundaryRealEnergy 2 lower upper)
    (scale threshold : ℕ → ℝ) (horizon : ℕ → ℕ)
    (hscale : Tendsto scale atTop atTop) (hH : ∀ᶠ n in atTop, 0 < horizon n)
    (hsmall : Tendsto (fun n => stableScaleTime 2 (ν.map Prod.fst) (scale n) /
      (horizon n : ℝ)) atTop (𝓝 0))
    (htail : Tendsto (fun n => stableScaleTime 2 (ν.map Prod.fst) (scale n) *
      ν.real {z | threshold n < z.2}) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc left right,
      ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) /
        stableScaleTime 2 (ν.map Prod.fst) (scale n))) ≤
        iidSequenceLaw ν (movingCorridorEndpointEvent
          (fun k => Set.Icc
            (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / horizon n)) * scale n)
            (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / horizon n)) * scale n))
          0 (threshold n) 0 (horizon n) (x * scale n)
          (Set.Icc ((terminal-radius)*scale n) ((terminal+radius)*scale n))) := by
  let : IsProbabilityMeasure (ν.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hs : IsStrictlyAlphaStable 2 (gaussianReal 0 1) :=
    isStrictlyAlphaStable_gaussianReal_zero (v := 1) (by norm_num)
  have hcdf := cdf_gaussianReal_zero_lt_one (v := 1) (by norm_num)
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hLower⟩ :=
    exists_continuousCorridorEndpointLowerRate_of_stableDomain ν hDOA hs.isAlphaStable hcdf
  have hone : Tendsto (fun n => stableScaleTime 2 (ν.map Prod.fst) (B n)/(n:ℝ))
      atTop (𝓝 (1:ℝ)) := by
    simpa using hDOA.tendsto_stableScaleTime_div_of_gaussian (by norm_num : (1:ℝ≥0) ≠ 0)
  have hd1 : d = 1 := tendsto_nhds_unique hclock hone
  let hX := iidUnitPathBlockProcess_isStableLevyProcess hP
  let : IsProbabilityMeasure (iidUnitPathBlockLaw (P : Measure (CadlagPath unitInterval ℝ))) :=
    iidUnitPathBlockLaw_isProbabilityMeasure _
  have hC := HasStableProcessEscapeRate.fullWidthCoefficient_eq_neg_pi_sq_div_two hEscape hX
  have hD' : D < d*C*2^(2:ℝ)*continuousBoundaryRealEnergy 2 lower upper := by
    rw [hd1, one_mul, hC]
    exact hD
  exact hLower lower upper left right terminal radius D hw hl hlr hu htl htu hradius hD'
    scale threshold horizon hscale hH hsmall htail

/-- Marked endpoint lower bound on the finite-variance cubic space-time scale. -/
theorem eventually_continuousCorridorEndpointLowerRate_at_cubic_scale
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hcenter : ∫ x, x ∂(ν.map Prod.fst) = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂(ν.map Prod.fst))
    (lower upper : C(unitInterval, ℝ)) (left right terminal radius : ℝ)
    (hw : ∀ t, lower t < upper t) (hl : lower ⊥ < left) (hlr : left ≤ right)
    (hu : right < upper ⊥) (htl : lower ⊤ < terminal) (htu : terminal < upper ⊤)
    (hradius : 0 < radius)
    (reference horizon : ℕ → ℕ) (href : Tendsto reference atTop atTop) {t : ℝ}
    (htpos : 0 < t) (ht : Tendsto (fun n => (horizon n : ℝ) / (reference n : ℝ)) atTop (𝓝 t))
    (threshold : ℕ → ℝ)
    (htail : Tendsto (fun n => ((reference n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
      ν.real {z | threshold n < z.2}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc left right,
      ENNReal.ofReal (Real.exp ((-(Real.pi ^ 2) / 2 *
        continuousBoundaryRealEnergy 2 lower upper * t * (∫ x, x ^ 2 ∂(ν.map Prod.fst)) - η) *
        (reference n : ℝ) ^ (1/3 : ℝ))) ≤
        iidSequenceLaw ν (movingCorridorEndpointEvent
          (fun k => Set.Icc
            (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / horizon n)) *
              (reference n : ℝ) ^ (1/3 : ℝ))
            (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / horizon n)) *
              (reference n : ℝ) ^ (1/3 : ℝ)))
          0 (threshold n) 0 (horizon n) (x * (reference n : ℝ) ^ (1/3 : ℝ))
          (Set.Icc ((terminal-radius)*(reference n : ℝ) ^ (1/3 : ℝ))
            ((terminal+radius)*(reference n : ℝ) ^ (1/3 : ℝ)))) := by
  let μ := ν.map Prod.fst
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  let a : ℕ → ℝ := fun n => (reference n : ℝ) ^ (1 / 3 : ℝ)
  let v := ∫ x, x ^ 2 ∂μ
  let E := continuousBoundaryRealEnergy 2 lower upper
  let D := -(Real.pi ^ 2) / 2 * E - η / (2 * t * v)
  have hv : 0 < v := hvar
  have htv : 0 < 2 * t * v := by positivity
  have ha : Tendsto a atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp (tendsto_natCast_atTop_atTop.comp href)
  have hint : Integrable (fun x : ℝ => x ^ 2) μ := Integrable.of_integral_ne_zero hvar.ne'
  have hratio := tendsto_cubicScaleClock_horizon_of_reference μ hint reference horizon href ht
  have hH : ∀ᶠ n in atTop, 0 < horizon n := by
    filter_upwards [ht.eventually (lt_mem_nhds htpos)] with n hn
    by_contra h
    have hz : horizon n = 0 := Nat.eq_zero_of_not_pos h
    simp [hz] at hn
  have hsmall : Tendsto (fun n => stableScaleTime 2 μ (a n) / (horizon n : ℝ)) atTop (𝓝 0) := by
    have h := (hratio.inv₀ (by positivity : t * v ≠ 0)).mul (tendsto_inv_atTop_zero.comp ha)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [href.eventually (eventually_gt_atTop 0)] with n hn
    have haR : 0 < a n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    change ((horizon n : ℝ) / (stableScaleTime 2 μ (a n) * a n))⁻¹ * (a n)⁻¹ =
      stableScaleTime 2 μ (a n) / (horizon n : ℝ)
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    field_simp [haR.ne']
  have htail' : Tendsto (fun n => stableScaleTime 2 μ (a n) *
      ν.real {z | threshold n < z.2}) atTop (𝓝 0) := by
    have h := ((tendsto_stableScaleTime_two_div_sq_of_integrable μ hint hv).comp ha).mul htail
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [ha.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    change stableScaleTime 2 μ (a n) / (a n)^2 * ((a n)^2 *
      ν.real {z | threshold n < z.2}) = _
    field_simp [hn.ne']
  have hDOA := isInDomainOfAttractionAlong_gaussianReal_zero_one_of_centered_posSecondMoment μ hcenter hvar
  have hD : D < -(Real.pi ^ 2) / 2 * E := sub_lt_self _ (div_pos hη htv)
  have hbound := eventually_continuousCorridorEndpointLowerRate_of_gaussianDomain
    ν hDOA lower upper left right terminal radius D hw hl hlr hu htl htu hradius hD
      a threshold horizon ha hH hsmall htail'
  have hlim : Tendsto (fun n => D * ((horizon n : ℝ) /
      (stableScaleTime 2 μ (a n) * a n))) atTop (𝓝 (D * (t * v))) := hratio.const_mul D
  have hlt : -(Real.pi ^ 2) / 2 * E * t * v - η < D * (t * v) := by
    dsimp [D]
    have heq : η / (2 * t * v) * (t * v) = η / 2 := by field_simp [htpos.ne', hv.ne']
    rw [sub_mul, heq]
    nlinarith
  filter_upwards [hbound, hlim.eventually (lt_mem_nhds hlt),
    ha.eventually (eventually_gt_atTop (0 : ℝ))] with n hb hn hap x hx
  refine le_trans ?_ (hb x hx)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right (le_of_lt hn) hap.le
  change (-(Real.pi ^ 2) / 2 * E * t * v - η) * a n ≤
    D * (horizon n : ℝ) / stableScaleTime 2 μ (a n)
  convert hh using 1
  simp only [div_eq_mul_inv, mul_inv]
  field_simp [hap.ne']

end BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
