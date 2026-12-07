/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Distributions.Moments.Truncated.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import all BranchProc.Probability.Distributions.Moments.Truncated.Basic

/-!
# Truncated second moments near zero

## Public declarations

- `BranchProc.ProbabilityTheory.continuousOn_truncatedSecondMoment`: for a
  locally finite atomless measure, V(r) = ∫_{[-r,r]} x² dμ is continuous on r ≥ 0.
- `BranchProc.ProbabilityTheory.tendsto_truncatedSecondMoment_div_sq_zero`:
  if μ is locally finite, then V(r)/r² → 0 as r ↓ 0.
  No atomlessness or full second moment assumption is needed.
- `BranchProc.ProbabilityTheory.truncatedSecondMoment_pos_iff`: for locally
  finite μ, V(r) > 0 iff μ([-r,r] \ {0}) > 0, for every real r.

Continuity uses Mathlib's interval-integral primitive theorem. The small-cutoff
bound V(r)/r² ≤ μ([-r,r]) uses its shrinking-interval measure limit.
-/

open _root_.MeasureTheory _root_.Filter _root_.Set
open scoped _root_.Topology
@[expose] public section
namespace BranchProc.ProbabilityTheory

theorem continuousOn_truncatedSecondMoment {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] [NullSingletonClass μ] :
    ContinuousOn (truncatedSecondMoment μ) (Ici 0) := by
  let F : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, y^2 ∂μ
  have hF : Continuous F := intervalIntegral.continuous_primitive
    (fun a b => (show Continuous (fun y : ℝ => y^2) by fun_prop).intervalIntegrable a b) 0
  apply (hF.sub (hF.comp continuous_neg)).continuousOn.congr
  intro x hx
  have hx0 : 0 ≤ x := hx
  dsimp [F]
  rw [intervalIntegral.integral_interval_sub_left
    ((show Continuous (fun y : ℝ => y^2) by fun_prop).intervalIntegrable 0 x)
    ((show Continuous (fun y : ℝ => y^2) by fun_prop).intervalIntegrable 0 (-x))]
  rw [intervalIntegral.integral_of_le (by linarith : -x ≤ x)]
  exact integral_Icc_eq_integral_Ioc

private theorem tendsto_truncatedSecondMoment_div_sq_zero_of_no_atom {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (h0 : μ {0} = 0) :
    Tendsto (fun r : ℝ => truncatedSecondMoment μ r / r^2)
      (𝓝[>] 0) (𝓝 0) := by
  have hm : Tendsto (fun r : ℝ => μ.real (Icc (-r) r)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_measure_Icc_nhdsWithin_right' μ 0
    rw [h0] at h
    simpa only [zero_sub, zero_add, Measure.real, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  apply squeeze_zero' (Eventually.of_forall (fun r => div_nonneg
    (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _))) ?_ hm
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hbound : ‖truncatedSecondMoment μ r‖ ≤ r^2 * μ.real (Icc (-r) r) := by
    apply norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top) 
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    have ha : |x| ≤ r := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
    rw [← sq_abs x]
    exact (sq_le_sq₀ (abs_nonneg x) hr.le).2 ha
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
  have hv : truncatedSecondMoment μ r ≤ ‖truncatedSecondMoment μ r‖ := le_abs_self _
  exact hv.trans (hbound.trans_eq (mul_comm _ _))

/-- The atom at zero contributes nothing to x², so no atomlessness assumption
is required for the quadratic small-cutoff limit. -/
theorem tendsto_truncatedSecondMoment_div_sq_zero {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] :
    Tendsto (fun r : ℝ => truncatedSecondMoment μ r / r^2)
      (𝓝[>] 0) (𝓝 0) := by
  let ν := μ.restrict ({0}ᶜ : Set ℝ)
  let _ : IsLocallyFiniteMeasure ν := Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  have hν : ν {0} = 0 := by simp [ν, Measure.restrict_apply]
  apply (tendsto_truncatedSecondMoment_div_sq_zero_of_no_atom hν).congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have heq : truncatedSecondMoment ν r = truncatedSecondMoment μ r := by
    have hi : IntegrableOn (fun x : ℝ => x^2) (Icc (-r) r) μ :=
      (show Continuous (fun x : ℝ => x^2) by fun_prop).integrableOn_Icc
    simp only [truncatedSecondMoment, ν, Measure.restrict_restrict measurableSet_Icc,
      ← Set.sdiff_eq]
    rw [setIntegral_sdiff (measurableSet_singleton 0) hi (by
      intro x hx; have hx0 : x = 0 := Set.mem_singleton_iff.mp hx; subst x
      exact ⟨by linarith,hr.le⟩)]
    simp
  rw [heq]

theorem truncatedSecondMoment_pos_iff {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (r : ℝ) :
    0 < truncatedSecondMoment μ r ↔ 0 < μ (Icc (-r) r \ {0}) := by
  have hi : IntegrableOn (fun x : ℝ => x^2) (Icc (-r) r) μ :=
    (show Continuous (fun x : ℝ => x^2) by fun_prop).integrableOn_Icc
  rw [truncatedSecondMoment, integral_pos_iff_support_of_nonneg (fun x : ℝ => sq_nonneg x) hi,
    Measure.restrict_apply (by measurability)]
  have heq : (Function.support (fun x : ℝ => x^2)) ∩ Icc (-r) r =
      Icc (-r) r \ {0} := by
    ext x
    simp [Function.mem_support, and_comm]
  rw [heq]


end BranchProc.ProbabilityTheory
