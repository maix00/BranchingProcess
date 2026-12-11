/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.IntervalSections
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrated corridor width perturbation

An exponentially small inward change of the width compensates for the increased
inverse-square energy, producing a nested corridor.

* `exists_nested_corridor_for_small_roots`: a positive-width corridor with
  strictly negative initial lower endpoint, positive initial upper endpoint,
  and uniformly small width loss, nested below the prescribed upper barrier.
-/

@[expose] public section
namespace BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.MeasureTheory _root_.Set _root_.Filter
open scoped _root_.Topology

private theorem invSq_width_perturbation_le {m x d : ℝ} (hm : 0 < m)
    (hx : m ≤ x) (hd : 0 ≤ d) (hsmall : d ≤ m/2) :
    ((x-d)^2)⁻¹ - (x^2)⁻¹ ≤ (8/m^3)*d := by
  have hx0 : 0 < x := hm.trans_le hx
  have hy : m/2 ≤ x-d := by linarith
  have hy0 : 0 < x-d := by linarith
  have h1 : (x-d)⁻¹ ≤ 2/m := by
    rw [inv_eq_one_div, div_le_div_iff₀ hy0 hm]
    linarith
  have h2 : x⁻¹ ≤ 1/m := by
    simpa only [one_div] using inv_anti₀ hm hx
  have hdiff : (x-d)⁻¹ - x⁻¹ = d*((x-d)⁻¹*x⁻¹) := by
    field_simp
    ring
  have hp : (x-d)⁻¹*x⁻¹ ≤ 2/m*(1/m) :=
    mul_le_mul h1 h2 (inv_nonneg.mpr hx0.le) (by positivity)
  have hsum : (x-d)⁻¹ + x⁻¹ ≤ 2/m+1/m := add_le_add h1 h2
  have heq : ((x-d)^2)⁻¹ - (x^2)⁻¹ =
      (d*((x-d)⁻¹*x⁻¹))*((x-d)⁻¹+x⁻¹) := by
    rw [← hdiff, ← inv_pow, ← inv_pow]
    ring
  rw [heq]
  calc
    _ ≤ (d*(2/m*(1/m)))*(2/m+1/m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp hd) hsum (by positivity) (by positivity)
    _ ≤ (8/m^3)*d := by
      have h : (d*(2/m*(1/m)))*(2/m+1/m) = (6/m^3)*d := by field_simp; ring
      rw [h]
      gcongr
      norm_num


private theorem integrated_invSq_width_perturbation_le
    (h d : ℝ → ℝ) {m c t : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hh : ContinuousOn h (Icc 0 t)) (hd : ContinuousOn d (Icc 0 t))
    (hhm : ∀ s ∈ Icc 0 t, m ≤ h s)
    (hds : ∀ s ∈ Icc 0 t, 0 ≤ d s ∧ d s ≤ m/2) :
    c*((∫ s in 0..t, ((h s-d s)^2)⁻¹) - (∫ s in 0..t, (h s^2)⁻¹)) ≤
      (c*(8/m^3))*(∫ s in 0..t, d s) := by
  have h1 : ContinuousOn (fun s => ((h s-d s)^2)⁻¹) (Icc 0 t) :=
    ((hh.sub hd).pow 2).inv₀ (fun s hs => by
      have hp : 0 < h s-d s := by linarith [hhm s hs, (hds s hs).2]
      change (h s-d s)^2 ≠ 0
      exact pow_ne_zero 2 hp.ne')
  have h2 : ContinuousOn (fun s => (h s^2)⁻¹) (Icc 0 t) :=
    (hh.pow 2).inv₀ (fun s hs => by
      have hp : 0 < h s := hm.trans_le (hhm s hs)
      change (h s)^2 ≠ 0
      exact pow_ne_zero 2 hp.ne')
  have h3 := intervalIntegral.integral_mono_on ht
    ((h1.sub h2).intervalIntegrable_of_Icc ht)
    ((continuousOn_const.mul hd).intervalIntegrable_of_Icc ht :
      IntervalIntegrable (fun s => (8/m^3)*d s) volume 0 t)
    (fun s hs => invSq_width_perturbation_le hm (hhm s hs) (hds s hs).1 (hds s hs).2)
  change (∫ s in 0..t, ((h s-d s)^2)⁻¹-(h s^2)⁻¹) ≤ (∫ s in 0..t, (8/m^3)*d s) at h3
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable_of_Icc ht) (h2.intervalIntegrable_of_Icc ht),
    intervalIntegral.integral_const_mul] at h3
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 hc



private theorem exp_width_perturbation_integral (d K t : ℝ) (hK : K ≠ 0) :
    K*(∫ s in 0..t, d*Real.exp (K*s)) = d*Real.exp (K*t)-d := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.exp hK,
    smul_eq_mul, mul_zero, integral_exp, Real.exp_zero]
  field_simp


private theorem integrated_exp_width_perturbation_le
    (h : ℝ → ℝ) {m c K d t : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hK : 0 < K) (hKc : c*(8/m^3) ≤ K)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hsmall : d*Real.exp K ≤ m/2)
    (hh : ContinuousOn h (Icc 0 t)) (hhm : ∀ s ∈ Icc 0 t, m ≤ h s) :
    c*((∫ s in 0..t, ((h s-d*Real.exp (K*s))^2)⁻¹) -
      (∫ s in 0..t, (h s^2)⁻¹)) ≤ d*Real.exp (K*t)-d := by
  have hds : ∀ s ∈ Icc 0 t, 0 ≤ d*Real.exp (K*s) ∧ d*Real.exp (K*s) ≤ m/2 := by
    intro s hs
    refine ⟨by positivity, ?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hd) hsmall
    nlinarith [hs.1, hs.2]
  have hbound := integrated_invSq_width_perturbation_le h (fun s => d*Real.exp (K*s))
    hm hc ht hh (by fun_prop) hhm hds
  refine hbound.trans ?_
  rw [← exp_width_perturbation_integral d K t hK.ne']
  exact mul_le_mul_of_nonneg_right hKc (intervalIntegral.integral_nonneg ht (fun s _ => by positivity))


private theorem unitInterval_integrated_exp_width_perturbation_le
    (h : C(unitInterval, ℝ)) {m c K d : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hK : 0 < K) (hKc : c*(8/m^3) ≤ K)
    (hd : 0 ≤ d) (hsmall : d*Real.exp K ≤ m/2)
    (hhm : ∀ s, m ≤ h s) (t : unitInterval) :
    c*((∫ s in (0:ℝ)..(t:ℝ), (h (Set.projIcc 0 1 zero_le_one s) -
        d*Real.exp (K*((Set.projIcc 0 1 zero_le_one s : unitInterval):ℝ)))^(-(2:ℝ))) -
      (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) ≤
        d*Real.exp (K*t)-d := by
  have hb := integrated_exp_width_perturbation_le
    (fun s => h (Set.projIcc 0 1 zero_le_one s))
    hm hc hK hKc hd t.property.1 t.property.2 hsmall
    (h.continuous.comp continuous_projIcc).continuousOn (fun s _ => hhm _)
  have e1 : (∫ s in (0:ℝ)..(t:ℝ), (h (Set.projIcc 0 1 zero_le_one s) -
        d*Real.exp (K*((Set.projIcc 0 1 zero_le_one s : unitInterval):ℝ)))^(-(2:ℝ))) =
      ∫ s in (0:ℝ)..(t:ℝ), ((h (Set.projIcc 0 1 zero_le_one s)-d*Real.exp (K*s))^2)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [uIcc_of_le t.property.1] at hs
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans t.property.2⟩
    rw [Set.projIcc_of_mem zero_le_one hs']
    have hp : 0 ≤ h ⟨s,hs'⟩ - d*Real.exp (K*s) := by
      have he : d*Real.exp (K*s) ≤ m/2 :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs'.2])) hd).trans hsmall
      linarith [hhm ⟨s,hs'⟩]
    rw [Real.rpow_neg hp]
    norm_num
  have e2 : (∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) =
      ∫ s in (0:ℝ)..(t:ℝ), (h (Set.projIcc 0 1 zero_le_one s)^2)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [Real.rpow_neg (hm.le.trans (hhm _))]
    norm_num
  rw [e1,e2]
  exact hb


private theorem exists_nested_integrated_corridor (h : C(unitInterval, ℝ))
    {m c K ε : ℝ} (hm : 0 < m) (hc : 0 ≤ c) (hK : 0 < K)
    (hKc : c*(8/m^3) ≤ K) (hε : 0 < ε)
    (hsmall : (2*ε)*Real.exp K ≤ m/2) (hhm : ∀ t, m ≤ h t) :
    ∃ w lower upper : C(unitInterval, ℝ),
      (∀ t, w t = h t - (2*ε)*Real.exp (K*(t:ℝ))) ∧
      (∀ t, lower t < upper t) ∧
      (∀ t, upper t - lower t = w t) ∧
      lower 0 = -h 0 + 3*ε ∧ upper 0 = ε ∧
      (∀ t : unitInterval, lower t = -h 0 + 3*ε + c *
        (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
          (Set.projIcc 0 1 zero_le_one s))) ∧
      (∀ t : unitInterval, upper t ≤ -h 0 + ε + h t +
        c*(∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) := by
  let w : C(unitInterval, ℝ) := ⟨fun t => h t - (2*ε)*Real.exp (K*(t:ℝ)),
    h.continuous.sub (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_subtype_val)))⟩
  have hw (t : unitInterval) : 0 < w t := by
    change 0 < h t - (2*ε)*Real.exp (K*(t:ℝ))
    have he : (2*ε)*Real.exp (K*(t:ℝ)) ≤ m/2 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [t.property.2])) (by positivity)).trans hsmall
    linarith [hhm t]
  obtain ⟨l,u,hlu,hwid,hl0,hu0,hbal⟩ :=
    exists_integrated_corridorBounds w hw (-h 0+3*ε) c
  refine ⟨w,l,u,fun t => rfl,hlu,hwid,hl0,?_,hbal,?_⟩
  · rw [hu0]
    change -h 0 + 3*ε + (h 0 - (2*ε)*Real.exp (K*(0:ℝ))) = ε
    simp
    ring
  · intro t
    have he := unitInterval_integrated_exp_width_perturbation_le h hm hc hK hKc
      (show 0 ≤ 2*ε by positivity) hsmall hhm t
    have hd : (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 l u
          (Set.projIcc 0 1 zero_le_one s)) =
      ∫ s in (0:ℝ)..(t:ℝ), (h (Set.projIcc 0 1 zero_le_one s) -
        (2*ε)*Real.exp (K*((Set.projIcc 0 1 zero_le_one s : unitInterval):ℝ)))^(-(2:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro s _
      change (u (Set.projIcc 0 1 zero_le_one s)-l (Set.projIcc 0 1 zero_le_one s))^(-(2:ℝ)) = _
      rw [hwid]
      rfl
    have hl := hbal t
    rw [hd] at hl
    have hu := hwid t
    change u t - l t = h t - (2*ε)*Real.exp (K*(t:ℝ)) at hu
    linarith


private theorem exists_small_nested_integrated_corridor_parameters (h : C(unitInterval, ℝ))
    (hh : ∀ t, 0 < h t) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) :
    ∃ m K ε : ℝ, 0 < m ∧ 0 < K ∧ 0 < ε ∧
      c*(8/m^3) ≤ K ∧ (2*ε)*Real.exp K ≤ m/2 ∧
      3*ε < h 0 ∧ (2*ε)*Real.exp K < η ∧
      (∀ t, m ≤ h t) := by
  obtain ⟨tmin, -, hmin⟩ := isCompact_univ.exists_isMinOn
    (show (Set.univ : Set unitInterval).Nonempty from ⟨⊥, Set.mem_univ _⟩)
    h.continuous.continuousOn
  let m := h tmin
  have hm : 0 < m := hh _
  let K := c*(8/m^3)+1
  have hK : 0 < K := by dsimp [K]; positivity
  have he : 0 < Real.exp K := Real.exp_pos _
  let ε := min (m/(8*Real.exp K)) (min (h 0/4) (η/(4*Real.exp K)))
  have hε : 0 < ε := by  have hz := hh 0; dsimp [ε]; positivity
  have hmε : ε ≤ m/(8*Real.exp K) := min_le_left _ _
  have hhε : ε ≤ h 0/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηε : ε ≤ η/(4*Real.exp K) := (min_le_right _ _).trans (min_le_right _ _)
  have h1 := (le_div_iff₀ (show 0 < 8*Real.exp K by positivity)).mp hmε
  have h2 := (le_div_iff₀ (show 0 < 4*Real.exp K by positivity)).mp hηε
  refine ⟨m,K,ε,hm,hK,hε,?_,?_,?_,?_,fun t => hmin (Set.mem_univ t)⟩
  · dsimp [K]; linarith
  · nlinarith
  · linarith [hh 0]
  · nlinarith


theorem exists_nested_corridor_for_small_roots (h : C(unitInterval, ℝ))
    (hh : ∀ t, 0 < h t) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < h 0 ∧ 2*ε < η ∧
      ∃ lower upper : C(unitInterval, ℝ),
      (∀ t, lower t < upper t) ∧
      lower 0 = -h 0 + 3*ε ∧ upper 0 = ε ∧
      (∀ t : unitInterval, lower t = -h 0 + 3*ε + c *
        (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
          (Set.projIcc 0 1 zero_le_one s))) ∧
      (∀ t : unitInterval, upper t ≤ -h 0 + ε + h t +
        c*(∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) ∧
      (∀ t, h t - η < upper t - lower t) := by
  obtain ⟨m,K,ε,hm,hK,hε,hKc,hsmall,h3ε,hηsmall,hhm⟩ :=
    exists_small_nested_integrated_corridor_parameters h hh hc hη
  obtain ⟨w,l,u,hw,hlu,hwid,hl0,hu0,hbal,hupper⟩ :=
    exists_nested_integrated_corridor h hm hc hK hKc hε hsmall hhm
  refine ⟨ε,hε,h3ε,?_,l,u,hlu,hl0,hu0,hbal,hupper,?_⟩
  · have he : 1 ≤ Real.exp K := Real.one_le_exp (le_of_lt hK)
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*ε by positivity)]
  ·
    intro t
    rw [hwid,hw]
    have he : (2*ε)*Real.exp (K*(t:ℝ)) ≤ (2*ε)*Real.exp K :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [t.property.2])) (by positivity)
    linarith

/-- Widening a prescribed positive capacity curve gives an enclosing balanced corridor. -/
theorem exists_enclosing_corridor_for_large_roots (h : C(unitInterval, ℝ))
    (hh : ∀ t, 0 < h t) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 4 ∧ (∀ t, ε < h t) ∧ 4*ε < η ∧
      ∃ lower upper : C(unitInterval, ℝ),
      (∀ t, lower t < upper t) ∧
      lower 0 = -h 0-3*ε ∧ upper 0 = ε ∧
      (∀ t : unitInterval, lower t = -h 0-3*ε + c *
        (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 lower upper
          (Set.projIcc 0 1 zero_le_one s))) ∧
      (∀ t : unitInterval, -h 0 + ε + h t +
        c*(∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) ≤ upper t) ∧
      (∀ t : unitInterval, -h 0-η +
        c*(∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) < lower t) := by
  obtain ⟨m,K,e,hm,hK,he,hKc,hsmall,h3e,hηsmall,hhm⟩ :=
    exists_small_nested_integrated_corridor_parameters h hh hc (show 0 < min η 1 by positivity)
  let ε := e/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hemp : 1 ≤ Real.exp K := Real.one_le_exp hK.le
  have hηsmall' : 4*ε*Real.exp K < η := by
    dsimp [ε]
    have hh := hηsmall.trans_le (min_le_left η 1)
    linarith
  have he1 : 4*ε*Real.exp K < 1 := by
    dsimp [ε]
    have hh := hηsmall.trans_le (min_le_right η 1)
    linarith
  have hεm : ε < m := by
    have hp := mul_le_mul_of_nonneg_left hemp (show 0 ≤ 2*e by positivity)
    dsimp [ε]
    linarith
  have hεη : 4*ε < η := by linarith [mul_le_mul_of_nonneg_left hemp (show 0 ≤ 4*ε by positivity)]
  let w : C(unitInterval, ℝ) := ⟨fun t => h t + (4*ε)*Real.exp (K*(t:ℝ)),
    h.continuous.add (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_subtype_val)))⟩
  have hwm (t : unitInterval) : m ≤ w t := by
    change m ≤ h t + (4*ε)*Real.exp (K*(t:ℝ))
    linarith [hhm t,mul_nonneg (show 0 ≤ 4*ε by positivity) (Real.exp_nonneg (K*(t:ℝ)))]
  have hw (t : unitInterval) : 0 < w t := hm.trans_le (hwm t)
  obtain ⟨l,u,hlu,hwid,hl0,hu0,hbal⟩ :=
    exists_integrated_corridorBounds w hw (-h 0-3*ε) c
  have hdiff (t : unitInterval) : c*((∫ s in (0:ℝ)..(t:ℝ),
      h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) -
      (∫ s in (0:ℝ)..(t:ℝ),
      continuousBoundaryDensity 2 l u (Set.projIcc 0 1 zero_le_one s))) ≤
      (4*ε)*Real.exp (K*t)-(4*ε) := by
    have he := unitInterval_integrated_exp_width_perturbation_le w hm hc hK hKc
      (show 0 ≤ 4*ε by positivity) (by dsimp [ε]; linarith) hwm t
    have hL : (∫ s in (0:ℝ)..(t:ℝ), (w (Set.projIcc 0 1 zero_le_one s) -
        (4*ε)*Real.exp (K*((Set.projIcc 0 1 zero_le_one s : unitInterval):ℝ)))^(-(2:ℝ))) =
      ∫ s in (0:ℝ)..(t:ℝ), h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro s _
      change (h _ + (4*ε)*Real.exp (K*((Set.projIcc 0 1 zero_le_one s : unitInterval):ℝ)) -
        (4*ε)*Real.exp (K*((Set.projIcc 0 1 zero_le_one s : unitInterval):ℝ)))^(-(2:ℝ)) = _
      rw [add_sub_cancel_right]
    have hR : (∫ s in (0:ℝ)..(t:ℝ), continuousBoundaryDensity 2 l u
          (Set.projIcc 0 1 zero_le_one s)) =
      ∫ s in (0:ℝ)..(t:ℝ), w (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro s _
      change (u (Set.projIcc 0 1 zero_le_one s)-l (Set.projIcc 0 1 zero_le_one s))^(-(2:ℝ)) = _
      rw [hwid]
    rw [hL,← hR] at he
    exact he
  refine ⟨ε,hε,by linarith [mul_le_mul_of_nonneg_left hemp (show 0 ≤ 4*ε by positivity)],fun t => hεm.trans_le (hhm t),hεη,l,u,hlu,hl0,?_,hbal,?_,?_⟩
  · rw [hu0]
    change -h 0-3*ε + (h 0 + (4*ε)*Real.exp (K*(0:ℝ))) = ε
    simp
    ring
  · intro t
    have hd := hdiff t
    have hl := hbal t
    have hu := hwid t
    change u t - l t = h t + (4*ε)*Real.exp (K*(t:ℝ)) at hu
    linarith
  · intro t
    have hd := hdiff t
    have hl := hbal t
    have hbound : 4*ε*Real.exp (K*(t:ℝ)) ≤ 4*ε*Real.exp K :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [t.property.2])) (by positivity)
    linarith

end BranchProc.Skorokhod.PathClass.StepCorridor
