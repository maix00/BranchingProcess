/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.SpecialCases.IndexTwo
public import BranchProc.Analysis.Asymptotics.Scale.Power.SmallDeviation
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.VariableUpper
public import BranchProc.Probability.Distributions.Stable.Attraction.Normal.Basic
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.Gaussian
public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.IntervalSections

namespace BranchProc

/-!
# Gaussian small deviations at the cubic scale

## Public declarations

- `eventually_variableClosedGridProbability_le_exp_at_cubic_scale_of_reference`: positive-length reference interval upper estimate.
- `eventually_uniform_intervalClosedGridProbability_le_exp_at_cubic_scale`: uniform over endpoints, lengths and initial positions, including vanishing length.
- `eventually_uniform_integerIntervalGridProbability_le_exp_at_cubic_scale`: exact integer grid interval estimate with integrated reciprocal-square width.
-/

@[expose] public section
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open scoped _root_.Topology _root_.ENNReal _root_.NNReal
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Gaussian.Path

theorem eventually_variableClosedGridProbability_le_exp_at_cubic_scale_of_reference
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcenter : ∫ x, x ∂ν = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂ν)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (lowerApprox upperApprox : ℕ → unitInterval → ℝ)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, lower t - ε ≤ lowerApprox n t)
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, upperApprox n t ≤ upper t + ε)
    (reference horizon : ℕ → ℕ) (href : Tendsto reference atTop atTop) {t : ℝ} (htpos : 0 < t)
    (ht : Tendsto (fun n => (horizon n : ℝ) / (reference n : ℝ)) atTop (𝓝 t))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν (closedGridCorridorEvent (lowerApprox n) (upperApprox n)
        (fun _ => (reference n : ℝ) ^ (1 / 3 : ℝ)) (horizon n) initial) ≤
        ENNReal.ofReal (Real.exp ((-(Real.pi ^ 2) / 2 * continuousBoundaryRealEnergy 2 lower upper *
          t * (∫ x, x ^ 2 ∂ν) + η) * (reference n : ℝ) ^ (1 / 3 : ℝ))) := by
  let a : ℕ → ℝ := fun n => (reference n : ℝ) ^ (1 / 3 : ℝ)
  let v := ∫ x, x ^ 2 ∂ν
  let E := continuousBoundaryRealEnergy 2 lower upper
  let C := -(Real.pi ^ 2) / 8
  let D := -(Real.pi ^ 2) / 2 * E + η / (2 * t * v)
  have hv : 0 < v := hvar
  have htv : 0 < 2 * t * v := by positivity
  have ha : Tendsto a atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp (tendsto_natCast_atTop_atTop.comp href)
  have hint : Integrable (fun x : ℝ => x ^ 2) ν := Integrable.of_integral_ne_zero hvar.ne'
  have hratio := tendsto_cubicScaleClock_horizon_of_reference ν hint reference horizon href ht
  have hH : ∀ᶠ n in atTop, 0 < horizon n := by
    filter_upwards [ht.eventually (lt_mem_nhds htpos)] with n hn
    by_contra h
    have hz : horizon n = 0 := Nat.eq_zero_of_not_pos h
    simp [hz] at hn
  have hsmall : Tendsto (fun n => stableScaleTime 2 ν (a n) / (horizon n : ℝ)) atTop (𝓝 0) := by
    have h := (hratio.inv₀ (by positivity : t * v ≠ 0)).mul (tendsto_inv_atTop_zero.comp ha)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [href.eventually (eventually_gt_atTop 0)] with n hn
    have haR : 0 < a n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    change ((horizon n : ℝ) / (stableScaleTime 2 ν (a n) * a n))⁻¹ * (a n)⁻¹ =
      stableScaleTime 2 ν (a n) / (horizon n : ℝ)
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    field_simp [haR.ne']
  have hDOA := isInDomainOfAttractionAlong_gaussianReal_zero_one_of_centered_posSecondMoment ν hcenter hvar
  have hclock : Tendsto (fun n : ℕ => stableScaleTime 2 ν
      (Real.sqrt ((n : ℝ) * v)) / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [v, NNReal.coe_one, inv_one] using hDOA.tendsto_stableScaleTime_div_of_gaussian (by norm_num)
  have hD : (1 : ℝ) * C * 2 ^ (2 : ℝ) * E < D := by
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    dsimp [C, D]
    linarith [div_pos hη htv]
  have hbound := eventually_variableClosedGridProbability_le_exp_of_stableDomain
    ν hDOA hEscape (by norm_num : (0 : ℝ) < 1) hclock lower upper hw
      lowerApprox upperApprox hlower hupper hD a horizon ha hH hsmall
  have hlim : Tendsto (fun n => D * ((horizon n : ℝ) /
      (stableScaleTime 2 ν (a n) * a n))) atTop
      (𝓝 (D * (t * v))) := hratio.const_mul D
  have hlt : D * (t * v) < -(Real.pi ^ 2) / 2 * E * t * v + η := by
    dsimp [D]
    have heq : η / (2 * t * v) * (t * v) = η / 2 := by
      field_simp [htpos.ne', hv.ne']
    rw [add_mul, heq]
    nlinarith
  filter_upwards [hbound, hlim.eventually (gt_mem_nhds hlt), href.eventually (eventually_gt_atTop 0)] with n hbound hn hnpos
  intro initial
  refine (hbound initial).trans (ENNReal.ofReal_le_ofReal ?_)
  apply Real.exp_le_exp.mpr
  have haR : 0 < a n := Real.rpow_pos_of_pos (by exact_mod_cast hnpos) _
  have hh := mul_le_mul_of_nonneg_right hn.le haR.le
  rw [show D * ((horizon n : ℝ) / (stableScaleTime 2 ν (a n) * a n)) * a n =
      D * (horizon n : ℝ) / stableScaleTime 2 ν (a n) by
      by_cases hzero : stableScaleTime 2 ν (a n) = 0
      · simp [hzero]
      · field_simp [hzero, haR.ne']] at hh
  exact hh

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem eventually_uniform_intervalClosedGridProbability_le_exp_at_cubic_scale
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcenter : ∫ x, x ∂ν = 0) (hvar : 0 < ∫ x, x ^ 2 ∂ν)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : unitInterval, ∀ H : ℕ,
      (H : ℝ) / n = (v : ℝ) - u →
      ∀ initial : ℝ,
      iidSequenceLaw ν (closedGridCorridorEvent (corridorSection lower u v) (corridorSection upper u v)
        (fun _ => (n : ℝ) ^ (1 / 3 : ℝ)) H initial) ≤
      ENNReal.ofReal (Real.exp ((-(Real.pi ^ 2) / 2 *
        continuousBoundaryRealEnergy 2 (corridorSection lower u v) (corridorSection upper u v) *
        ((v : ℝ) - u) * (∫ x, x ^ 2 ∂ν) + η) * (n : ℝ) ^ (1 / 3 : ℝ))) := by
  classical
  let a := fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)
  let σ₂ := ∫ x, x ^ 2 ∂ν
  let E := fun u v => continuousBoundaryRealEnergy 2 (corridorSection lower u v) (corridorSection upper u v)
  let rate := fun u v : unitInterval => -(Real.pi ^ 2) / 2 * E u v * ((v : ℝ) - u) * σ₂
  by_contra h
  have hf : ∃ᶠ n : ℕ in atTop, ∃ u v : unitInterval, ∃ H : ℕ,
      (H : ℝ) / n = (v : ℝ) - u ∧ ∃ x : ℝ,
      ENNReal.ofReal (Real.exp ((rate u v + η) * a n)) <
        iidSequenceLaw ν (closedGridCorridorEvent (corridorSection lower u v)
          (corridorSection upper u v) (fun _ => a n) H x) := by
    simpa only [not_eventually, not_forall, not_imp, not_le, exists_prop, a, rate, E, σ₂] using h
  obtain ⟨r, hrmono, hr⟩ := extraction_of_frequently_atTop hf
  choose u v H hH x hx using hr
  obtain ⟨p, φ, hφmono, hp⟩ := CompactSpace.tendsto_subseq (fun n => (u n, v n))
  let ref := r ∘ φ
  let len := H ∘ φ
  let l := u ∘ φ
  let q := v ∘ φ
  let y := x ∘ φ
  have href : Tendsto ref atTop atTop := (hrmono.comp hφmono).tendsto_atTop
  have hl : Tendsto l atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hp
  have hq : Tendsto q atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hp
  have hrat : Tendsto (fun n => (len n : ℝ) / (ref n : ℝ)) atTop (𝓝 ((p.2 : ℝ) - p.1)) := by
    apply ((continuous_subtype_val.continuousAt.tendsto.comp hq).sub
      (continuous_subtype_val.continuousAt.tendsto.comp hl)).congr
    intro n
    exact (hH (φ n)).symm
  have hnonneg : 0 ≤ (p.2 : ℝ) - p.1 := ge_of_tendsto' hrat (fun n => by positivity)
  have hrate : Tendsto (fun n => rate (l n) (q n)) atTop (𝓝 (rate p.1 p.2)) := by
    have hc : Continuous (fun p : unitInterval × unitInterval => rate p.1 p.2) := by
      unfold rate E
      exact (((continuous_corridorSectionEnergy 2 lower upper hw).const_mul _).mul
        ((continuous_subtype_val.comp continuous_snd).sub
          (continuous_subtype_val.comp continuous_fst))).mul continuous_const
    have hp' : Tendsto (fun n => (l n, q n)) atTop (𝓝 p) := hp
    have heq : ((fun z : unitInterval × unitInterval => rate z.1 z.2) ∘ (fun n => (l n, q n))) =
        (fun n => rate (l n) (q n)) := rfl
    rw [← heq]
    exact (hc.tendsto p).comp hp'
  have hbad (n : ℕ) : ENNReal.ofReal (Real.exp ((rate (l n) (q n) + η) * a (ref n))) <
      iidSequenceLaw ν (closedGridCorridorEvent (corridorSection lower (l n) (q n))
        (corridorSection upper (l n) (q n)) (fun _ => a (ref n)) (len n) (y n)) := hx (φ n)
  rcases hnonneg.eq_or_lt with hzero | hpos
  · have hrzero : rate p.1 p.2 = 0 := by simp [rate, ← hzero]
    have htend := hrate.add_const η
    rw [hrzero, zero_add] at htend
    have hh : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [htend.eventually (lt_mem_nhds hη)] with n hn
      have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ((rate (l n) (q n) + η) * a (ref n))) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (mul_nonneg hn.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      exact (not_lt_of_ge ((prob_le_one : iidSequenceLaw ν _ ≤ 1).trans hle)) (hbad n)
    exact hh.exists.elim (fun _ hfalse => hfalse)
  · have hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s,
        corridorSection lower p.1 p.2 s - ε ≤ corridorSection lower (l n) (q n) s := by
      intro ε hε
      filter_upwards [eventually_corridorSection_uniform lower hl hq ε hε] with n hn
      intro s
      linarith [(abs_lt.mp (hn s)).1]
    have hupp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s,
        corridorSection upper (l n) (q n) s ≤ corridorSection upper p.1 p.2 s + ε := by
      intro ε hε
      filter_upwards [eventually_corridorSection_uniform upper hl hq ε hε] with n hn
      intro s
      linarith [(abs_lt.mp (hn s)).2]
    have hb := eventually_variableClosedGridProbability_le_exp_at_cubic_scale_of_reference
      ν hcenter hvar hEscape (corridorSection lower p.1 p.2) (corridorSection upper p.1 p.2)
      (fun s => hw _) (fun n => corridorSection lower (l n) (q n))
      (fun n => corridorSection upper (l n) (q n)) hlow hupp ref len href hpos hrat
      (η := η/2) (by positivity)
    have hr := hrate.eventually (lt_mem_nhds (show rate p.1 p.2 - η/2 < rate p.1 p.2 by linarith))
    have hh : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [hb, hr] with n hn hnrate
      have hbnd := hn (y n)
      change _ ≤ ENNReal.ofReal (Real.exp ((rate p.1 p.2 + η/2) * a (ref n))) at hbnd
      have hle : ENNReal.ofReal (Real.exp ((rate p.1 p.2 + η/2) * a (ref n))) ≤
          ENNReal.ofReal (Real.exp ((rate (l n) (q n) + η) * a (ref n))) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (show rate p.1 p.2 + η/2 ≤ rate (l n) (q n) + η by linarith)
          (show 0 ≤ a (ref n) from Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      exact (not_lt_of_ge (hbnd.trans hle)) (hbad n)
    exact hh.exists.elim (fun _ hfalse => hfalse)

theorem eventually_uniform_integerIntervalGridProbability_le_exp_at_cubic_scale
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcenter : ∫ x, x ∂ν = 0) (hvar : 0 < ∫ x, x ^ 2 ∂ν)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate 2 (gaussianReal 0 1) P (-(Real.pi ^ 2) / 8))
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℕ, i ≤ j → j ≤ n → ∀ x : ℝ,
      iidSequenceLaw ν {increment | ∀ k : Fin (j-i+1),
        lower (Set.projIcc 0 1 zero_le_one (((i+(k:ℕ):ℕ):ℝ)/n)) ≤
          x + ((n:ℝ) ^ (1/3:ℝ))⁻¹ * AdditivePath.displacement k increment ∧
        x + ((n:ℝ) ^ (1/3:ℝ))⁻¹ * AdditivePath.displacement k increment ≤
          upper (Set.projIcc 0 1 zero_le_one (((i+(k:ℕ):ℕ):ℝ)/n))} ≤
      ENNReal.ofReal (Real.exp ((-(Real.pi ^ 2) / 2 *
        (∫ t in ((i:ℝ)/n)..((j:ℝ)/n), continuousBoundaryDensity 2 lower upper
          (Set.projIcc 0 1 zero_le_one t)) * (∫ x, x ^ 2 ∂ν) + η) *
          (n:ℝ) ^ (1/3:ℝ))) := by
  filter_upwards [eventually_uniform_intervalClosedGridProbability_le_exp_at_cubic_scale
    ν hcenter hvar hEscape lower upper hw hη, eventually_gt_atTop (0:ℕ)] with n h hn
  intro i j hij hjn x
  let u := Set.projIcc 0 1 zero_le_one ((i:ℝ)/n)
  let v := Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)
  have hmem (k : ℕ) (hk : k ≤ n) : (k:ℝ)/n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by exact_mod_cast hn)).2 (by exact_mod_cast hk)⟩
  have hu : (u:ℝ) = (i:ℝ)/n := by
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hmem i (hij.trans hjn)))
  have hv : (v:ℝ) = (j:ℝ)/n := by
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hmem j hjn))
  have hlen : ((j-i:ℕ):ℝ)/n = (v:ℝ)-u := by
    rw [Nat.cast_sub hij, hu, hv, sub_div]
  have hr := h u v (j-i) hlen x
  have he := corridorSectionEnergy_mul_length_eq_intervalIntegral 2 lower upper u v
  have hcoef : -(Real.pi ^ 2) / 2 *
      continuousBoundaryRealEnergy 2 (corridorSection lower u v) (corridorSection upper u v) *
      ((v:ℝ)-u) = -(Real.pi ^ 2) / 2 *
      (∫ t in ((i:ℝ)/n)..((j:ℝ)/n), continuousBoundaryDensity 2 lower upper
        (Set.projIcc 0 1 zero_le_one t)) := by
    rw [show -(Real.pi ^ 2) / 2 *
      continuousBoundaryRealEnergy 2 (corridorSection lower u v) (corridorSection upper u v) *
      ((v:ℝ)-u) = -(Real.pi ^ 2) / 2 *
      (((v:ℝ)-u)*continuousBoundaryRealEnergy 2 (corridorSection lower u v)
        (corridorSection upper u v)) by ring, he, hu, hv]
  rw [hcoef] at hr
  convert hr using 2
  ext increment
  simp only [closedGridCorridorEvent, Set.mem_ofPred_eq, corridorSection, ContinuousMap.coe_mk]
  apply forall_congr'
  intro k
  dsimp [u, v]
  rw [intervalSection_projIcc_grid hn hij hjn (by omega : (k:ℕ) ≤ j-i)]


end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Gaussian.Path

end
