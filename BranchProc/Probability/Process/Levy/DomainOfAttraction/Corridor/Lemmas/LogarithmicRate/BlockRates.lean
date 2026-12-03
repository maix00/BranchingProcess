/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import all BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.Lemmas.LogarithmicRate.Diagonal
import all BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.Lemmas.LogarithmicRate.BlockComparison
import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Endpoint

namespace BranchProc

/-!
# Joint slow-scale range and endpoint rates

## Internal proof declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_slow_inverseTime_block_rates`:
  one slow multiplier retains (43)--(44), the range upper comparison and
  any finite family of translated open endpoint lower comparisons; their source
  log rates use the same stable escape constant. Each corridor has boundaries
  `(dᵢ−1)xₙ,(dᵢ+1)xₙ`, `−1<dᵢ<1`, and an interior terminal window.

Proof support for A. A. Mogul'skii (1974), “Small deviations in the sample
function space”, Theorem 4, §5, equations (43)--(44) and Lemma 3 (31)--(34),
pp. 761--763, DOI:10.1137/1119081. The finite intersection is taken before
selection, never by substituting a growing multiplier into a fixed-multiplier
eventual statement. No additional moment or boundary-nullity premise is used.
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.Skorokhod
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

lemma exists_slow_inverseTime_block_rates
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / normalization n) atTop (nhds 0))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    {C : ℝ} (hEscape : HasStableCenteredCorridorEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)

    (hRange : HasStableProcessEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)
    {I : Type*} [Finite I] (d c b : I → ℝ)
    (hd : ∀ i, -1 < d i ∧ d i < 1)
    (hc : ∀ i, -1 < c i) (hcb : ∀ i, c i < b i) (hb : ∀ i, b i ≤ 1) :
    ∃ k : ℕ → ℕ, (∀ n, 0 < k n) ∧ Monotone k ∧ Tendsto k atTop atTop ∧
      let time (n : ℕ) := k n * Asymptotics.floorBlockLength
        (fun n => stableScaleTime α (ν : Measure ℝ) (scale n)) n
      Tendsto (fun n => (time n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
      (∀ᶠ n : ℕ in atTop, 0 < time n) ∧
      (∀ᶠ n : ℕ in atTop, 0 < P (rationalHorizonTubeEvent X (time n : ℝ≥0) (2 * scale n))) ∧
      Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (time n : ℝ) *
        Real.log (P (rationalHorizonTubeEvent X (time n : ℝ≥0) (2 * scale n))).toReal)
        atTop (nhds C) ∧
      (∀ i : I, ∀ᶠ n : ℕ in atTop,
        0 < P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
          ((d i - 1) * scale n) ((d i + 1) * scale n)
          ((d i + c i) * scale n) ((d i + b i) * scale n))) ∧
      ∀ i : I, Tendsto (fun n =>
        stableScaleTime α (ν : Measure ℝ) (scale n) / (time n : ℝ) *
          Real.log (P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
            ((d i - 1) * scale n) ((d i + 1) * scale n)
            ((d i + c i) * scale n) ((d i + b i) * scale n))).toReal)
        atTop (nhds C) := by
  let Q := (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ))
  let κ := stableScaleTime α (ν : Measure ℝ)
  let base := Asymptotics.floorBlockLength (fun n => κ (scale n))
  let A (j : ℕ) : ℝ := (j : ℝ) ^ (1 / α)
  let l (i : I) := d i + c i
  let u (i : I) := d i + b i
  let rangeRef (j : ℕ) := Q (stableProcessTube (1 / (A j - 1)))
  let endRef (i : I) (j : ℕ) :=
    Q (rangeInOpenIntervalEndsIn ((d i - 1) / A j) ((d i + 1) / A j) (l i / A j) (u i / A j))
  let rangeProb (j n : ℕ) :=
    P (rationalHorizonTubeEvent X ((j * base n : ℕ) : ℝ≥0) (2 * scale n))
  let endProb (i : I) (j n : ℕ) :=
    P (fullSegmentCorridorReturnEvent X 0 ((j * base n : ℕ) : ℝ≥0)
      ((d i - 1) * scale n) ((d i + 1) * scale n) (l i * scale n) (u i * scale n))
  let extra (j n : ℕ) : Prop := 1 < j →
    (0 < rangeRef j → rangeProb j n ≤ ENNReal.ofReal (2 * (rangeRef j).toReal)) ∧
    ∀ i : I, 0 < endRef i j → 0 < endProb i j n ∧
      Real.log (endRef i j).toReal - Real.log 2 ≤ Real.log (endProb i j n).toReal
  have hα := hY.increments.strictlyStable.isAlphaStable.alpha_pos
  have hA (j : ℕ) : A j ^ α = (j : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg j)]
    have he : (1 / α) * α = 1 := by field_simp [hα.ne']
    rw [he, Real.rpow_one]
  have hs := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
    hY.increments.strictlyStable
  have hκtop := (stableScaleTime_tendsto_atTop_of_stableSlowVariation hα
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hs).comp hscale
  have hbaseTop : Tendsto base atTop atTop := Asymptotics.tendsto_floorBlockLength_atTop hκtop
  have hbaseRatio : Tendsto (fun n => (base n : ℝ) / κ (scale n)) atTop (nhds 1) :=
    Asymptotics.tendsto_floorBlockLength_div_argument hκtop
  have hfixed (j : ℕ) : ∀ᶠ n : ℕ in atTop, extra j n := by
    by_cases hj : 1 < j
    · have hja : 1 < A j := Real.one_lt_rpow (by exact_mod_cast hj) (one_div_pos.2 hα)
      have htr : Tendsto (fun n => ((j * base n : ℕ) : ℝ) / κ (scale n))
          atTop (nhds (A j ^ α)) := by
        simpa only [Nat.cast_mul, mul_div_assoc, mul_one, hA] using hbaseRatio.const_mul (j : ℝ)
      have he := h.eventually_inverseTime_block_comparisons ν μ hν hY hDOA hcenter
        hinverse hscale hja (time := fun n => ((j * base n : ℕ) : ℝ≥0)) htr (fun i => d i - 1) (fun i => d i + 1) l u
      exact he.mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ hh => False.elim (hj hh)
  obtain ⟨k, hkpos, hkmono, hktop, _, hatop, _, _, htimeSmall, _, hcenterPos,
      _, hcenterLog, _, hextra⟩ :=
    h.exists_slow_inverseTime_logRate ν μ hν hY hDOA hcenter hinverse hscale hsmall
      hcdf hEscape hfixed
  let time (n : ℕ) := k n * base n
  let a (n : ℕ) := A (k n)
  have hapow (n : ℕ) : (a n)⁻¹ ^ α = (k n : ℝ)⁻¹ := by
    rw [Real.inv_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _), hA]
  have hatop' : Tendsto a atTop atTop := hatop
  have hapos (n : ℕ) : 0 < a n := Real.rpow_pos_of_pos (by exact_mod_cast hkpos n) _
  have hzero : Tendsto (fun n => (a n)⁻¹ ^ α) atTop (nhds 0) := by
    simpa only [Real.zero_rpow hα.ne', Function.comp_def] using
      ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp
        (tendsto_inv_atTop_zero.comp hatop'))
  have hradius : Tendsto (fun a : ℝ => 1 / (a - 1)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa only [one_div, Function.comp_def, id_eq, sub_eq_add_neg] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
      exact one_div_pos.2 (sub_pos.2 ha)
  have hratio : Tendsto (fun a : ℝ => a⁻¹ / (1 / (a - 1))) atTop (nhds 1) := by
    have ht : Tendsto (fun a : ℝ => 1 - a⁻¹) atTop (nhds 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
    field_simp [ha.ne', (sub_pos.2 ha).ne']
  have hrangeRef : Tendsto (fun n => (a n)⁻¹ ^ α *
      Real.log (rangeRef (k n)).toReal) atTop (nhds C) := by
    simpa only [Real.one_rpow, one_mul, Function.comp_def] using
      (hRange.2.tendsto_mul_log_of_radius_ratio hradius hratio (by norm_num : (0 : ℝ) < 1)).comp hatop'
  have hbaseStable := hRange.tendsto_stableRangeLogRate_of_isStableLevyProcess hY
  have hendRef (i : I) : Tendsto (fun n => (a n)⁻¹ ^ α *
      Real.log (endRef i (k n)).toReal) atTop (nhds C) := by
    have he := hY.isStableClockProcessLaw_unitIntervalPathLaw.tendsto_inv_rpow_mul_log_openEndpoint
      hY hcdf hbaseStable (d := d i) (radius := 1) (hd i)
      (hc i) (hcb i) (hb i) (by norm_num)
    simpa [endRef, Q, a, l, u, one_div, mul_comm, Function.comp_def, div_eq_mul_inv] using he.comp hatop'
  have hrefPos : (∀ᶠ n : ℕ in atTop, 0 < rangeRef (k n)) ∧
      ∀ i : I, ∀ᶠ n : ℕ in atTop, 0 < endRef i (k n) := by
    have hpos_of_rate {p : ℕ → ℝ≥0∞}
        (hp : Tendsto (fun n => (a n)⁻¹ ^ α * Real.log (p n).toReal) atTop (nhds C)) :
        ∀ᶠ n : ℕ in atTop, 0 < p n := by
      filter_upwards [hp.eventually (Iio_mem_nhds hEscape.2.negative)] with n hn
      by_contra hnot
      have he : p n = 0 := le_antisymm (not_lt.1 hnot) bot_le
      simp only [he, ENNReal.toReal_zero, Real.log_zero, mul_zero] at hn
      exact lt_irrefl _ hn
    exact ⟨hpos_of_rate hrangeRef, fun i => hpos_of_rate (hendRef i)⟩
  have hdata : ∀ᶠ n : ℕ in atTop,
      (0 < rangeProb (k n) n ∧
        Real.log (P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
          (-scale n) (scale n))).toReal ≤ Real.log (rangeProb (k n) n).toReal ∧
        Real.log (rangeProb (k n) n).toReal ≤
          Real.log (rangeRef (k n)).toReal + Real.log 2) ∧
      ∀ i : I, 0 < endProb i (k n) n ∧
        Real.log (endRef i (k n)).toReal - Real.log 2 ≤ Real.log (endProb i (k n) n).toReal ∧
        Real.log (endProb i (k n) n).toReal ≤
          Real.log (rangeProb (k n) n).toReal := by
    filter_upwards [hextra, hktop.eventually_gt_atTop 1, hrefPos.1,
      eventually_all.2 hrefPos.2, hcenterPos, hscale.eventually_gt_atTop 0]
      with n he hkn hrpos hepos hcpos hx
    have he' := he hkn
    have hc := h.unitIntervalPathLaw_measure_scaled_rangeInOpenInterval
      (time n : ℝ≥0) (inv_pos.2 hx) (-1) 1
    have hr := h.unitIntervalPathLaw_measure_scaled_oscillationInOpenTube
      (time n : ℝ≥0) (inv_pos.2 hx) 2
    simp only [div_inv_eq_mul, neg_one_mul, one_mul] at hc hr
    have hdom : P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
        (-scale n) (scale n)) ≤ rangeProb (k n) n := by
      change _ ≤ P (rationalHorizonTubeEvent X (time n : ℝ≥0) (2 * scale n))
      rw [← hc, ← hr]
      apply measure_mono
      rintro f ⟨δ, hδ, hf⟩
      refine ⟨2 * δ, by positivity, fun s t => ?_⟩
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hf s).1, (hf s).2, (hf t).1, (hf t).2]
    have hrreal : 0 < (rangeRef (k n)).toReal :=
      ENNReal.toReal_pos hrpos.ne' (measure_ne_top _ _)
    have hUpper : Real.log (rangeProb (k n) n).toReal ≤
        Real.log (rangeRef (k n)).toReal + Real.log 2 := by
      have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top (he'.1 hrpos)
      rw [ENNReal.toReal_ofReal (by positivity)] at hp
      have hlog := Real.log_le_log
        (ENNReal.toReal_pos (hcpos.trans_le hdom).ne' (measure_ne_top _ _)) hp
      simpa only [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hrreal.ne', add_comm] using hlog
    refine ⟨⟨hcpos.trans_le hdom, Real.log_le_log
      (ENNReal.toReal_pos hcpos.ne' (measure_ne_top _ _))
      (ENNReal.toReal_mono (measure_ne_top _ _) hdom), hUpper⟩, ?_⟩
    intro i
    have hi := he'.2 i (hepos i)
    refine ⟨hi.1, hi.2, ?_⟩
    apply Real.log_le_log (ENNReal.toReal_pos hi.1.ne' (measure_ne_top _ _))
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    change P _ ≤ P (rationalHorizonTubeEvent X (time n : ℝ≥0) (2 * scale n))
    have hevent := h.unitIntervalPathLaw_measure_scaled_rangeInOpenIntervalEndsIn
      (time n : ℝ≥0) (inv_pos.2 hx) (d i - 1) (d i + 1) (l i) (u i)
    simp only [div_inv_eq_mul] at hevent
    change P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
      ((d i - 1) * scale n) ((d i + 1) * scale n)
      (l i * scale n) (u i * scale n)) ≤ _
    rw [← hr, ← hevent]
    apply measure_mono
    intro f hf
    obtain ⟨δ, hδ, hf⟩ := hf.1
    refine ⟨2 * δ, by positivity, fun s t => ?_⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hf s).1, (hf s).2, (hf t).1, (hf t).2]
  have hrangeLog : Tendsto (fun n => (a n)⁻¹ ^ α *
      Real.log (rangeProb (k n) n).toReal) atTop (nhds C) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hcenterLog
      (by simpa only [zero_mul, add_zero] using hrangeRef.add (hzero.mul_const (Real.log 2)))
    · filter_upwards [hdata] with n hn
      exact mul_le_mul_of_nonneg_left hn.1.2.1 (Real.rpow_nonneg (inv_nonneg.2 (hapos n).le) α)
    · filter_upwards [hdata] with n hn
      have he := mul_le_mul_of_nonneg_left hn.1.2.2
        (Real.rpow_nonneg (inv_nonneg.2 (hapos n).le) α)
      simpa only [mul_add] using he
  have hendLog (i : I) : Tendsto (fun n => (a n)⁻¹ ^ α *
      Real.log (endProb i (k n) n).toReal) atTop (nhds C) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [zero_mul, sub_zero] using (hendRef i).sub (hzero.mul_const (Real.log 2))) hrangeLog
    · filter_upwards [hdata] with n hn
      have he := mul_le_mul_of_nonneg_left (hn.2 i).2.1
        (Real.rpow_nonneg (inv_nonneg.2 (hapos n).le) α)
      simpa only [mul_sub] using he
    · filter_upwards [hdata] with n hn
      exact mul_le_mul_of_nonneg_left (hn.2 i).2.2
        (Real.rpow_nonneg (inv_nonneg.2 (hapos n).le) α)
  have htransfer {p : ℕ → ℝ≥0∞}
      (hp : Tendsto (fun n => (a n)⁻¹ ^ α * Real.log (p n).toReal) atTop (nhds C)) :
      Tendsto (fun n => κ (scale n) / (time n : ℝ) * Real.log (p n).toReal)
        atTop (nhds C) := by
    have he := (hbaseRatio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).mul hp
    simp only [inv_one, one_mul] at he
    apply he.congr'
    filter_upwards [hbaseTop.eventually_gt_atTop 0, hκtop.eventually_gt_atTop 0]
      with n hb hx
    have hb' : (base n : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hk' : (k n : ℝ) ≠ 0 := by exact_mod_cast (hkpos n).ne'
    dsimp only [Function.comp_def] at hx
    dsimp only [time]
    rw [hapow n, Nat.cast_mul]
    field_simp [hb', hk', hx.ne']
  refine ⟨k, hkpos, hkmono, hktop, htimeSmall, ?_,
    hdata.mono fun _ hn => hn.1.1, htransfer hrangeLog,
    fun i => hdata.mono fun _ hn => (hn.2 i).1, fun i => htransfer (hendLog i)⟩
  filter_upwards [hbaseTop.eventually_gt_atTop 0] with n hn
  exact Nat.mul_pos (hkpos n) hn

end ProbabilityTheory.IsLevyProcess
