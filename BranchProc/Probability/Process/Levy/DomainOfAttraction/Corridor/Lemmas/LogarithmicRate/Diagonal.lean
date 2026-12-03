/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import all BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.Lemmas.LogarithmicRate.FixedComparison
import BranchProc.Order.Filter.SlowDiagonal
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.SmallScale

namespace BranchProc

/-!
# Slow logarithmic comparison on the inverse time scale

## Internal proof declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_slow_inverseTime_logRate`: a positive integer multiplier `kₙ→∞`, with
  `aₙ=kₙ^(1/α)`, preserves `aₙ xₙ/Bₙ→0`, the rounded time ratio
  `⌊κ(aₙxₙ)⌋/(aₙ^α κ(xₙ))→1`, and the actual source log-rate
  at the exact time `kₙ⌊κ(xₙ)⌋=aₙ^α⌊κ(xₙ)⌋`.

This is the quantitative core of A. A. Mogul'skii, “Small deviations in the
sample function space”, Theorem 4, §5, reusing equations (42)--(44),
pp. 762--763, *Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974),
755--765; English translation, *Theory of Probability and Its Applications*
19(4) (1975), 726--736, DOI:10.1137/1119081. Open/closed width bounds
replace an unnecessary exact fixed-width continuity premise. Additional
fixed-parameter eventual conditions are retained by the same selector, through
finite intersection before diagonal selection. All selectors
are deterministic and slow; no random-time increment property is used.
-/

open _root_.Filter _root_.BranchProc.Filter _root_.MeasureTheory Skorokhod
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

section

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

private lemma shifted_corridor_log_limit
    {α C : ℝ} {μ : Measure ℝ} {Q : Measure (CadlagPath unitInterval ℝ)}
    [IsProbabilityMeasure Q] (h : HasStableCenteredCorridorEscapeRate α μ Q C) (b : ℝ) :
    Tendsto (fun a : ℝ => a⁻¹ ^ α *
      Real.log (Q (stableProcessCenteredCorridor (1 / (a + b)))).toReal)
      atTop (nhds C) := by
  have hplus : Tendsto (fun a : ℝ => a + b) atTop atTop :=
    tendsto_atTop_add_const_right atTop b tendsto_id
  have hr : Tendsto (fun a : ℝ => 1 / (a + b)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hplus
    · filter_upwards [hplus.eventually_gt_atTop 0] with a ha
      exact one_div_pos.2 ha
  have hratio : Tendsto (fun a : ℝ => (1 / a) / (1 / (a + b))) atTop (nhds 1) := by
    have ht : Tendsto (fun a : ℝ => 1 + b * a⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul b)
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), hplus.eventually_gt_atTop 0] with a ha hab
    field_simp [ha.ne', hab.ne']
  simpa only [one_div, Real.one_rpow, one_mul] using
    h.2.tendsto_mul_log_of_radius_ratio hr hratio (by norm_num : (0 : ℝ) < 1)


lemma exists_slow_inverseTime_logRate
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
    {extra : ℕ → ℕ → Prop} (hExtra : ∀ k, ∀ᶠ n : ℕ in atTop, extra k n) :
    ∃ k : ℕ → ℕ, (∀ n, 0 < k n) ∧ Monotone k ∧ Tendsto k atTop atTop ∧
      let a (n : ℕ) := (k n : ℝ) ^ (1 / α)
      let time (n : ℕ) := k n * Asymptotics.floorBlockLength
        (fun n => stableScaleTime α (ν : Measure ℝ) (scale n)) n
      Monotone a ∧ Tendsto a atTop atTop ∧
      Tendsto (fun n => a n * (scale n / normalization n)) atTop (nhds 0) ∧
      Tendsto (fun n =>
        (Asymptotics.floorBlockLength
          (fun n => stableScaleTime α (ν : Measure ℝ) (a n * scale n)) n : ℝ) /
          (a n ^ α * stableScaleTime α (ν : Measure ℝ) (scale n))) atTop (nhds 1) ∧
      Tendsto (fun n => (time n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
      (∀ᶠ n : ℕ in atTop, time n ≤ n) ∧
      (∀ᶠ n : ℕ in atTop, 0 < P (fullSegmentCorridorEvent X 0
        (time n : ℝ≥0) (-scale n) (scale n))) ∧
      Tendsto (fun n =>
        Real.log (P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
          (-scale n) (scale n))).toReal /
        Real.log ((hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ))
          (stableProcessCenteredCorridor (1 / a n))).toReal) atTop (nhds 1) ∧
      Tendsto (fun n => (a n)⁻¹ ^ α *
        Real.log (P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
          (-scale n) (scale n))).toReal) atTop (nhds C) ∧
      Tendsto (fun n =>
        (stableScaleTime α (ν : Measure ℝ) (scale n) / (time n : ℝ)) *
          Real.log (P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
            (-scale n) (scale n))).toReal) atTop (nhds C) ∧
      (∀ᶠ n : ℕ in atTop, extra (k n) n) := by
  let Q := hY.unitIntervalPathLaw
  have hs := hY.increments.strictlyStable
  have hα := hs.isAlphaStable.alpha_pos
  have hαinv : 0 < 1 / α := one_div_pos.2 hα
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hs
  have hκ := stableScaleTime_isRegularlyVaryingAtTop hslow
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hα hs.isAlphaStable.alpha_le_two hslow
  have hκxtop := hκtop.comp hscale
  let base := Asymptotics.floorBlockLength
    (fun n => stableScaleTime α (ν : Measure ℝ) (scale n))
  have hbaseTop : Tendsto base atTop atTop := Asymptotics.tendsto_floorBlockLength_atTop hκxtop
  have hbaseRatio : Tendsto (fun n => (base n : ℝ) /
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds 1) := by
    simpa only [Function.comp_def, base, Asymptotics.floorBlockLength] using
      Asymptotics.tendsto_floorBlockLength_div_argument hκxtop
  let amplitude (k : ℕ) : ℝ := (k : ℝ) ^ (1 / α)
  have hApow (k : ℕ) : amplitude k ^ α = (k : ℝ) := by
    dsimp only [amplitude]
    rw [← Real.rpow_mul (Nat.cast_nonneg k)]
    have hm : (1 / α) * α = 1 := by field_simp [hα.ne']
    rw [hm, Real.rpow_one]
  have hAmono : Monotone amplitude := by
    intro i j hij
    exact Real.rpow_le_rpow (Nat.cast_nonneg i) (Nat.cast_le.2 hij) hαinv.le
  have hAtop : Tendsto amplitude atTop atTop :=
    (tendsto_rpow_atTop hαinv).comp tendsto_natCast_atTop_atTop
  let probability (k n : ℕ) :=
    P (fullSegmentCorridorEvent X 0 ((k * base n : ℕ) : ℝ≥0) (-scale n) (scale n))
  let logarithm (k n : ℕ) := Real.log (probability k n).toReal
  let property (k n : ℕ) : Prop := 1 < (k : ℝ) →
    0 < probability k n ∧
    Real.log ((Q : Measure (CadlagPath unitInterval ℝ))
        (stableProcessCenteredCorridor (1 / (amplitude k + 1)))).toReal - Real.log 2 ≤
      logarithm k n ∧
    logarithm k n ≤ Real.log ((Q : Measure (CadlagPath unitInterval ℝ))
        (stableProcessCenteredCorridor (1 / (amplitude k - 1)))).toReal + Real.log 2 ∧
    |amplitude k * (scale n / normalization n)| < 1 / ((k : ℝ) + 1) ∧
    |(stableScaleTime α (ν : Measure ℝ) (amplitude k * scale n) /
        stableScaleTime α (ν : Measure ℝ) (scale n)) / (amplitude k ^ α) - 1| <
      1 / ((k : ℝ) + 1)
  have hfixed : ∀ k, ∀ᶠ n : ℕ in atTop, property k n := by
    intro k
    by_cases hk : 1 < (k : ℝ)
    · have hkpos : 0 < k := by exact_mod_cast lt_trans zero_lt_one hk
      have hA : 1 < amplitude k := Real.one_lt_rpow hk hαinv
      have hApos : 0 < amplitude k := lt_trans zero_lt_one hA
      have ht : Tendsto (fun n => k * base n) atTop atTop :=
        tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ hkpos) hbaseTop
      have htr : Tendsto (fun n => ((k * base n : ℕ) : ℝ) /
          stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (amplitude k ^ α)) := by
        simpa only [Nat.cast_mul, mul_div_assoc, mul_one, hApow] using
          hbaseRatio.const_mul (k : ℝ)
      have hb := h.eventually_inverseTime_log_bounds ν μ hν hY hDOA hcenter
        hinverse hscale hcdf hA ht htr
      have hprod : Tendsto (fun n => amplitude k * (scale n / normalization n))
          atTop (nhds 0) := by simpa only [mul_zero] using hsmall.const_mul (amplitude k)
      have hprodBound : ∀ᶠ n : ℕ in atTop,
          |amplitude k * (scale n / normalization n)| < 1 / ((k : ℝ) + 1) := by
        have he := hprod.eventually (Metric.ball_mem_nhds 0 (by positivity :
          (0 : ℝ) < 1 / ((k : ℝ) + 1)))
        simpa only [mul_zero, Metric.mem_ball, Real.dist_eq, sub_zero] using he
      have hreg : Tendsto (fun n =>
          (stableScaleTime α (ν : Measure ℝ) (amplitude k * scale n) /
            stableScaleTime α (ν : Measure ℝ) (scale n)) / (amplitude k ^ α))
          atTop (nhds 1) := by
        simpa only [div_self (Real.rpow_pos_of_pos hApos α).ne', Function.comp_def] using
          ((hκ.ratio_tendsto hApos).comp hscale).div_const (amplitude k ^ α)
      have hregBound : ∀ᶠ n : ℕ in atTop,
          |(stableScaleTime α (ν : Measure ℝ) (amplitude k * scale n) /
            stableScaleTime α (ν : Measure ℝ) (scale n)) / (amplitude k ^ α) - 1| <
            1 / ((k : ℝ) + 1) := by
        have he := hreg.eventually (Metric.ball_mem_nhds 1 (by positivity :
          (0 : ℝ) < 1 / ((k : ℝ) + 1)))
        simpa only [Metric.mem_ball, Real.dist_eq] using he
      filter_upwards [hb, hprodBound, hregBound] with n hn hpn hrn
      exact fun _ => ⟨hn.1, hn.2.1, hn.2.2, hpn, hrn⟩
    · exact Eventually.of_forall fun n hh => False.elim (hk hh)
  obtain ⟨d, hdmono, hd, hdiag⟩ :=
    Filter.exists_tendsto_slowDiagonal (fun k => (hfixed (k + 1)).and (hExtra (k + 1)))
  let k (n : ℕ) := d n + 1
  have hkpos (n : ℕ) : 0 < k n := Nat.succ_pos _
  have hkmono : Monotone k := fun i j hij => Nat.add_le_add_right (hdmono hij) 1
  have hktop : Tendsto k atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ (d n)) hd
  let a (n : ℕ) := amplitude (k n)
  let time (n : ℕ) := k n * base n
  let logprob (n : ℕ) := logarithm (k n) n
  have hamono : Monotone a := hAmono.comp hkmono
  have hatop : Tendsto a atTop atTop := hAtop.comp hktop
  have hapos (n : ℕ) : 0 < a n :=
    Real.rpow_pos_of_pos (by exact_mod_cast hkpos n) (1 / α)
  have hapow (n : ℕ) : a n ^ α = (k n : ℝ) := hApow (k n)
  have hdata : ∀ᶠ n : ℕ in atTop,
      0 < probability (k n) n ∧
      Real.log ((Q : Measure (CadlagPath unitInterval ℝ))
          (stableProcessCenteredCorridor (1 / (a n + 1)))).toReal - Real.log 2 ≤ logprob n ∧
      logprob n ≤ Real.log ((Q : Measure (CadlagPath unitInterval ℝ))
          (stableProcessCenteredCorridor (1 / (a n - 1)))).toReal + Real.log 2 ∧
      |a n * (scale n / normalization n)| < 1 / ((k n : ℝ) + 1) ∧
      |(stableScaleTime α (ν : Measure ℝ) (a n * scale n) /
        stableScaleTime α (ν : Measure ℝ) (scale n)) / (a n ^ α) - 1| <
        1 / ((k n : ℝ) + 1) := by
    filter_upwards [hdiag, hktop.eventually_gt_atTop 1] with n hn hkn
    exact hn.1 (by exact_mod_cast hkn)
  have htol : Tendsto (fun n => 1 / ((k n : ℝ) + 1)) atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hktop))
  have hproduct : Tendsto (fun n => a n * (scale n / normalization n)) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hdata, htol.eventually (Iio_mem_nhds hε)] with n hn hsmalln
    simpa only [Real.dist_eq, sub_zero] using hn.2.2.2.1.trans hsmalln
  have hratio : Tendsto (fun n =>
      (stableScaleTime α (ν : Measure ℝ) (a n * scale n) /
        stableScaleTime α (ν : Measure ℝ) (scale n)) / (a n ^ α)) atTop (nhds 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hdata, htol.eventually (Iio_mem_nhds hε)] with n hn hsmalln
    simpa only [Real.dist_eq] using hn.2.2.2.2.trans hsmalln
  have hz : Tendsto (fun n => (a n)⁻¹ ^ α) atTop (nhds 0) := by
    have ht := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp
      (tendsto_inv_atTop_zero.comp hatop)
    simpa only [Real.zero_rpow hα.ne', Function.comp_def] using ht
  have hlo := (shifted_corridor_log_limit hEscape 1).comp hatop
  have hup := (shifted_corridor_log_limit hEscape (-1)).comp hatop
  have herror := hz.mul_const (Real.log 2)
  have hlog : Tendsto (fun n => (a n)⁻¹ ^ α * logprob n) atTop (nhds C) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [Function.comp_def, zero_mul, sub_zero, Q] using hlo.sub herror)
      (by simpa only [Function.comp_def, zero_mul, add_zero, sub_eq_add_neg, Q] using hup.add herror)
    · filter_upwards [hdata] with n hn
      simpa only [mul_sub] using mul_le_mul_of_nonneg_left hn.2.1
        (Real.rpow_nonneg (inv_nonneg.2 (hapos n).le) α)
    · filter_upwards [hdata] with n hn
      simpa only [mul_add, sub_eq_add_neg] using mul_le_mul_of_nonneg_left hn.2.2.1
        (Real.rpow_nonneg (inv_nonneg.2 (hapos n).le) α)
  have href : Tendsto (fun n => (a n)⁻¹ ^ α *
      Real.log ((Q : Measure (CadlagPath unitInterval ℝ))
        (stableProcessCenteredCorridor (1 / a n))).toReal) atTop (nhds C) := by
    simpa only [Function.comp_def, Real.one_rpow, div_one, Q] using
      (hEscape.tendsto_inv_rpow_mul_log (r := 1) (by norm_num)).comp hatop
  have hquot : Tendsto (fun n =>
      ((a n)⁻¹ ^ α * logprob n) /
        ((a n)⁻¹ ^ α * Real.log ((Q : Measure (CadlagPath unitInterval ℝ))
          (stableProcessCenteredCorridor (1 / a n))).toReal)) atTop (nhds 1) := by
    simpa only [Pi.div_def, div_self hEscape.2.negative.ne] using hlog.div href hEscape.2.negative.ne
  have hlogRatio : Tendsto (fun n => logprob n /
      Real.log ((Q : Measure (CadlagPath unitInterval ℝ))
        (stableProcessCenteredCorridor (1 / a n))).toReal) atTop (nhds 1) := by
    apply hquot.congr'
    exact Eventually.of_forall fun n =>
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos (inv_pos.2 (hapos n)) α).ne'
  have hargtop := hκtop.comp (hatop.atTop_mul_atTop₀ hscale)
  have hfloor := Asymptotics.tendsto_floorBlockLength_div_argument hargtop
  have hfloorRatio : Tendsto (fun n =>
      (Asymptotics.floorBlockLength
        (fun n => stableScaleTime α (ν : Measure ℝ) (a n * scale n)) n : ℝ) /
        (a n ^ α * stableScaleTime α (ν : Measure ℝ) (scale n))) atTop (nhds 1) := by
    have ht := hfloor.mul hratio
    have ht' : Tendsto (fun n =>
        (Asymptotics.floorBlockLength
          (fun n => stableScaleTime α (ν : Measure ℝ) (a n * scale n)) n : ℝ) /
          stableScaleTime α (ν : Measure ℝ) (a n * scale n) *
        (stableScaleTime α (ν : Measure ℝ) (a n * scale n) /
          stableScaleTime α (ν : Measure ℝ) (scale n) / a n ^ α)) atTop (nhds 1) := by
      simpa only [one_mul, Function.comp_def, Asymptotics.floorBlockLength] using ht
    apply ht'.congr'
    filter_upwards [hargtop.eventually_gt_atTop 0, hκxtop.eventually_gt_atTop 0] with n harg hx
    dsimp only [Function.comp_def] at harg hx
    field_simp [harg.ne', hx.ne', (Real.rpow_pos_of_pos (hapos n) α).ne']
  have hwideSmall : Tendsto (fun n => (a n * scale n) / normalization n)
      atTop (nhds 0) := by
    simpa only [mul_div_assoc] using hproduct
  have hwideRate := tendsto_stableSmallDeviationRate_zero_of_slowVariation
    (hDOA.tendsto_scale_atTop hs.isAlphaStable) hinverse
    (hatop.atTop_mul_atTop₀ hscale) hwideSmall hα hs.isAlphaStable.alpha_le_two hslow
  have hwideTime : Tendsto (fun n =>
      stableScaleTime α (ν : Measure ℝ) (a n * scale n) / (n : ℝ))
      atTop (nhds 0) := by
    change Tendsto (fun n => (a n * scale n) ^ α /
      ((n : ℝ) * stableSlowVariation α (ν : Measure ℝ) (a n * scale n)))
      atTop (nhds 0) at hwideRate
    simpa only [stableScaleTime, div_div, mul_comm] using hwideRate
  have htimeRatio : Tendsto (fun n => (time n : ℝ) /
      stableScaleTime α (ν : Measure ℝ) (a n * scale n)) atTop (nhds 1) := by
    have ht := hbaseRatio.div hratio (by norm_num : (1 : ℝ) ≠ 0)
    apply (show Tendsto (fun n => ((base n : ℝ) /
        stableScaleTime α (ν : Measure ℝ) (scale n)) /
        ((stableScaleTime α (ν : Measure ℝ) (a n * scale n) /
          stableScaleTime α (ν : Measure ℝ) (scale n)) / (a n ^ α)))
        atTop (nhds 1) from by simpa only [Pi.div_def, div_one] using ht).congr'
    filter_upwards [hargtop.eventually_gt_atTop 0, hκxtop.eventually_gt_atTop 0] with n ha hx
    dsimp only [Function.comp_def] at ha hx
    dsimp only [time]
    rw [hapow n, Nat.cast_mul]
    field_simp [ha.ne', hx.ne']
  have htimeSmall : Tendsto (fun n => (time n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have ht := htimeRatio.mul hwideTime
    apply (show Tendsto (fun n => ((time n : ℝ) /
        stableScaleTime α (ν : Measure ℝ) (a n * scale n)) *
        (stableScaleTime α (ν : Measure ℝ) (a n * scale n) / (n : ℝ)))
        atTop (nhds 0) from by simpa only [one_mul] using ht).congr'
    filter_upwards [hargtop.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_def] at hn
    field_simp [hn.ne']
  have htimeLe : ∀ᶠ n : ℕ in atTop, time n ≤ n := by
    filter_upwards [htimeSmall.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_gt_atTop (0 : ℕ)] with n hn hnp
    have hnp' : (0 : ℝ) < n := by exact_mod_cast hnp
    have hlt := (div_lt_one hnp').1 hn
    exact_mod_cast hlt.le
  have hfinal : Tendsto (fun n =>
      ((base n : ℝ) / stableScaleTime α (ν : Measure ℝ) (scale n))⁻¹ *
        ((a n)⁻¹ ^ α * logprob n)) atTop (nhds C) := by
    simpa only [inv_one, one_mul] using (hbaseRatio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).mul hlog
  have hrate : Tendsto (fun n =>
      (stableScaleTime α (ν : Measure ℝ) (scale n) / (time n : ℝ)) * logprob n)
      atTop (nhds C) := by
    apply hfinal.congr'
    filter_upwards [hbaseTop.eventually_gt_atTop 0, hκxtop.eventually_gt_atTop 0] with n hb hx
    have hb' : (base n : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hk' : (k n : ℝ) ≠ 0 := by exact_mod_cast (hkpos n).ne'
    dsimp only [Function.comp_def] at hx
    dsimp only [time]
    rw [Real.inv_rpow (hapos n).le α, hapow n, Nat.cast_mul]
    field_simp [hb', hk', hx.ne']
  exact ⟨k, hkpos, hkmono, hktop, hamono, hatop, hproduct, hfloorRatio, htimeSmall, htimeLe,
    hdata.mono fun _ hn => hn.1, hlogRatio, hlog, hrate,
    hdiag.mono fun _ hn => hn.2⟩

end ProbabilityTheory.IsLevyProcess

end
