/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import all BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.Lemmas.EndpointLogRate.Lower

namespace BranchProc

/-!
# Centered-start endpoint rate

## Internal proof declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.endpoint_logRate`: the same source escape
  rate `ℓ*C` holds with any fixed interior terminal window at real horizons
  `Tₙ/n→ℓ>0`. Widened-window lower bounds are squeezed spatially; the upper
  bound is the existing centered corridor rate.

Mogul'skii (1974), “Small deviations in the sample function space”, Theorem 4,
§5 and Lemma 1(II), DOI:10.1137/1119081. No boundary-nullity is used.
-/

open _root_.Filter _root_.MeasureTheory Skorokhod _root_.Set
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

private lemma eventually_endpoint_log_lower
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
    {C ell : ℝ} (hRange : HasStableProcessEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)
    {horizon : ℕ → ℝ≥0}
    (hH : Tendsto (fun n => (horizon n : ℝ) / (n : ℝ)) atTop (nhds ell)) (hell : 0 < ell)
    {l u : ℝ} (hl : -1 < l) (hlu : l < u) (hu : u < 1)
    {b : ℝ} (hb : b < ell * C) :
    ∀ᶠ n : ℕ in atTop,
      0 < P (fullSegmentCorridorReturnEvent X 0 (horizon n)
        (-scale n) (scale n) (l * scale n) (u * scale n)) ∧
      b < stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
        Real.log (P (fullSegmentCorridorReturnEvent X 0 (horizon n)
          (-scale n) (scale n) (l * scale n) (u * scale n))).toReal := by
  have hcont : ContinuousAt (fun η : ℝ => (1 + η) ^ α * (ell * C / (1 - 4 * η) ^ α)) 0 := by
    fun_prop (disch := norm_num)
  have hlim : Tendsto (fun η : ℝ => (1 + η) ^ α * (ell * C / (1 - 4 * η) ^ α))
      (nhds 0) (nhds (ell * C)) := by simpa using hcont.tendsto
  have he : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η < 1 / 8 ∧ η < (u - l) / 12 ∧
      b < (1 + η) ^ α * (ell * C / (1 - 4 * η) ^ α) :=
    by
      have he0 : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
      filter_upwards [he0,
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 8)).filter_mono nhdsWithin_le_nhds,
        (eventually_lt_nhds (by linarith : (0 : ℝ) < (u - l) / 12)).filter_mono nhdsWithin_le_nhds,
        (hlim.eventually (Ioi_mem_nhds hb)).filter_mono nhdsWithin_le_nhds] with η h0 h1 h2 h3
      exact ⟨h0, h1, h2, h3⟩
  obtain ⟨η, hη, hηsmall, hηgap, hηb⟩ := he.exists
  let small (n : ℕ) := scale n / (1 + η)
  have hbpos : 0 < 1 + η := by linarith
  have hsTop : Tendsto small atTop atTop := hscale.atTop_div_const hbpos
  have hsNorm : Tendsto (fun n => small n / normalization n) atTop (nhds 0) := by
    simpa only [small, div_div, mul_comm, zero_div] using hsmall.div_const (1 + η)
  obtain ⟨L, hL, hbound⟩ := h.exists_endpoint_log_lower ν μ hν hY hDOA hcenter hinverse
    hsTop hsNorm hcdf
    (w := 1 - 2 * η) (δ := η) (l := l + 2 * η) (u := u - 2 * η)
    (innerLower := l + 3 * η) (innerUpper := u - 3 * η)
    (by linarith) hη (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (r := 1 - 4 * η) (ε := η)
    (by linarith) (by linarith) hη hRange hH hell
  let κ := stableScaleTime α (ν : Measure ℝ)
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκ := stableScaleTime_isRegularlyVaryingAtTop hslow
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow
  have hratio : Tendsto (fun n => κ (scale n) / κ (small n)) atTop (nhds ((1 + η) ^ α)) := by
    have hh := (hκ.ratio_tendsto hbpos).comp hsTop
    apply hh.congr'
    filter_upwards [] with n
    have heq : (1 + η) * small n = scale n := by dsimp [small]; field_simp
    simp only [Function.comp_def, heq, κ]
  have hscaled := hratio.mul hL
  filter_upwards [hbound, hscaled.eventually (Ioi_mem_nhds hηb),
    hscale.eventually_gt_atTop 0, (hκtop.comp hscale).eventually_gt_atTop 0,
    (hκtop.comp hsTop).eventually_gt_atTop 0] with n hn hLn hx hk hks
  change 0 < κ (scale n) at hk
  change 0 < κ (small n) at hks
  have hsub : fullSegmentCorridorReturnEvent X 0 (horizon n)
      (-(1 + η) * small n) ((1 + η) * small n)
      ((l + 2 * η - η) * small n) ((u - 2 * η + η) * small n) ⊆
      fullSegmentCorridorReturnEvent X 0 (horizon n)
        (-scale n) (scale n) (l * scale n) (u * scale n) := by
    apply fullSegmentCorridorReturnEvent_mono_bounds
    · dsimp only [small]
      apply le_of_eq
      field_simp [hbpos.ne']
    · dsimp only [small]
      apply le_of_eq
      field_simp [hbpos.ne']
    · dsimp only [small]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hbpos).2
      have hh := mul_le_mul_of_nonneg_right
        (show l * (1 + η) ≤ l + 2 * η - η by nlinarith) hx.le
      convert hh using 1; ring
    · dsimp only [small]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hbpos).2
      have hh := mul_le_mul_of_nonneg_right
        (show u - 2 * η + η ≤ u * (1 + η) by nlinarith) hx.le
      convert hh using 1; ring
  have hp := measure_mono (μ := P) hsub
  have ht := hn.1.trans_le hp
  have hlog := Real.log_le_log (ENNReal.toReal_pos hn.1.ne' (measure_ne_top _ _))
    (ENNReal.toReal_mono (measure_ne_top _ _) hp)
  have hscaledL := mul_le_mul_of_nonneg_left hn.2 (div_nonneg hk.le hks.le)
  have hcancel : κ (scale n) / κ (small n) *
      (κ (small n) / (n : ℝ) * Real.log (P (fullSegmentCorridorReturnEvent X 0 (horizon n)
        (-(1 + η) * small n) ((1 + η) * small n)
        ((l + 2 * η - η) * small n) ((u - 2 * η + η) * small n))).toReal) =
      κ (scale n) / (n : ℝ) * Real.log (P (fullSegmentCorridorReturnEvent X 0 (horizon n)
        (-(1 + η) * small n) ((1 + η) * small n)
        ((l + 2 * η - η) * small n) ((u - 2 * η + η) * small n))).toReal := by
    field_simp [hks.ne']
  rw [hcancel] at hscaledL
  exact ⟨ht, hLn.trans_le (hscaledL.trans (mul_le_mul_of_nonneg_left hlog
    (div_nonneg hk.le (Nat.cast_nonneg _))))⟩

lemma endpoint_logRate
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
    {C ell : ℝ} (hRange : HasStableProcessEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)
    {horizon : ℕ → ℝ≥0}
    (hH : Tendsto (fun n => (horizon n : ℝ) / (n : ℝ)) atTop (nhds ell)) (hell : 0 < ell)
    {l u : ℝ} (hl : -1 < l) (hlu : l < u) (hu : u < 1)
    : (∀ᶠ n : ℕ in atTop, 0 < P (fullSegmentCorridorReturnEvent X 0 (horizon n)
        (-scale n) (scale n) (l * scale n) (u * scale n))) ∧
      Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
        Real.log (P (fullSegmentCorridorReturnEvent X 0 (horizon n)
          (-scale n) (scale n) (l * scale n) (u * scale n))).toReal) atTop (nhds (ell * C)) := by
  have hlower (b : ℝ) (hb : b < ell * C) :=
    eventually_endpoint_log_lower h ν μ hν hY hDOA hcenter hinverse
      hscale hsmall hcdf hRange hH hell hl hlu hu hb
  have hpositive := (hlower (ell * C - 1) (by linarith)).mono fun _ hn => hn.1
  obtain ⟨C', _, hRange', _, hcenterRate⟩ :=
    BranchProc.ProbabilityTheory.HasIndepIncrements.corridor_logRate_of_stable_attraction (h := h.indepIncrements) h.stationaryIncrements
      h.ae_start_eq_zero (h.ae_cadlag.mono fun _ hh => hh.isRightContinuous)
      ν μ hν hY hDOA hcenter hinverse hscale hsmall hH hcdf
  have heq : C' = C := tendsto_nhds_unique hRange'.2.2.2.2 hRange.2.2.2.2
  subst C'
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow
  refine ⟨hpositive, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hb
    exact (hlower b hb).mono fun _ hn => hn.2
  · intro b hb
    filter_upwards [hpositive, hcenterRate.eventually (Iio_mem_nhds hb),
      (hκtop.comp hscale).eventually_gt_atTop 0] with n hn hbN hk
    have hlog := Real.log_le_log (ENNReal.toReal_pos hn.ne' (measure_ne_top _ _))
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun _ hh => hh.1)))
    exact (mul_le_mul_of_nonneg_left hlog (div_nonneg hk.le (Nat.cast_nonneg _))).trans_lt hbN

end ProbabilityTheory.IsLevyProcess
