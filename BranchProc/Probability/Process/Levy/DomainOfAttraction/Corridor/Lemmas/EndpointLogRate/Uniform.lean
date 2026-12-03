/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import all BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.Lemmas.EndpointLogRate.Centered
import BranchProc.Probability.Process.Path.Skorokhod.Corridor.SegmentStationarity

namespace BranchProc

/-!
# Uniform-start endpoint lower bounds

## Internal proof declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.eventually_uniform_endpoint_log_lower`:
  one slow entrance block reaches a small central window, after which the
  centered-start endpoint rate supplies a lower bound independent of every
  start in a fixed internal closed interval. The entrance has zero normalized
  log cost, and the central width tends to the original width.

Mogul'skii (1974), “Small deviations in the sample function space”, Theorem 4,
§5, repeating the fixed-window concatenation of Lemma 1(II),
DOI:10.1137/1119081. Only deterministic cuts and stationary increments are used.
-/

open _root_.Filter _root_.MeasureTheory Skorokhod _root_.Set
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

lemma eventually_uniform_endpoint_log_lower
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
    {s b : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (hb : b < ell * C) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc (-s) s,
      0 < P (fullSegmentCorridorReturnEvent X 0 (horizon n)
        ((-1 - z) * scale n) ((1 - z) * scale n)
        ((l - z) * scale n) ((u - z) * scale n)) ∧
      b < stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
        Real.log (P (fullSegmentCorridorReturnEvent X 0 (horizon n)
          ((-1 - z) * scale n) ((1 - z) * scale n)
          ((l - z) * scale n) ((u - z) * scale n))).toReal := by
  have hcont : ContinuousAt (fun η : ℝ => ell * C / (1 - η) ^ α) 0 := by
    fun_prop (disch := norm_num)
  have hlim : Tendsto (fun η : ℝ => ell * C / (1 - η) ^ α) (nhds 0) (nhds (ell * C)) := by
    simpa using hcont.tendsto
  have he : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η < 1 / 8 ∧ η < (1 - s) / 4 ∧
      η < (u - l) / 4 ∧ b < ell * C / (1 - η) ^ α := by
    have he0 : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
    filter_upwards [he0,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 8)).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (by linarith : (0 : ℝ) < (1 - s) / 4)).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (by linarith : (0 : ℝ) < (u - l) / 4)).filter_mono nhdsWithin_le_nhds,
      (hlim.eventually (Ioi_mem_nhds hb)).filter_mono nhdsWithin_le_nhds] with η h0 h1 h2 h3 h4
    exact ⟨h0, h1, h2, h3, h4⟩
  obtain ⟨η, hη, hη8, hηs, hηgap, hηb⟩ := he.exists
  obtain ⟨_, _, _, time, htop, htime, _, htimePos, p, hp, _, hzero, hentrance⟩ :=
    h.exists_slow_uniformReturn_log_lower ν μ hν hY hDOA hcenter hinverse hscale hsmall hcdf
      (w := (s + 1) / 2) (δ := η / 4) (l := -η) (u := η)
      (innerLower := -η / 2) (innerUpper := η / 2)
      (by linarith) (by positivity) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  let residual (n : ℕ) := horizon n - (time n : ℝ≥0)
  have hfits := Asymptotics.eventually_nnreal_block_lt_horizon_of_positive_density
    (block := fun n => (time n : ℝ≥0)) hH htime hell
  have hres := Asymptotics.tendsto_nnreal_sub_div_nat_of_horizon_and_vanishingBlock
    (block := fun n => (time n : ℝ≥0)) hH htime hell
  let small (n : ℕ) := (1 - η) * scale n
  let a := (l + η) / (1 - η)
  let d := (u - η) / (1 - η)
  have hwidth : 0 < 1 - η := by linarith
  have hsTop : Tendsto small atTop atTop := hscale.const_mul_atTop hwidth
  have hsNorm : Tendsto (fun n => small n / normalization n) atTop (nhds 0) := by
    simpa only [small, mul_div_assoc, mul_zero] using hsmall.const_mul (1 - η)
  have ha : -1 < a := (lt_div_iff₀ hwidth).2 (by linarith)
  have had : a < d := (div_lt_div_iff_of_pos_right hwidth).2 (by linarith)
  have hd : d < 1 := (div_lt_iff₀ hwidth).2 (by linarith)
  obtain ⟨hq, hqRate⟩ := h.endpoint_logRate ν μ hν hY hDOA hcenter hinverse hsTop hsNorm hcdf
    hRange hres hell ha had hd
  have haScale (n : ℕ) : a * small n = (l + η) * scale n := by
    dsimp only [a, small]; field_simp [hwidth.ne']
  have hdScale (n : ℕ) : d * small n = (u - η) * scale n := by
    dsimp only [d, small]; field_simp [hwidth.ne']
  simp only [haScale, hdScale] at hq hqRate
  let q (n : ℕ) := P (fullSegmentCorridorReturnEvent X 0 (residual n)
    (-small n) (small n) ((l + η) * scale n) ((u - η) * scale n))
  let κ := stableScaleTime α (ν : Measure ℝ)
  let factor (n : ℕ) := κ (scale n) / (n : ℝ)
  let L (n : ℕ) := factor n * Real.log (p n).toReal +
    κ (scale n) / κ (small n) * (κ (small n) / (n : ℝ) * Real.log (q n).toReal)
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκ := stableScaleTime_isRegularlyVaryingAtTop hslow
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow
  have hratio : Tendsto (fun n => κ (scale n) / κ (small n)) atTop (nhds (((1 - η) ^ α)⁻¹)) := by
    simpa only [κ, small, Function.comp_def, inv_div] using
      (((hκ.ratio_tendsto hwidth).comp hscale).inv₀ (Real.rpow_pos_of_pos hwidth α).ne')
  have hL : Tendsto L atTop (nhds (ell * C / (1 - η) ^ α)) := by
    simpa only [L, factor, q, κ, zero_add, div_eq_mul_inv, mul_comm] using
      hzero.add (hratio.mul hqRate)
  filter_upwards [hp, hq, hentrance, htimePos, hfits, hL.eventually (Ioi_mem_nhds hηb),
    (hκtop.comp hscale).eventually_gt_atTop 0, (hκtop.comp hsTop).eventually_gt_atTop 0]
    with n hpn hqn hen htn hfn hLn hk hks z hz
  change 0 < κ (scale n) at hk
  change 0 < κ (small n) at hks
  have hEntry := hen z (by constructor <;> linarith [hz.1, hz.2])
  have hpTop : p n ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top _ _) hEntry
  have hglue := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_fullReturn_ge_return_mul_return (h := h.indepIncrements)
    (fun t => h.aemeasurable_eval t) h.ae_cadlag (time n : ℝ≥0) (residual n)
    (by exact_mod_cast htn) (tsub_pos_iff_lt.2 hfn)
    ((-1 - z) * scale n) ((1 - z) * scale n)
    ((-η - z) * scale n) ((η - z) * scale n)
    ((l + η) * scale n) ((u - η) * scale n)
  have hlo : (-1 - z) * scale n - (-η - z) * scale n = -small n := by dsimp [small]; ring
  have hhi : (1 - z) * scale n - (η - z) * scale n = small n := by dsimp [small]; ring
  have hloEnd : (-η - z) * scale n + (l + η) * scale n = (l - z) * scale n := by ring
  have hhiEnd : (η - z) * scale n + (u - η) * scale n = (u - z) * scale n := by ring
  rw [hlo, hhi, hloEnd, hhiEnd, show (time n : ℝ≥0) + residual n = horizon n from
    add_tsub_cancel_of_le hfn.le] at hglue
  rw [← BranchProc.ProbabilityTheory.HasIndepIncrements.measure_fullSegmentCorridorReturn_shift (hindep := h.indepIncrements)
    h.stationaryIncrements h.ae_cadlag (time n : ℝ≥0) (residual n)] at hglue
  have hbprob := (mul_le_mul_of_nonneg_right hEntry (show 0 ≤ q n from bot_le)).trans hglue
  have hprod : 0 < p n * q n := by positivity
  have ht := hprod.trans_le hbprob
  have hpR := ENNReal.toReal_pos hpn.ne' hpTop
  have hqR := ENNReal.toReal_pos hqn.ne' (measure_ne_top _ _)
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hbprob
  rw [ENNReal.toReal_mul] at hreal
  have hlog := Real.log_le_log (mul_pos hpR hqR) hreal
  rw [Real.log_mul hpR.ne' hqR.ne'] at hlog
  have hlogScale := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ factor n from div_nonneg hk.le (Nat.cast_nonneg _))
  have hcancel : κ (scale n) / κ (small n) *
      (κ (small n) / (n : ℝ) * Real.log (q n).toReal) = factor n * Real.log (q n).toReal := by
    dsimp only [factor]; field_simp [hks.ne']
  refine ⟨ht, hLn.trans_le ?_⟩
  dsimp only [L] at hLn ⊢
  rw [hcancel]
  nlinarith

end ProbabilityTheory.IsLevyProcess
