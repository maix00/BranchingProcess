/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.EndpointComparison
import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.LogarithmicRate

namespace BranchProc

/-!
# Prescribed-horizon endpoint lower bounds

## Internal proof declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_endpoint_log_lower`: at real horizons
  `Tₙ/n→ℓ>0`, source terminal steering and the residual centered rate give
  a positive widened-window probability and a lower sequence with limit
  `ℓ*C/r^α`. Geometric margins are retained until the spatial squeeze.

A. A. Mogul'skii, “Small deviations in the sample function space”, Theorem 4,
§5, repeating the finite-window proof of Lemma 1(II), 1974, pp. 755--765,
DOI:10.1137/1119081. This is support for the endpoint rate, not another
steering construction or a stable-process substitute for the source law.
-/

open _root_.Filter _root_.MeasureTheory Skorokhod _root_.Set
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

lemma exists_endpoint_log_lower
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
    {w δ l u innerLower innerUpper : ℝ} (hw : 0 < w) (hδ : 0 < δ) (hwidth : w + δ ≤ 1)
    (hl : -w < innerLower) (hlu : innerLower < innerUpper) (hu : innerUpper ≤ w)
    (hterminalLower : l + δ ≤ innerLower) (hterminalUpper : innerUpper ≤ u - δ)
    {r ε : ℝ} (hr : 0 < r) (hrw : r < w) (hε : 0 < ε)
    {C ell : ℝ} (hRange : HasStableProcessEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)
    {horizon : ℕ → ℝ≥0}
    (hH : Tendsto (fun n => (horizon n : ℝ) / (n : ℝ)) atTop (nhds ell)) (hell : 0 < ell) :
    ∃ L : ℕ → ℝ, Tendsto L atTop (nhds (ell * C / r ^ α)) ∧
      ∀ᶠ n : ℕ in atTop,
        0 < P (fullSegmentCorridorReturnEvent X 0 (horizon n)
          (-(1 + ε) * scale n) ((1 + ε) * scale n)
          ((l - ε) * scale n) ((u + ε) * scale n)) ∧
        L n ≤ stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
          Real.log (P (fullSegmentCorridorReturnEvent X 0 (horizon n)
            (-(1 + ε) * scale n) ((1 + ε) * scale n)
            ((l - ε) * scale n) ((u + ε) * scale n))).toReal := by
  obtain ⟨time, htop, htime, hκsmall, p, hp, hpRate, N, hN, hcompare⟩ :=
    h.exists_slow_endpoint_comparison ν μ hν hY hDOA hcenter hinverse hscale hsmall hcdf
      hw hδ hwidth hl hlu hu hterminalLower hterminalUpper hr hrw hε
  let κ := stableScaleTime α (ν : Measure ℝ)
  let residual (n : ℕ) := horizon n - (time n : ℝ≥0)
  have hfits := Asymptotics.eventually_nnreal_block_lt_horizon_of_positive_density
    (block := fun n => (time n : ℝ≥0)) hH htime hell
  have hres := Asymptotics.tendsto_nnreal_sub_div_nat_of_horizon_and_vanishingBlock
    (block := fun n => (time n : ℝ≥0)) hH htime hell
  let small (n : ℕ) := r * scale n
  have hsTop : Tendsto small atTop atTop := hscale.const_mul_atTop hr
  have hsNorm : Tendsto (fun n => small n / normalization n) atTop (nhds 0) := by
    simpa only [small, mul_div_assoc, mul_zero] using hsmall.const_mul r
  obtain ⟨C', hC', hRange', hpositive, hrate⟩ :=
    BranchProc.ProbabilityTheory.HasIndepIncrements.corridor_logRate_of_stable_attraction (h := h.indepIncrements) h.stationaryIncrements
      h.ae_start_eq_zero (h.ae_cadlag.mono fun _ hh => hh.isRightContinuous)
      ν μ hν hY hDOA hcenter hinverse hsTop hsNorm hres hcdf
  have hCeq : C' = C := tendsto_nhds_unique hRange'.2.2.2.2 hRange.2.2.2.2
  subst C'
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκ := stableScaleTime_isRegularlyVaryingAtTop hslow
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow
  have hratio : Tendsto (fun n => κ (scale n) / κ (small n)) atTop (nhds ((r ^ α)⁻¹)) := by
    simpa only [Function.comp_def, inv_div, small] using
      (((hκ.ratio_tendsto hr).comp hscale).inv₀ (Real.rpow_pos_of_pos hr α).ne')
  let mid (n : ℕ) := P (fullSegmentCorridorEvent X 0 (residual n) (-small n) (small n))
  let target (n : ℕ) := P (fullSegmentCorridorReturnEvent X 0 (horizon n)
    (-(1 + ε) * scale n) ((1 + ε) * scale n) ((l - ε) * scale n) ((u + ε) * scale n))
  let factor (n : ℕ) := κ (scale n) / (n : ℝ)
  let L (n : ℕ) := factor n * Real.log (p n).toReal +
    κ (scale n) / κ (small n) * (κ (small n) / (n : ℝ) * Real.log (mid n).toReal) -
    factor n * Real.log (N : ℝ)
  refine ⟨L, ?_, ?_⟩
  · have hh := (hpRate.add (hratio.mul hrate)).sub (hκsmall.mul_const (Real.log (N : ℝ)))
    simpa only [L, factor, mid, κ, zero_add, zero_mul, sub_zero, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using hh
  · filter_upwards [hp, hpositive, hcompare, hfits, (hκtop.comp hscale).eventually_gt_atTop 0,
      (hκtop.comp hsTop).eventually_gt_atTop 0] with n hpn hmn hcn hn hk hks
    change 0 < κ (scale n) at hk
    change 0 < κ (small n) at hks
    have hb : p n * mid n ≤ (N : ℝ≥0∞) * target n := by
      simpa only [mid, small, neg_mul, residual, target] using hcn (horizon n) hn
    have hprod : 0 < p n * mid n := by positivity
    have ht : 0 < target n := by
      by_contra hh
      have hz : target n = 0 := le_antisymm (le_of_not_gt hh) bot_le
      rw [hz, mul_zero] at hb
      exact (not_le_of_gt hprod) hb
    have hprodTop : p n * mid n ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (measure_ne_top _ _)) hb
    have hpTop : p n ≠ ⊤ := by
      intro hh
      exact hprodTop (ENNReal.mul_eq_top.2 (Or.inr ⟨hh, hmn.ne'⟩))
    have hpR := ENNReal.toReal_pos hpn.ne' hpTop
    have hmR := ENNReal.toReal_pos hmn.ne' (measure_ne_top _ _)
    have htR := ENNReal.toReal_pos ht.ne' (measure_ne_top _ _)
    have hNR : 0 < (N : ℝ) := Nat.cast_pos.2 hN
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (measure_ne_top _ _)) hb
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    have hlog := Real.log_le_log (mul_pos hpR hmR) hreal
    rw [Real.log_mul hpR.ne' hmR.ne', Real.log_mul hNR.ne' htR.ne'] at hlog
    have hlogScale := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ factor n from div_nonneg hk.le (Nat.cast_nonneg _))
    have hcancel : κ (scale n) / κ (small n) *
        (κ (small n) / (n : ℝ) * Real.log (mid n).toReal) = factor n * Real.log (mid n).toReal := by
      dsimp only [factor]
      field_simp [hks.ne']
    refine ⟨ht, ?_⟩
    change L n ≤ factor n * Real.log (target n).toReal
    dsimp only [L]
    rw [hcancel]
    nlinarith

end ProbabilityTheory.IsLevyProcess
