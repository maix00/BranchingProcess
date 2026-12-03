/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.Process.Levy.PathLaw.Partition.Range
import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.EndpointLogarithmicRate
import all BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.Lemmas.LogarithmicRate.Horizon

namespace BranchProc

/-!
# Upper sequences for actual source cell ranges

## Internal proof declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.exists_cellRange_log_upper`: a closed
  half-open cell of width w*xₙ has an upper log sequence with limit
  `C*Δᵢ/((w+δ)/2)^α`, for any fixed positive margin δ. The existing slow
  range-block upper sequence is reused at the physical cell duration.

Mogul'skii (1974), “Small deviations in the sample function space”, Theorem 4,
§5, via Lemma 3 (31), DOI:10.1137/1119081. No new moment, path-boundary
nullity, or convergence hypothesis is introduced.
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.BranchProc.ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

lemma exists_cellRange_log_upper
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
    {C : ℝ} (hRange : HasStableProcessEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)
    (upper lower : StepBoundary)
    (i : Fin ((StepBoundary.commonKnots upper lower).card - 1))
    (width margin : ℝ) (hw : 0 < width) (hm : 0 < margin) :
    ∃ U : ℕ → ℝ,
      Tendsto U atTop (nhds (C * commonPartitionCellLength upper lower i /
        ((width + margin) / 2) ^ α)) ∧
      ∀ᶠ n : ℕ in atTop,
        0 < (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
          (commonPartitionCellRangeEvent (X := fun t (f : CadlagPath unitInterval ℝ) => f t)
            upper lower i (width * scale n)) →
        stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
          ((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
            (commonPartitionCellRangeEvent (X := fun t (f : CadlagPath unitInterval ℝ) => f t)
              upper lower i (width * scale n))).toReal ≤ U n := by
  let D := commonPartitionCellLength upper lower i
  have hD : 0 < D := commonPartitionCellLength_pos upper lower i
  let duration (n : ℕ) := (n : ℝ≥0) * D.toNNReal
  have htime : Tendsto (fun n => (duration n : ℝ) / (n : ℝ)) atTop (nhds D) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [duration, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hD.le]
    field_simp [hnR]
  let r := (width + margin) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let small (n : ℕ) := r * scale n
  have hsTop := hscale.const_mul_atTop hr
  have hsNorm : Tendsto (fun n => small n / normalization n) atTop (nhds 0) := by
    simpa only [small, mul_div_assoc, mul_zero] using hsmall.const_mul r
  let κ := stableScaleTime α (ν : Measure ℝ)
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκ := stableScaleTime_isRegularlyVaryingAtTop hslow
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow
  have hKratio : Tendsto (fun n => κ (scale n) / κ (small n)) atTop (nhds ((r ^ α)⁻¹)) := by
    simpa only [κ, small, Function.comp_def, inv_div] using
      (((hκ.ratio_tendsto hr).comp hscale).inv₀ (Real.rpow_pos_of_pos hr α).ne')
  obtain ⟨C', _, hEscape, hR⟩ := hY.exists_jointCorridorEscapeRate hcdf
  have hCeq : C' = C := tendsto_nhds_unique hR.2.2.2.2 hRange.2.2.2.2
  subst C'
  obtain ⟨_, U, _, hU, hb⟩ := h.exists_inverseTime_horizon_log_bounds ν μ hν hY hDOA
    hcenter hinverse hsTop hsNorm hcdf hEscape hRange htime
    (ε := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨fun n => κ (scale n) / κ (small n) * U n, ?_, ?_⟩
  · simpa only [r, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hKratio.mul hU
  filter_upwards [hb, hscale.eventually_gt_atTop 0, (hκtop.comp hscale).eventually_gt_atTop 0,
    (hκtop.comp hsTop).eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)]
    with n hbn hx hk hks hn hp
  change 0 < κ (scale n) at hk
  change 0 < κ (small n) at hks
  have hdur : 0 < duration n := by
    dsimp only [duration]
    exact mul_pos (by exact_mod_cast hn) (Real.toNNReal_pos.mpr hD)
  have hP := h.unitIntervalPathLaw_measure_cellRange_le (n : ℝ≥0) upper lower i
    (width * scale n) (margin * scale n) (mul_pos hm hx)
  have hwidth : width * scale n + margin * scale n = 2 * small n := by dsimp [small, r]; ring
  rw [hwidth] at hP
  have hlog := Real.log_le_log (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))
    (ENNReal.toReal_mono (measure_ne_top _ _) hP)
  have hbase := hbn.2.2.2 hdur (hp.trans_le hP)
  have hmul := mul_le_mul_of_nonneg_left hbase (div_nonneg hk.le hks.le)
  have hle := mul_le_mul_of_nonneg_left hlog (div_nonneg hk.le (Nat.cast_nonneg n))
  apply hle.trans
  convert hmul using 1 <;> dsimp only [κ] at *
  field_simp [hks.ne']
  simp only [D, duration, small, mul_comm, mul_left_comm]

end ProbabilityTheory.IsLevyProcess
