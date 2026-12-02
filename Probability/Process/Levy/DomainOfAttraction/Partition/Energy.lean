/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.Process.Levy.DomainOfAttraction.Partition.Return
import all Probability.Process.Levy.DomainOfAttraction.Partition.Lemmas.Lower
public import MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.Partition.LowerApproximation
public import MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.Partition.LowerEnergy

/-!
# Source-process partition lower bound with exact corridor energy

## Public declarations

- `IsLevyProcess.eventually_corridorLog_ge_energyRate`: the actual source
  horizon-n law has eventual positive strict corridor probability and normalized
  logarithm at least `C * 2 ^ α * (c.energy α).toReal - ε`.

The finite-cell product uses the source endpoint-window rate. Existing strict
core geometry and finite width approximation identify the cell sum with the
energy integral, including infinite-width cells. No additional moment or
boundary-nullity hypothesis is used. This is the lower half of Mogul'skii
(1974), Theorem 4, via the finite partition argument of Theorem 1, (15).
-/

@[expose] public section

open Filter MeasureTheory Skorokhod.PathClass.StepCorridor
open scoped Topology NNReal ENNReal

namespace ProbabilityTheory.IsLevyProcess

private theorem eventually_corridorLog_ge_targetPartitionRate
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
    (hstart : StartAdmissible upper lower)
    (hsep : TraceSeparated upper lower)
    (target : Fin ((StepBoundary.commonKnots upper lower).card - 1) → ℝ)
    (htarget : ∀ i, 0 < target i)
    (hwidth : ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      lower.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val) = ⊥ ∨
      upper.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val) = ⊤ ∨
      target i <
        (upper.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val)).toReal -
          (lower.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val)).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      0 < (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ)) ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower) ∧
      (∑ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
        C * commonPartitionCellLength upper lower i /
          ((target i / 2) ^ α)) - ε ≤
        stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
          (((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ)) ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower)).toReal) := by
  have hα := hY.increments.strictlyStable.isAlphaStable.alpha_pos
  obtain ⟨center, radius, innerLower, innerUpper, hcenter0, hradius0,
      hradiusNonneg, hradiusStep, hcores, hgeometry, htargetWidth⟩ :=
    exists_commonPartitionInnerGeometry_withWidth upper lower hstart hsep
      target htarget hwidth
  let targetRate : Fin ((StepBoundary.commonKnots upper lower).card - 1) → ℝ :=
    fun i => C * commonPartitionCellLength upper lower i / ((target i / 2) ^ α)
  let innerRate : Fin ((StepBoundary.commonKnots upper lower).card - 1) → ℝ :=
    fun i => C * commonPartitionCellLength upper lower i /
      (((innerUpper i - innerLower i) / 2) ^ α)
  have hrateMono : ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      targetRate i ≤ innerRate i := by
    intro i
    have htargetInner : target i / 2 < (innerUpper i - innerLower i) / 2 := by
      linarith [htargetWidth i]
    have htargetPos : 0 < target i / 2 := by
      exact div_pos (htarget i) (by norm_num)
    have hinnerPos : 0 < (innerUpper i - innerLower i) / 2 := by
      linarith
    have hpow : (target i / 2) ^ α ≤ ((innerUpper i - innerLower i) / 2) ^ α :=
      Real.rpow_le_rpow htargetPos.le htargetInner.le hα.le
    have htargetPowPos : 0 < (target i / 2) ^ α :=
      Real.rpow_pos_of_pos htargetPos α
    have hinnerPowPos : 0 < ((innerUpper i - innerLower i) / 2) ^ α :=
      Real.rpow_pos_of_pos hinnerPos α
    have hnum : C * commonPartitionCellLength upper lower i < 0 :=
      mul_neg_of_neg_of_pos hRange.negative
        (commonPartitionCellLength_pos upper lower i)
    apply (div_le_div_iff₀ htargetPowPos hinnerPowPos).2
    exact mul_le_mul_of_nonpos_left hpow hnum.le
  have hsumMono : (∑ i, targetRate i) ≤ ∑ i, innerRate i :=
    Finset.sum_le_sum (fun i hi => hrateMono i)
  have hfixed := h.eventually_corridorLog_ge_fixedInnerRate ν μ hν hY hDOA hcenter
    hinverse hscale hsmall hcdf hRange upper lower center radius innerLower innerUpper
    hcenter0 hradius0 hcores hradiusNonneg hradiusStep hgeometry
    (ε := ε / 2) (by linarith)
  have hmono : ∀ n : ℕ,
      0 < (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ)) ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower) ∧
      (∑ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
        C * commonPartitionCellLength upper lower i /
          (((innerUpper i - innerLower i) / 2) ^ α)) - ε / 2 ≤
          stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
            (((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ)) ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower)).toReal) →
      0 < (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ)) ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower) ∧
        (∑ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
          C * commonPartitionCellLength upper lower i /
            ((target i / 2) ^ α)) - ε ≤
          stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
            (((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ)) ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower)).toReal) := by
    intro n ⟨hpositive, hscale⟩
    exact ⟨hpositive, by linarith [hsumMono]⟩
  exact Filter.Eventually.mono hfixed hmono


/-- The actual source finite-partition lower bound, with its exact energy integral. -/
theorem eventually_corridorLog_ge_energyRate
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
    (c : ContinuousAdmissibleStepCorridor)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      0 < (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ)) ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet c.upper c.lower) ∧
      C * 2 ^ α * (c.energy α).toReal - ε ≤
        stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
          (((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ)) ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet c.upper c.lower)).toReal) := by
  have hstart := hasContinuousAdmissiblePath_implies_startAdmissible
    c.hasContinuousAdmissiblePath
  have hsep := hasContinuousAdmissiblePath_implies_traceSeparated
    c.hasContinuousAdmissiblePath
  have hα := hY.increments.strictlyStable.isAlphaStable.alpha_pos
  let rate := fun n : ℕ =>
    ∑ i : Fin ((StepBoundary.commonKnots c.upper c.lower).card - 1),
      C * commonPartitionCellLength c.upper c.lower i /
        ((commonPartitionApproxWidth c.upper c.lower n i / 2) ^ α)
  let limit := C * 2 ^ α * (c.energy α).toReal
  have hrate := c.tendsto_commonPartitionApproxRate C α hsep hα
  have hnear : ∀ᶠ n : ℕ in atTop, dist (rate n) limit < ε / 2 := by
    exact hrate.eventually (Metric.ball_mem_nhds limit (by linarith))
  obtain ⟨n, hn⟩ := hnear.exists
  have hrateLower : limit - ε / 2 < rate n := by
    have habs : |rate n - limit| < ε / 2 := by
      simpa [Real.dist_eq] using hn
    rcases abs_lt.mp habs with ⟨hlo, hhi⟩
    linarith
  let target : Fin ((StepBoundary.commonKnots c.upper c.lower).card - 1) → ℝ :=
    fun i => commonPartitionApproxWidth c.upper c.lower n i
  have htarget : ∀ i, 0 < target i := by
    intro i
    exact commonPartitionApproxWidth_pos c.upper c.lower hsep n i
  have hwidth : ∀ i : Fin ((StepBoundary.commonKnots c.upper c.lower).card - 1),
      c.lower.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val) = ⊥ ∨
      c.upper.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val) = ⊤ ∨
      target i <
        (c.upper.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val)).toReal -
          (c.lower.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val)).toReal := by
    intro i
    exact commonPartitionApproxWidth_lt_traceWidth c.upper c.lower hsep n i
  have htargetLower := h.eventually_corridorLog_ge_targetPartitionRate ν μ hν hY hDOA
    hcenter hinverse hscale hsmall hcdf hRange c.upper c.lower hstart hsep target
    htarget hwidth (ε := ε / 2) (by linarith)
  have hrateLower' : limit - ε / 2 <
      ∑ i : Fin ((StepBoundary.commonKnots c.upper c.lower).card - 1),
        C * commonPartitionCellLength c.upper c.lower i /
          ((target i / 2) ^ α) := by
    simpa [rate, target, limit] using hrateLower
  filter_upwards [htargetLower] with n hresult
  have hscale' :
      (∑ i : Fin ((StepBoundary.commonKnots c.upper c.lower).card - 1),
        C * commonPartitionCellLength c.upper c.lower i /
          ((target i / 2) ^ α)) - ε / 2 ≤
        stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
          (((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ)) ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet c.upper c.lower)).toReal) := by
    simpa [target] using hresult.2
  exact ⟨hresult.1, by linarith⟩


end ProbabilityTheory.IsLevyProcess
