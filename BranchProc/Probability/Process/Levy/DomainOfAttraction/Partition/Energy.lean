/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Partition.Return
import all BranchProc.Probability.Process.Levy.DomainOfAttraction.Partition.Lemmas.Lower
import all BranchProc.Probability.Process.Levy.DomainOfAttraction.Partition.Lemmas.UpperCell
public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.Partition.UpperEnergy
public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.Partition.LowerApproximation
public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.Partition.LowerEnergy

namespace BranchProc

/-!
# Source-process finite-partition rate with exact corridor energy

## Public declarations

- `IsLevyProcess.eventually_corridorLog_ge_energyRate`: the actual source
  horizon-n law has eventual positive strict corridor probability and normalized
  logarithm at least `C * 2 ^ α * (c.energy α).toReal - ε`.

- `IsLevyProcess.eventually_corridorLog_le_energyRate`: the matching actual
  source upper bound, from independent closed cell ranges and complete slow
  range blocks, with arbitrary positive margins removed afterwards.
- `IsLevyProcess.tendsto_corridorLog_eq_energyRate`: eventual positivity and
  convergence to `C * 2 ^ α * (c.energy α).toReal` for every continuous-
  admissible step corridor, including infinite-width cells.

The source endpoint-window product supplies the lower bound. The upper bound
uses only finite-width half-open cells, closes their deterministic endpoints
using the existing no-jump theorem, and reuses the same slow range-block
upper sequence. The finite sum equals the already-defined energy integral.
No additional moment, boundary-nullity or scale premise is introduced.
This is the finite partition part of A. A. Mogul'skii, “Small deviations in
the sample function space”, Theorem 4, §5, using the proof of Theorem 1, (15)
and Lemma 3 (31), DOI:10.1137/1119081. General M-class approximation remains
separate; the full Theorem 4 is not claimed here.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.BranchProc.ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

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


/-- Complete independent range blocks give the finite-partition energy upper
bound for the actual source law, without a boundary-nullity hypothesis. -/
theorem eventually_corridorLog_le_energyRate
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
    (c : ContinuousAdmissibleStepCorridor) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
        ((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
          ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet c.upper c.lower)).toReal ≤
            C * 2 ^ α * (c.energy α).toReal + ε := by
  classical
  have hsep := hasContinuousAdmissiblePath_implies_traceSeparated c.hasContinuousAdmissiblePath
  let I := Fin ((StepBoundary.commonKnots c.upper c.lower).card - 1)
  let cells : Finset I := Finset.univ.filter (fun i =>
    c.upper.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val) ≠ ⊤ ∧
    c.lower.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val) ≠ ⊥)
  let lo (i : I) := (c.lower.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val)).toReal
  let hi (i : I) := (c.upper.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val)).toReal
  have htraces (i : I) (hiMem : i ∈ cells) :
      c.lower.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val) = (lo i : EReal) ∧
      c.upper.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val) = (hi i : EReal) := by
    have hm := (Finset.mem_filter.mp hiMem).2
    have ht := rightTrace_lt_of_traceSeparated c.upper c.lower hsep
      (StepBoundary.commonPartitionGrid c.upper c.lower i.val)
    have hLtop : c.lower.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val) ≠ ⊤ := by
      intro he; rw [he] at ht; exact (not_lt_of_ge le_top) ht
    have hUbot : c.upper.rightTrace (StepBoundary.commonPartitionGrid c.upper c.lower i.val) ≠ ⊥ := by
      intro he; rw [he] at ht; exact (not_lt_of_ge bot_le) ht
    exact ⟨(EReal.coe_toReal hLtop hm.2).symm, (EReal.coe_toReal hm.1 hUbot).symm⟩
  have hwidth (i : I) (hiMem : i ∈ cells) : lo i < hi i := by
    have ht := rightTrace_lt_of_traceSeparated c.upper c.lower hsep
      (StepBoundary.commonPartitionGrid c.upper c.lower i.val)
    rw [(htraces i hiMem).1, (htraces i hiMem).2] at ht
    exact EReal.coe_lt_coe_iff.mp ht
  let width (i : I) := if i ∈ cells then hi i - lo i else 1
  have hw (i : I) : 0 < width i := by
    dsimp only [width]
    split_ifs with hiMem
    · exact sub_pos.mpr (hwidth i hiMem)
    · norm_num
  let rate (δ : ℝ) := ∑ i ∈ cells, C * commonPartitionCellLength c.upper c.lower i /
    ((width i + δ * width i) / 2) ^ α
  let target := C * 2 ^ α * (c.energy α).toReal
  have hrate0 : rate 0 = target := by
    have he := c.energy_toReal_eq_finiteCellRate α hsep
    change (c.energy α).toReal = ∑ i ∈ cells,
      commonPartitionCellLength c.upper c.lower i / (hi i - lo i) ^ α at he
    dsimp only [rate, target]
    rw [he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hiMem
    simp only [zero_mul, add_zero, width, ite_eq_left hiMem]
    rw [Real.div_rpow (sub_pos.mpr (hwidth i hiMem)).le (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hrate : Tendsto rate (nhds (0 : ℝ)) (nhds target) := by
    rw [← hrate0]
    apply tendsto_finsetSum cells
    intro i hiMem
    have hl : Tendsto (fun δ : ℝ => (width i + δ * width i) / 2)
        (nhds 0) (nhds (width i / 2)) := by
      have hh : ContinuousAt (fun δ : ℝ => (width i + δ * width i) / 2) 0 := by fun_prop
      simpa only [zero_mul, add_zero] using hh.tendsto
    have hp := (Real.continuousAt_rpow_const (width i / 2) α
      (Or.inl (div_pos (hw i) (by norm_num)).ne')).tendsto.comp hl
    have hnum : Tendsto (fun _ : ℝ => C * commonPartitionCellLength c.upper c.lower i)
        (nhds 0) (nhds (C * commonPartitionCellLength c.upper c.lower i)) := tendsto_const_nhds
    have hq := hnum.div hp
      (Real.rpow_pos_of_pos (div_pos (hw i) (by norm_num)) α).ne'
    simp only [zero_mul, add_zero]
    apply hq.congr'
    filter_upwards [] with δ
    rfl
  have hnear : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), rate δ < target + ε / 2 :=
    (hrate.eventually (Iio_mem_nhds
      (show target < target + ε / 2 by linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδrate, hδ⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hδpos : 0 < δ := hδ
  choose U hU hbound using fun i : I => h.exists_cellRange_log_upper ν μ hν hY hDOA
    hcenter hinverse hscale hsmall hcdf hRange c.upper c.lower i (width i)
      (δ * width i) (hw i) (mul_pos hδpos (hw i))
  have hsum : Tendsto (fun n => ∑ i ∈ cells, U i n) atTop (nhds (rate δ)) :=
    tendsto_finsetSum cells (fun i _ => hU i)
  have hlow := h.eventually_corridorLog_ge_energyRate ν μ hν hY hDOA hcenter
    hinverse hscale hsmall hcdf hRange c (ε := 1) (by norm_num)
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκtop := (stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow).comp hscale
  filter_upwards [hlow, eventually_all.2 hbound, hscale.eventually_gt_atTop 0,
    hκtop.eventually_gt_atTop 0,
    hsum.eventually (Iio_mem_nhds (show rate δ < rate δ + ε / 2 by linarith))]
    with n hn hb hx hk hs
  let Q := (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
  let G := (Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet c.upper c.lower
  let E (i : I) := commonPartitionCellRangeEvent
    (X := fun t (f : CadlagPath unitInterval ℝ) => f t) c.upper c.lower i (width i * scale n)
  have hindep :=
    ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability.HasIndepIncrements.iIndepFun_commonStepBoundaryInteriorCells
    (h.unitIntervalPathLaw_indepIncrements (n : ℝ≥0))
    (fun t => (Skorokhod.measurable_apply t).aemeasurable) c.upper c.lower
  have hprod : Q G ≤ ∏ i ∈ cells, Q (E i) := by
    calc
      Q G ≤ Q (⋂ i ∈ cells, E i) := by
        apply measure_mono
        intro f hf
        simp only [Set.mem_iInter]
        intro i hiMem
        have hh := scalePath_preimage_corridorSet_subset_commonPartitionCellRangeEvent
          (inv_pos.mpr hx) c.upper c.lower i (htraces i hiMem).1 (htraces i hiMem).2
          (hwidth i hiMem) hf
        simpa only [E, width, ite_eq_left hiMem, div_inv_eq_mul] using hh
      _ = _ := measure_biInter_commonPartitionCellRangeEvent_eq_prod hindep cells _
  have hG : 0 < Q G := hn.1
  have hlog := measure_log_toReal_le_sum_log_toReal_of_le_finsetProduct
    Q cells G E hprod (ENNReal.toReal_pos hG.ne' (measure_ne_top _ _))
  have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hk.le (Nat.cast_nonneg n))
  rw [Finset.mul_sum] at hmul
  have hsumle : (∑ i ∈ cells,
      stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log (Q (E i)).toReal) ≤
      ∑ i ∈ cells, U i n := by
    apply Finset.sum_le_sum
    intro i hiMem
    have hprodPos : 0 < ∏ i ∈ cells, Q (E i) := hG.trans_le hprod
    have hEi : 0 < Q (E i) := pos_iff_ne_zero.2
      ((Finset.prod_ne_zero_iff.mp hprodPos.ne') i hiMem)
    exact hb i hEi
  exact hmul.trans (hsumle.trans (by linarith))

/-- Exact actual-source finite-partition corridor rate. The positivity clause
keeps the real logarithm on positive probabilities; infinite-width cells have
zero energy. This is the finite step-corridor case, not the general M class. -/
theorem tendsto_corridorLog_eq_energyRate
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
    (c : ContinuousAdmissibleStepCorridor) :
    (∀ᶠ n : ℕ in atTop,
      0 < (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
        ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet c.upper c.lower)) ∧
    Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
      ((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
        ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet c.upper c.lower)).toReal)
      atTop (nhds (C * 2 ^ α * (c.energy α).toReal)) := by
  have hlower := h.eventually_corridorLog_ge_energyRate ν μ hν hY hDOA hcenter
    hinverse hscale hsmall hcdf hRange c (ε := 1) (by norm_num)
  refine ⟨hlower.mono (fun _ hn => hn.1), tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro y hy
    have hb := h.eventually_corridorLog_ge_energyRate ν μ hν hY hDOA hcenter
      hinverse hscale hsmall hcdf hRange c
      (ε := (C * 2 ^ α * (c.energy α).toReal - y) / 2) (by linarith)
    filter_upwards [hb] with n hn
    linarith [hn.2]
  · intro y hy
    have hb := h.eventually_corridorLog_le_energyRate ν μ hν hY hDOA hcenter
      hinverse hscale hsmall hcdf hRange c
      (ε := (y - C * 2 ^ α * (c.energy α).toReal) / 2) (by linarith)
    filter_upwards [hb] with n hn
    linarith

end ProbabilityTheory.IsLevyProcess
