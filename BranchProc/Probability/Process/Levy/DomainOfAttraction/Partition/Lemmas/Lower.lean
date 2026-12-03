/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.Process.Levy.DomainOfAttraction.Partition.Return
import BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Partition.Lower
import BranchProc.Probability.MeasureTheory.FiniteProduct
import BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Partition.LowerGeometry
import all BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Partition.Lemmas.ReturnBounds
import all BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Partition.Lemmas.CoreShrink

namespace BranchProc

/-!
# Actual-source lower rate on a fixed inner finite partition

## Internal proof declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.eventually_corridorLog_ge_fixedInnerRate`:
  under the scalar-attraction assumptions and explicit finite inner-cell/core
  geometry, the source canonical horizon-n corridor is eventually positive and
  its normalized log is at least `Σᵢ C*Δᵢ/((uᵢ-lᵢ)/2)^α - ε`.
  Incoming-core losses are removed by contracting the existing radii.

Mogul'skii (1974), “Small deviations in the sample function space”, Theorem 1,
(15), reused by Theorem 4, §5, DOI:10.1137/1119081. The cell laws are source
laws, not stable exact-scaling substitutes. The finite product and core
contraction are shared with the stable proof, not reimplemented here.
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

private lemma eventually_corridorLog_ge_coreRate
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
    (center radius : Fin (StepBoundary.commonKnots upper lower).card → ℝ)
    (innerLower innerUpper :
      Fin ((StepBoundary.commonKnots upper lower).card - 1) → ℝ)
    (hcenter0 : center ⟨0, by
      have hcard := Finset.card_pos.mpr
        (StepBoundary.commonKnots_nonempty upper lower)
      omega⟩ = 0)
    (hradius0 : radius ⟨0, by
      have hcard := Finset.card_pos.mpr
        (StepBoundary.commonKnots_nonempty upper lower)
      omega⟩ = 0)
    (hcores : ∀ j : Fin (StepBoundary.commonKnots upper lower).card,
      center j - radius j ∈ selValues upper lower
        (StepBoundary.commonPartitionGrid upper lower j.val) ∧
      center j + radius j ∈ selValues upper lower
        (StepBoundary.commonPartitionGrid upper lower j.val))
    (hradiusStep : ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      radius (commonPartitionCellLeftKnotIndex upper lower i) <
        radius (commonPartitionCellRightKnotIndex upper lower i))
    (hgeometry : ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      lower.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val) <
          innerLower i ∧
        innerLower i <
          center (commonPartitionCellLeftKnotIndex upper lower i) -
            radius (commonPartitionCellLeftKnotIndex upper lower i) ∧
        innerLower i <
          center (commonPartitionCellRightKnotIndex upper lower i) -
            radius (commonPartitionCellRightKnotIndex upper lower i) ∧
        center (commonPartitionCellLeftKnotIndex upper lower i) +
            radius (commonPartitionCellLeftKnotIndex upper lower i) <
          innerUpper i ∧
        center (commonPartitionCellRightKnotIndex upper lower i) +
            radius (commonPartitionCellRightKnotIndex upper lower i) <
          innerUpper i ∧
        innerUpper i <
          upper.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      0 < (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
        ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower) ∧
      (∑ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
        C * commonPartitionCellLength upper lower i /
          (((innerUpper i - innerLower i -
            2 * radius (commonPartitionCellLeftKnotIndex upper lower i)) / 2) ^ α)) - ε ≤
        stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
          (((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
            ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower)).toReal) := by
  let Q (n : ℕ) := (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
  let events (n : ℕ) (i : Fin ((StepBoundary.commonKnots upper lower).card - 1)) :=
    commonPartitionCellCoreReturnEvent (α := α) (scale n)⁻¹ upper lower center radius innerLower innerUpper i
  let R (i : Fin ((StepBoundary.commonKnots upper lower).card - 1)) :=
    C * commonPartitionCellLength upper lower i /
      (((innerUpper i - innerLower i -
        2 * radius (commonPartitionCellLeftKnotIndex upper lower i)) / 2) ^ α)
  have hcell (i : Fin ((StepBoundary.commonKnots upper lower).card - 1)) :
      (∀ᶠ n : ℕ in atTop, 0 < Q n (events n i)) ∧
      Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
        Real.log (Q n (events n i)).toReal) atTop (nhds (R i)) := by
    let i₀ := commonPartitionCellLeftKnotIndex upper lower i
    let i₁ := commonPartitionCellRightKnotIndex upper lower i
    let lo := innerLower i + radius i₀ - center i₀
    let hi := innerUpper i - radius i₀ - center i₀
    let a := center i₁ - center i₀ - (radius i₁ - radius i₀) / 2
    let b := center i₁ - center i₀ + (radius i₁ - radius i₀) / 2
    have hb := commonPartitionCellCoreReturnBounds upper lower center radius innerLower innerUpper i
      (hgeometry i) (hradiusStep i)
    change lo < 0 ∧ 0 < hi ∧ lo < a ∧ a < b ∧ b < hi at hb
    have hh := h.cellIocReturn_logRate_of_stable_attraction ν μ hν hY hDOA hcenter hinverse
      hscale hsmall hcdf hRange upper lower i lo hi a b hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
    have hw : (hi - lo) / 2 =
        (innerUpper i - innerLower i - 2 * radius i₀) / 2 := by dsimp [lo, hi]; ring
    rw [hw] at hh
    exact hh
  have hproduct : ∀ᶠ n : ℕ in atTop,
      ∏ i, Q n (events n i) ≤ Q n ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower) := by
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    exact BranchProc.ProbabilityTheory.HasIndepIncrements.measure_scalePath_preimage_corridorSet_ge_coreReturnProduct (hP := (h.unitIntervalPathLaw_indepIncrements (n : ℝ≥0)))
      (α := α) (h.unitIntervalPathLaw_ae_start_eq_zero (n : ℝ≥0)) upper lower center radius
      innerLower innerUpper hcenter0 hradius0 (inv_pos.2 hn) hcores hradiusStep hgeometry
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow
  exact eventually_mul_log_measure_ge_sum_of_product_le Q
    (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ))
    (fun n => (Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower) events R
    ((hκtop.comp hscale).eventually_gt_atTop 0 |>.mono fun n hn => div_nonneg hn.le (Nat.cast_nonneg _))
    (fun i => (hcell i).1) hproduct (fun i => (hcell i).2) hε

/-- Shrinking endpoint cores removes their finite-cell width loss. The source
measure varies with n; the original finite inner corridor remains fixed. -/
lemma eventually_corridorLog_ge_fixedInnerRate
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
    (center radius : Fin (StepBoundary.commonKnots upper lower).card → ℝ)
    (innerLower innerUpper :
      Fin ((StepBoundary.commonKnots upper lower).card - 1) → ℝ)
    (hcenter0 : center ⟨0, by
      have hcard := Finset.card_pos.mpr
        (StepBoundary.commonKnots_nonempty upper lower)
      omega⟩ = 0)
    (hradius0 : radius ⟨0, by
      have hcard := Finset.card_pos.mpr
        (StepBoundary.commonKnots_nonempty upper lower)
      omega⟩ = 0)
    (hcores : ∀ j : Fin (StepBoundary.commonKnots upper lower).card,
      center j - radius j ∈ selValues upper lower
        (StepBoundary.commonPartitionGrid upper lower j.val) ∧
      center j + radius j ∈ selValues upper lower
        (StepBoundary.commonPartitionGrid upper lower j.val))
    (hradiusNonneg : ∀ j : Fin (StepBoundary.commonKnots upper lower).card,
      0 ≤ radius j)
    (hradiusStep : ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      radius (commonPartitionCellLeftKnotIndex upper lower i) <
        radius (commonPartitionCellRightKnotIndex upper lower i))
    (hgeometry : ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      lower.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val) <
          innerLower i ∧
        innerLower i <
          center (commonPartitionCellLeftKnotIndex upper lower i) -
            radius (commonPartitionCellLeftKnotIndex upper lower i) ∧
        innerLower i <
          center (commonPartitionCellRightKnotIndex upper lower i) -
            radius (commonPartitionCellRightKnotIndex upper lower i) ∧
        center (commonPartitionCellLeftKnotIndex upper lower i) +
            radius (commonPartitionCellLeftKnotIndex upper lower i) <
          innerUpper i ∧
        center (commonPartitionCellRightKnotIndex upper lower i) +
            radius (commonPartitionCellRightKnotIndex upper lower i) <
          innerUpper i ∧
        innerUpper i <
          upper.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      0 < (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
        ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower) ∧
      (∑ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
        C * commonPartitionCellLength upper lower i /
          (((innerUpper i - innerLower i) / 2) ^ α)) - ε ≤
        stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
          (((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
            ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower)).toReal) := by
  let rateAt (θ : ℝ) :=
    ∑ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      C * commonPartitionCellLength upper lower i /
        (((innerUpper i - innerLower i -
          2 * θ * radius (commonPartitionCellLeftKnotIndex upper lower i)) / 2) ^ α)
  let rateZero :=
    ∑ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      C * commonPartitionCellLength upper lower i /
        (((innerUpper i - innerLower i) / 2) ^ α)
  have hrateTendsto : Tendsto rateAt (𝓝[>] (0 : ℝ)) (𝓝 rateZero) := by
    simpa [rateAt, rateZero] using
      tendsto_scaledCore_innerPartitionRate (α := α) (C := C) upper lower
        center radius innerLower innerUpper hradiusNonneg hgeometry
  have hclose : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), rateZero - ε / 2 < rateAt θ :=
    hrateTendsto.eventually (Ioi_mem_nhds (by linarith))
  have hpositive : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), 0 < θ := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    simpa using hθ
  have hThetaSmall : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), θ < 1 := by
    have hid : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact hid.eventually (Iio_mem_nhds one_pos)
  obtain ⟨θ, hθconditions⟩ := ((hclose.and hpositive).and hThetaSmall).exists
  rcases hθconditions with ⟨⟨hθclose, hθpos⟩, hθsmall⟩
  have hθle : θ ≤ 1 := hθsmall.le
  let radius' : Fin (StepBoundary.commonKnots upper lower).card → ℝ :=
    fun j => θ * radius j
  have hshrink := commonPartitionLowerGeometry_shrinkCore upper lower center radius
    innerLower innerUpper hcores hradiusNonneg hradiusStep hgeometry hθpos hθle
  have hradius0' : radius' ⟨0, by
      have hcard := Finset.card_pos.mpr
        (StepBoundary.commonKnots_nonempty upper lower)
      omega⟩ = 0 := by
    simp [radius', hradius0]
  have hfixed :=
    eventually_corridorLog_ge_coreRate h ν μ hν hY hDOA hcenter hinverse
      hscale hsmall hcdf hRange upper lower center radius' innerLower innerUpper
      hcenter0 hradius0' hshrink.2.1 hshrink.1 hshrink.2.2 (ε := ε / 2)
      (by linarith)
  have hrateCompare : rateZero - ε ≤ rateAt θ - ε / 2 := by
    dsimp [rateAt, rateZero]
    linarith
  filter_upwards [hfixed] with n hresult
  have hscale : rateAt θ - ε / 2 ≤
      stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
        (((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
          ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower)).toReal) := by
    have hscale0 :
        (∑ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
          C * commonPartitionCellLength upper lower i /
            (((innerUpper i - innerLower i -
              2 * θ * radius (commonPartitionCellLeftKnotIndex upper lower i)) / 2) ^ α)) -
            ε / 2 ≤
          stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
            (((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
              ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet upper lower)).toReal) := by
      simpa [radius', mul_assoc] using hresult.2
    dsimp [rateAt]
    exact hscale0
  exact ⟨hresult.1, hrateCompare.trans hscale⟩

end ProbabilityTheory.IsLevyProcess
