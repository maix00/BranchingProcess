/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.MeasureTheory.FiniteProduct
public import BranchProc.Probability.Process.Stable.SmallDeviation.PathClass.StepCorridor.Partition.Lower.Kernel
public import BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Partition.Lower

import all BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Partition.Lemmas.CoreShrink
import all BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Partition.Lemmas.ReturnBounds

namespace BranchProc

/-!
# Logarithmic lower rate for a fixed inner partition corridor

## Public declarations

- For fixed inner widths $w_i$ and contracted endpoint radii $r_i$, the
  eventual lower rate is
  $\sum_i C\ell_i/((w_i-2r_i)/2)^\alpha-\varepsilon
    \le s^{-\alpha}\log\mathbb P(s^{-1}X\in G)$.
- Contracting endpoint-core radii to zero gives convergence of the finite
  inner-partition rate to its uncontracted value.

The endpoint-return kernels have separate stable escape rates. This file
adds those rates over a finite partition and transfers the sum to the whole
corridor using the product lower bound. The result is for a fixed finite
inner corridor; approximating infinite or boundary-valued cells is a separate
geometric limit and is intentionally not hidden in this theorem.
-/

open _root_.Filter _root_.MeasureTheory
open scoped _root_.NNReal _root_.Topology

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor

/-- For a fixed finite inner corridor on every partition cell, the scaled
logarithmic probability of the whole step corridor is eventually bounded
below by the sum of the individual stable cell rates. -/
theorem HasStableProcessEscapeRate.eventually_scaledCorridorLog_ge_innerPartitionRate
    {α C : ℝ} {μ : Measure ℝ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate α μ P C)
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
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
    (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ scale : ℝ in atTop,
      0 < P ((Skorokhod.scalePath scale) ⁻¹' corridorSet upper lower) ∧
      (∑ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
        C * commonPartitionCellLength upper lower i /
          ((((innerUpper i - innerLower i) -
            2 * radius (commonPartitionCellLeftKnotIndex upper lower i)) / 2) ^ α)) - ε ≤
        scale⁻¹ ^ α * Real.log
          ((P ((Skorokhod.scalePath scale) ⁻¹' corridorSet upper lower)).toReal) := by
  let localEvent : ℝ → Fin ((StepBoundary.commonKnots upper lower).card - 1) →
      Set (CadlagPath unitInterval ℝ) := fun scale i =>
    commonPartitionCellCoreReturnEvent (α := α) scale upper lower center radius
      innerLower innerUpper i
  let localRate : Fin ((StepBoundary.commonKnots upper lower).card - 1) → ℝ :=
    fun i => C * commonPartitionCellLength upper lower i /
      ((((innerUpper i - innerLower i) -
        2 * radius (commonPartitionCellLeftKnotIndex upper lower i)) / 2) ^ α)
  have hcellRate (i : Fin ((StepBoundary.commonKnots upper lower).card - 1)) :
      Tendsto (fun scale : ℝ => scale⁻¹ ^ α * Real.log
        ((P (localEvent scale i)).toReal)) atTop (𝓝 (localRate i)) := by
    let i₀ := commonPartitionCellLeftKnotIndex upper lower i
    let i₁ := commonPartitionCellRightKnotIndex upper lower i
    let lo := innerLower i + radius i₀ - center i₀
    let hi := innerUpper i - radius i₀ - center i₀
    let band := (radius i₁ - radius i₀) / 2
    let coreLo := center i₁ - center i₀ - band
    let coreHi := center i₁ - center i₀ + band
    have hbounds := commonPartitionCellCoreReturnBounds upper lower center radius
      innerLower innerUpper i (hgeometry i) (hradiusStep i)
    have hlo : lo < 0 := by simpa [lo, i₀] using hbounds.1
    have hhi : 0 < hi := by simpa [hi, i₀] using hbounds.2.1
    have hcoreLo : lo < coreLo := by
      simpa [lo, coreLo, band, i₀, i₁] using hbounds.2.2.1
    have hcore : coreLo < coreHi := by
      simpa [coreLo, coreHi, band, i₀, i₁] using hbounds.2.2.2.1
    have hcoreHi : coreHi ≤ hi := by
      have hstrict : coreHi < hi := by
        simpa [hi, coreHi, band, i₀, i₁] using hbounds.2.2.2.2
      exact hstrict.le
    have hrate :=
      ProbabilityTheory.HasStableProcessEscapeRate.tendsto_inv_rpow_mul_log_scaledNormalizedCellIocReturnEvent_of_cell
        hEscape hX hcdf upper lower i hlo hhi hcoreLo hcore hcoreHi hα
    have hwidth : (hi - lo) / 2 =
        ((innerUpper i - innerLower i - 2 * radius i₀) / 2) := by
      dsimp [lo, hi]
      ring_nf
    rw [hwidth] at hrate
    simpa [localEvent, commonPartitionCellCoreReturnEvent, lo, hi, coreLo,
      coreHi, band, i₀, i₁, localRate] using hrate
  have hlocalRateNeg (i : Fin ((StepBoundary.commonKnots upper lower).card - 1)) :
      localRate i < 0 := by
    let i₀ := commonPartitionCellLeftKnotIndex upper lower i
    let i₁ := commonPartitionCellRightKnotIndex upper lower i
    let lo := innerLower i + radius i₀ - center i₀
    let hi := innerUpper i - radius i₀ - center i₀
    let band := (radius i₁ - radius i₀) / 2
    let coreLo := center i₁ - center i₀ - band
    let coreHi := center i₁ - center i₀ + band
    have hgeom := commonPartitionCellCoreReturnBounds upper lower center radius
      innerLower innerUpper i (hgeometry i) (hradiusStep i)
    have hlocalWidth : 0 < (hi - lo) / 2 := by
      have hloCore : lo < coreLo := by
        simpa [lo, coreLo, band, i₀, i₁] using hgeom.2.2.1
      have hcore : coreLo < coreHi := by
        simpa [coreLo, coreHi, band, i₀, i₁] using hgeom.2.2.2.1
      have hcoreHi : coreHi < hi := by
        simpa [hi, coreHi, band, i₀, i₁] using hgeom.2.2.2.2
      have hlohi : lo < hi := hloCore.trans (hcore.trans hcoreHi)
      linarith
    have hwidth : 0 <
        ((innerUpper i - innerLower i - 2 * radius i₀) / 2) := by
      have hwidthEq : (hi - lo) / 2 =
          ((innerUpper i - innerLower i - 2 * radius i₀) / 2) := by
        dsimp [lo, hi]
        ring_nf
      rw [← hwidthEq]
      exact hlocalWidth
    have hdenom : 0 <
        ((innerUpper i - innerLower i - 2 * radius i₀) / 2) ^ α :=
      Real.rpow_pos_of_pos hwidth α
    have hlength : 0 < commonPartitionCellLength upper lower i :=
      commonPartitionCellLength_pos upper lower i
    dsimp [localRate]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos hEscape.negative hlength) hdenom
  have hfactorPositive : ∀ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
      ∀ᶠ scale : ℝ in atTop, 0 < P (localEvent scale i) := by
    intro i
    have hnegative : ∀ᶠ scale : ℝ in atTop,
        scale⁻¹ ^ α * Real.log ((P (localEvent scale i)).toReal) < 0 :=
      (hcellRate i).eventually
        (Iio_mem_nhds (hlocalRateNeg i))
    filter_upwards [hnegative, eventually_gt_atTop (0 : ℝ)] with scale hneg hscale
    have hcoef : 0 < scale⁻¹ ^ α :=
      Real.rpow_pos_of_pos (inv_pos.mpr hscale) α
    have hlog : Real.log ((P (localEvent scale i)).toReal) < 0 := by
      by_contra hnot
      have hnonneg : 0 ≤ Real.log ((P (localEvent scale i)).toReal) :=
        le_of_not_gt hnot
      have hmul : 0 ≤ scale⁻¹ ^ α *
          Real.log ((P (localEvent scale i)).toReal) :=
        mul_nonneg hcoef.le hnonneg
      linarith
    have htoReal : 0 < (P (localEvent scale i)).toReal := by
      by_contra hnot
      have hzero : (P (localEvent scale i)).toReal = 0 :=
        le_antisymm (le_of_not_gt hnot) ENNReal.toReal_nonneg
      rw [hzero, Real.log_zero] at hlog
      exact (lt_irrefl 0) hlog
    exact (ENNReal.toReal_pos_iff.mp htoReal).1
  have hbase : HasStableClockIncrements α μ unitInterval.clock cadlagPathProcess P :=
    hEscape.isStableClockProcessLaw
  have hproduct : ∀ᶠ scale : ℝ in atTop,
      ∏ i, P (localEvent scale i) ≤ P ((Skorokhod.scalePath scale) ⁻¹' corridorSet upper lower) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale hs
    exact BranchProc.ProbabilityTheory.HasIndepIncrements.measure_scalePath_preimage_corridorSet_ge_coreReturnProduct (hP := hbase.indepIncrements)
      (α := α) hEscape.isStableClockProcessLaw.ae_start_eq_zero upper lower center radius
      innerLower innerUpper hcenter0 hradius0 hs hcores hradiusStep hgeometry
  exact eventually_mul_log_measure_ge_sum_of_product_le (fun _ : ℝ => P)
    (fun scale => scale⁻¹ ^ α) (fun scale => (Skorokhod.scalePath scale) ⁻¹' corridorSet upper lower)
    localEvent localRate
    ((eventually_gt_atTop (0 : ℝ)).mono fun scale hs => (Real.rpow_pos_of_pos (inv_pos.2 hs) α).le)
    hfactorPositive hproduct hcellRate hε

/-- Letting the endpoint cores shrink removes their width loss from the
finite-partition lower bound. The finite inner corridor is fixed throughout;
only after this theorem does one need to approximate its boundaries. -/
theorem HasStableProcessEscapeRate.eventually_scaledCorridorLog_ge_fixedInnerRate
    {α C : ℝ} {μ : Measure ℝ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate α μ P C)
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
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
    (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ scale : ℝ in atTop,
      0 < P ((Skorokhod.scalePath scale) ⁻¹' corridorSet upper lower) ∧
      (∑ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
        C * commonPartitionCellLength upper lower i /
          (((innerUpper i - innerLower i) / 2) ^ α)) - ε ≤
        scale⁻¹ ^ α * Real.log
          ((P ((Skorokhod.scalePath scale) ⁻¹' corridorSet upper lower)).toReal) := by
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
  have hsmall : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), θ < 1 := by
    have hid : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact hid.eventually (Iio_mem_nhds one_pos)
  obtain ⟨θ, hθconditions⟩ := ((hclose.and hpositive).and hsmall).exists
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
    HasStableProcessEscapeRate.eventually_scaledCorridorLog_ge_innerPartitionRate
      hEscape hX hcdf upper lower center radius' innerLower innerUpper
      hcenter0 hradius0' hshrink.2.1 hshrink.1 hshrink.2.2 hα (ε := ε / 2)
      (by linarith)
  have hrateCompare : rateZero - ε ≤ rateAt θ - ε / 2 := by
    dsimp [rateAt, rateZero]
    linarith
  filter_upwards [hfixed] with scale hresult
  have hscale : rateAt θ - ε / 2 ≤
      scale⁻¹ ^ α * Real.log
        ((P ((Skorokhod.scalePath scale) ⁻¹' corridorSet upper lower)).toReal) := by
    have hscale0 :
        (∑ i : Fin ((StepBoundary.commonKnots upper lower).card - 1),
          C * commonPartitionCellLength upper lower i /
            (((innerUpper i - innerLower i -
              2 * θ * radius (commonPartitionCellLeftKnotIndex upper lower i)) / 2) ^ α)) -
            ε / 2 ≤
          scale⁻¹ ^ α * Real.log
            ((P ((Skorokhod.scalePath scale) ⁻¹' corridorSet upper lower)).toReal) := by
      simpa [radius', mul_assoc] using hresult.2
    dsimp [rateAt]
    exact hscale0
  exact ⟨hresult.1, hrateCompare.trans hscale⟩

end ProbabilityTheory

end
