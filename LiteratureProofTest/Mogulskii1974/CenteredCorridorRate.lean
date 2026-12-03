/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Scale.SlowMultiplier
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Basic
public import BranchProc.Analysis.Asymptotics.Scale.Block.Length
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse

open BranchProc

/-!
# Recovered centered-corridor scaling and reference block rate

Recovered from root commit `c81bd2e0b0ba45ebcfe781bc5aac9c6a812614b5`.
The direct radius-scaling algebra and stable-reference (43)--(44) assembly
are preserved, rather than calling their generalized production replacements.
The reference is A. A. Mogul'skii, “Small deviations in the sample function
space”, Lemma 1(II) and Theorem 4, §5, reusing (43)--(44), pp. 762--763,
*Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765;
English translation, *Theory of Probability and Its Applications* 19(4)
(1975), 726--736, DOI:10.1137/1119081. This is the recovered formalization
route and its original deterministic scale inputs, not a claim that the
article prints these exact APIs. It does not replace the actual-process
probability comparison needed in (42).
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii
open scoped _root_.Topology

namespace LiteratureProofTest.Mogulskii1974.CenteredCorridorRate

section

variable {α : ℝ} {μ : Measure ℝ} {P : Measure (CadlagPath unitInterval ℝ)} {C : ℝ}
variable [IsProbabilityMeasure P]

/-- Rescaling the centered-corridor radius by a diverging spatial factor
converts its small-radius escape rate into a logarithmic rate in that factor.
For fixed `r > 0`, `c⁻ᵅ log P(I^{r/c}_{-r/c}) → C / r^α` as `c → ∞`. -/
theorem centered_corridor_scaling
    (h : HasStableCenteredCorridorEscapeRate α μ P C) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun c : ℝ => c⁻¹ ^ α *
      Real.log ((P (stableProcessCenteredCorridor (r / c))).toReal))
      atTop (𝓝 (C / r ^ α)) := by
  have hzero : Tendsto (fun c : ℝ => r / c) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
        Tendsto (fun c : ℝ => r * c⁻¹) atTop (𝓝 (r * 0)))
  have hpos : ∀ᶠ c : ℝ in atTop, 0 < r / c := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    exact div_pos hr hc
  have hwithin : Tendsto (fun c : ℝ => r / c) atTop
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩
  have hcomp := h.tendsto.comp hwithin
  have hquot : Tendsto (fun c : ℝ =>
      ((r / c) ^ α *
        Real.log ((P (stableProcessCenteredCorridor (r / c))).toReal)) /
          r ^ α) atTop (𝓝 (C / r ^ α)) := by
    simpa using hcomp.div_const (r ^ α)
  apply hquot.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  have hrc : (r / c) ^ α = r ^ α / c ^ α :=
    Real.div_rpow hr.le hc.le α
  have hcInv : (c⁻¹) ^ α = (c ^ α)⁻¹ := Real.inv_rpow hc.le α
  rw [hrc, hcInv]
  have hrpow : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have hcpow : c ^ α ≠ 0 := (Real.rpow_pos_of_pos hc α).ne'
  field_simp


end

/-- Combine Lemma 1(II)'s centered-corridor escape rate with the rounded
scale relation in Mogul'skii's Theorem 4, Section 5, equation (44). -/
theorem stable_reference_block_rate
    {α : ℝ} {ν μ : Measure ℝ} [IsFiniteMeasure ν]
    {normalization scale : ℕ → ℝ}
    (hscale : IsStableMogulskiiScale α ν normalization scale)
    (hslow : Asymptotics.IsSlowlyVaryingAtTop
      (stableSlowVariation α ν))
    (hα₀ : 0 < α) (hα_le_two : α ≤ 2)
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C : ℝ}
    (hEscape : HasStableCenteredCorridorEscapeRate α μ P C) :
    ∃ a : ℕ → ℝ, Monotone a ∧ Tendsto a atTop atTop ∧
      Tendsto (fun n => a n * (scale n / normalization n)) atTop (nhds 0) ∧
      Tendsto (fun n =>
        (stableScaleTime α ν (scale n) /
          (Asymptotics.floorBlockLength
            (fun n => stableScaleTime α ν (a n * scale n)) n : ℝ)) *
          Real.log ((P (stableProcessCenteredCorridor ((a n)⁻¹))).toReal))
        atTop (nhds C) := by
  obtain ⟨a, haMono, haTop, hsmall, hfloorRatio⟩ :=
    hscale.exists_tendsto_slowStableScaleTime_floor_scaleTime_ratio
      hslow hα₀ hα_le_two
  have hEscapeRate :=
    centered_corridor_scaling hEscape
      (r := 1) (by norm_num : (0 : ℝ) < 1)
  have hlog := hEscapeRate.comp haTop
  have hax : Tendsto (fun n => a n * scale n) atTop atTop :=
    haTop.atTop_mul_atTop₀ hscale.scale_tendsto_atTop
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hα₀ hα_le_two hslow
  have hargument : Tendsto
      (fun n => stableScaleTime α ν (a n * scale n)) atTop atTop :=
    hκtop.comp hax
  have hfloorTop := Asymptotics.tendsto_floorBlockLength_atTop hargument
  have hfloorPos : ∀ᶠ n : ℕ in atTop,
      0 < (Asymptotics.floorBlockLength
        (fun n => stableScaleTime α ν (a n * scale n)) n : ℝ) := by
    filter_upwards [hfloorTop.eventually_gt_atTop 0] with n hn
    exact_mod_cast hn
  have hκscale : Tendsto (fun n => stableScaleTime α ν (scale n))
      atTop atTop := hκtop.comp hscale.scale_tendsto_atTop
  have hκscalePos : ∀ᶠ n : ℕ in atTop,
      0 < stableScaleTime α ν (scale n) := hκscale.eventually_gt_atTop 0
  have haPos : ∀ᶠ n : ℕ in atTop, 0 < a n :=
    haTop.eventually_gt_atTop 0
  have haPowPos : ∀ᶠ n : ℕ in atTop, 0 < a n ^ α := by
    filter_upwards [haPos] with n han
    exact Real.rpow_pos_of_pos han α
  have hlog' : Tendsto (fun n =>
      (a n)⁻¹ ^ α *
        Real.log ((P (stableProcessCenteredCorridor ((a n)⁻¹))).toReal))
      atTop (nhds C) := by
    simpa [Function.comp_def, one_div] using hlog
  have hratioInv : Tendsto (fun n =>
      ((Asymptotics.floorBlockLength
        (fun n => stableScaleTime α ν (a n * scale n)) n : ℝ) /
          (a n ^ α * stableScaleTime α ν (scale n)))⁻¹)
      atTop (nhds 1) := by
    simpa using hfloorRatio.inv₀ (by norm_num)
  have hproduct := hratioInv.mul hlog'
  have heq : (fun n =>
      (stableScaleTime α ν (scale n) /
        (Asymptotics.floorBlockLength
          (fun n => stableScaleTime α ν (a n * scale n)) n : ℝ)) *
      Real.log ((P (stableProcessCenteredCorridor ((a n)⁻¹))).toReal)) =ᶠ[atTop]
      fun n =>
        ((Asymptotics.floorBlockLength
          (fun n => stableScaleTime α ν (a n * scale n)) n : ℝ) /
          (a n ^ α * stableScaleTime α ν (scale n)))⁻¹ *
          ((a n)⁻¹ ^ α *
            Real.log ((P (stableProcessCenteredCorridor ((a n)⁻¹))).toReal)) := by
    filter_upwards [hfloorPos, hκscalePos, haPos, haPowPos] with
      n hfloor hnκ hna hnaPow
    have hfloor' : 0 < (Asymptotics.floorBlockLength
        (fun n => stableScaleTime α ν (a n * scale n)) n : ℝ) := hfloor
    have hpowInv : (a n)⁻¹ ^ α = (a n ^ α)⁻¹ :=
      Real.inv_rpow hna.le α
    rw [hpowInv]
    field_simp [hfloor'.ne', hnκ.ne', hnaPow.ne']
  refine ⟨a, haMono, haTop, hsmall, ?_⟩
  simpa only [one_mul] using hproduct.congr' heq.symm


end LiteratureProofTest.Mogulskii1974.CenteredCorridorRate

#print axioms LiteratureProofTest.Mogulskii1974.CenteredCorridorRate.centered_corridor_scaling
#print axioms LiteratureProofTest.Mogulskii1974.CenteredCorridorRate.stable_reference_block_rate

end
