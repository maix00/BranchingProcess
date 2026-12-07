/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Comparison
public import BranchProc.Probability.Distributions.Scaling
import BranchProc.Probability.Distributions.DomainOfAttraction.Normalization

/-!
# Stable attraction at a unit original-increment clock

## Public declarations

- `BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.exists_unitClock_attraction`:
  zero-centered attraction of ν to α-stable η, 0 < α ≤ 2, yields b > 0
  and a diverging original-clock normalizer A with κν(Aₙ)/n → 1. The new
  limiting law is the law of b^(1/α) Y, is strictly α-stable and has the same
  distribution-function value at zero. Also κν(Bₙ)/n → b for the original
  attraction witness B. No additional moment or centering condition is used.

The normalizer uses the existing first-threshold inverse, and the law change
uses the general attraction normalization theorem. Unlike the earlier
arbitrary-centering α < 2 rescaling, A is selected from the original clock
rather than prescribed to be an eventual constant multiple of B.
This supplies a coherent large-scale replacement for the conventions in
B. Mallein, N-Branching random walk with α-stable spine,
arXiv:1503.03762v2, (1.6)–(1.7), p.2. It asserts no equality with the
literal all-positive-root infimum or with the limiting law's own clock.
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Topology
@[expose] public section
namespace BranchProc.ProbabilityTheory

theorem IsInDomainOfAttractionAlong.exists_unitClock_attraction
    {ν η : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    {α : ℝ} {B : ℕ → ℝ}
    (h : IsInDomainOfAttractionAlong ν η B (fun _ => 0))
    (hη : IsAlphaStable α η) :
    ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => stableScaleTime α ν (B n)/(n : ℝ)) atTop (𝓝 b) ∧
      ∃ A : ℕ → ℝ, Tendsto A atTop atTop ∧
        Tendsto (fun n => stableScaleTime α ν (A n)/(n : ℝ)) atTop (𝓝 1) ∧
        IsInDomainOfAttractionAlong ν (η.map (fun x => b^(1/α)*x)) A (fun _ => 0) ∧
        IsStrictlyAlphaStable α (η.map (fun x => b^(1/α)*x)) ∧
        cdf (η.map (fun x => b^(1/α)*x)) 0 = cdf η 0 := by
  obtain ⟨b,hb,hbclock⟩ := h.exists_pos_tendsto_stableScaleTime_div_of_zeroCenter hη
  have hstrict := h.isStrictlyAlphaStable_of_zeroCenter hη
  have hs := h.isSlowlyVarying_stableSlowVariation_of_strictStable hstrict
  obtain ⟨A,hA,hunit,_⟩ := stableClock_exists_asymptotic_normalizer hη.alpha_pos hη.alpha_le_two hs
  have hblock : Tendsto (fun n : ℕ => (n : ℝ)/stableScaleTime α ν (A n)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hunit.inv₀ one_ne_zero
  have hr : Tendsto (fun n => B n/A n) atTop (𝓝 (b^(1/α))) := by
    simpa only [mul_one, Function.comp_def, id_eq] using
      tendsto_normalization_div_scale_of_blockLengthRatio_and_timeConstant
        (h.tendsto_scale_atTop hη) hbclock hb hη.alpha_pos hη.alpha_le_two hs hA
        zero_lt_one tendsto_id hblock
  have hq : 0 < b^(1/α) := Real.rpow_pos_of_pos hb _
  refine ⟨b,hb,hbclock,A,hA,hunit,
    h.changeNormalization (hA.eventually_gt_atTop 0) hr,hstrict.map_mul _ hq.ne',?_⟩
  simpa only [zero_div] using cdf_map_mul (μ := η) (r := b^(1/α)) (x := 0) hq

end BranchProc.ProbabilityTheory
