/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import BranchProc.Probability.Distributions.Moments.Truncated.RegularVariation
import BranchProc.Analysis.Asymptotics.Scale.Inverse.Asymptotic
import Mathlib.Topology.UniformSpace.UniformApproximation
import BranchProc.Analysis.Asymptotics.Scale.Block.Length

/-!
# Stable clock comparison and tail norming

## Public declarations

- `BranchProc.ProbabilityTheory.clock_ratio_of_scale_ratio`: if the truncated
  factor is slowly varying, xₙ,yₙ → ∞ and yₙ/xₙ → r > 0, then
  κ(yₙ)/κ(xₙ) → r^α. The measure need only be locally finite.
- `BranchProc.ProbabilityTheory.clock_ratio_of_common_norming`: for finite
  measures ν,η with slowly varying factors and 0 < α ≤ 2, a common Bₙ → ∞
  satisfying κν(Bₙ)/n → b and κη(Bₙ)/n → c > 0 implies
  κν(sₙ)/κη(sₙ) → b/c for every sₙ → ∞.

- `BranchProc.ProbabilityTheory.stableClock_exists_asymptotic_normalizer`:
  a finite law with slowly varying factor and 0 < α ≤ 2 admits Bₙ → ∞
  with κν(Bₙ)/n → 1. Every other diverging unit-clock norming sequence
  is asymptotically equivalent to B. The construction uses the existing
  first-threshold inverse of integer clock samples, not all positive exact roots.

Here κν(x) = x² / ∫_{|u|≤x} u² dν(u) at positive valid scales.
The proof uses the existing inverse-norming theorem and compact-uniform regular
variation of truncated second moments. This supplies the comparison needed to
check B. Mallein, N-Branching random walk with α-stable spine,
arXiv:1503.03762v2, (1.6)–(1.7), p.2. It neither identifies the two clocks nor
asserts that the infimum of all positive exact roots is a diverging normalizer.
-/

open BranchProc
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Topology

@[expose] public section
namespace BranchProc.ProbabilityTheory

theorem clock_ratio_of_scale_ratio {α r : ℝ} {ν : Measure ℝ} [IsLocallyFiniteMeasure ν]
    (hslow : BranchProc.Asymptotics.IsSlowlyVaryingAtTop (stableSlowVariation α ν))
    {x y : ℕ → ℝ} (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (hr : 0 < r) (hxy : Tendsto (fun n => y n / x n) atTop (𝓝 r)) :
    Tendsto (fun n => stableScaleTime α ν (y n) / stableScaleTime α ν (x n))
      atTop (𝓝 (r^α)) := by
  let V := truncatedSecondMoment ν
  have hreg := truncatedSecondMoment_isRegularlyVarying_of_stableSlowVariation hslow
  have hU := hreg.tendstoUniformlyOn_ratio_of_eventuallyMonotone
    (truncatedSecondMoment_isEventuallyMonotone ν) (a := r/2) (b := 2*r)
    (by positivity) (by linarith)
  have hU' : TendstoUniformlyOn (fun n c => V (c*x n)/V (x n))
      (fun c => c^(2-α)) atTop (Set.Icc (r/2) (2*r)) := by
    intro u hu
    exact hx.eventually (hU u hu)
  have hc : ContinuousWithinAt (fun c : ℝ => c^(2-α)) (Set.Icc (r/2) (2*r)) r :=
    (continuousAt_id.rpow_const (Or.inl hr.ne')).continuousWithinAt
  have hg : Tendsto (fun n => y n/x n) atTop (𝓝[Set.Icc (r/2) (2*r)] r) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxy, hxy.eventually (Icc_mem_nhds (by linarith) (by linarith))⟩
  have hV : Tendsto (fun n => V (y n)/V (x n)) atTop (𝓝 (r^(2-α))) := by
    apply (hU'.tendsto_comp hc hg).congr'
    filter_upwards [hx.eventually_gt_atTop 0] with n hn
    rw [div_mul_cancel₀ _ hn.ne']
  have ht := (hxy.pow 2).div hV (Real.rpow_pos_of_pos hr _).ne'
  have he : r^2 / r^(2-α) = r^α := by
    rw [← Real.rpow_two, ← Real.rpow_sub hr]
    congr 1
    ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [hx.eventually_gt_atTop 0, hy.eventually_gt_atTop 0,
    hx.eventually hreg.eventually_pos, hy.eventually hreg.eventually_pos] with n hx0 hy0 hxV hyV
  rw [stableScaleTime_eq_square_div_truncatedSecondMoment hx0 hxV,
    stableScaleTime_eq_square_div_truncatedSecondMoment hy0 hyV]
  dsimp [V]
  field_simp

theorem clock_ratio_of_common_norming
    {α b c : ℝ} {ν η : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hα : 0 < α) (hα2 : α ≤ 2) (hc : 0 < c)
    (hslowν : BranchProc.Asymptotics.IsSlowlyVaryingAtTop (stableSlowVariation α ν))
    (hslowη : BranchProc.Asymptotics.IsSlowlyVaryingAtTop (stableSlowVariation α η))
    {B scale : ℕ → ℝ} (hB : Tendsto B atTop atTop) (hs : Tendsto scale atTop atTop)
    (hνB : Tendsto (fun n => stableScaleTime α ν (B n)/(n : ℝ)) atTop (𝓝 b))
    (hηB : Tendsto (fun n => stableScaleTime α η (B n)/(n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => stableScaleTime α ν (scale n)/stableScaleTime α η (scale n))
      atTop (𝓝 (b/c)) := by
  let f := stableScaleTime α ν
  let g := stableScaleTime α η
  let block := fun n => ⌊g (scale n)⌋₊
  have hfTop : Tendsto f atTop atTop :=
    stableScaleTime_tendsto_atTop_of_stableSlowVariation hα hα2 hslowν
  have hgTop : Tendsto g atTop atTop :=
    stableScaleTime_tendsto_atTop_of_stableSlowVariation hα hα2 hslowη
  have hblock : Tendsto block atTop atTop := tendsto_nat_floor_atTop.comp (hgTop.comp hs)
  have hfloor : Tendsto (fun n => (block n : ℝ)/g (scale n)) atTop (𝓝 1) := by
    simpa only [BranchProc.Asymptotics.floorBlockLength,block,g,Function.comp_def] using
      BranchProc.Asymptotics.tendsto_floorBlockLength_div_argument (hgTop.comp hs)
  have hspace : Tendsto (fun n => B (block n)/scale n) atTop (𝓝 (c^(1/α))) := by
    simpa only [mul_one] using
      tendsto_normalization_div_scale_of_blockLengthRatio_and_timeConstant
        hB hηB hc hα hα2 hslowη hs zero_lt_one hblock hfloor
  have hr : 0 < c^(1/α) := Real.rpow_pos_of_pos hc _
  have hrat := clock_ratio_of_scale_ratio hslowν hs (hB.comp hblock) hr hspace
  have he : (c^(1/α))^α = c := by
    rw [← Real.rpow_mul hc.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  rw [he] at hrat
  have ht := ((hνB.comp hblock).mul hfloor).div hrat hc.ne'
  simp only [mul_one] at ht
  apply ht.congr'
  filter_upwards [hblock.eventually_gt_atTop 0,
    (hfTop.comp (hB.comp hblock)).eventually_gt_atTop 0,
    (hfTop.comp hs).eventually_gt_atTop 0,
    (hgTop.comp hs).eventually_gt_atTop 0] with n hn hfn hfs hgs
  dsimp only [Function.comp_def] at hfn hfs hgs
  have hbn : (block n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (f (B (block n))/(block n : ℝ)*((block n : ℝ)/g (scale n))) /
    (f (B (block n))/f (scale n)) = f (scale n)/g (scale n)
  field_simp [hbn,hfn.ne',hfs.ne',hgs.ne']

theorem stableClock_exists_asymptotic_normalizer {α : ℝ} {ν : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure ν]
    (hα : 0 < α) (hα2 : α ≤ 2)
    (hslow : BranchProc.Asymptotics.IsSlowlyVaryingAtTop (stableSlowVariation α ν)) :
    ∃ B : ℕ → ℝ, Tendsto B atTop atTop ∧
      Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 1) ∧
      ∀ A : ℕ → ℝ, Tendsto A atTop atTop →
        Tendsto (fun n => stableScaleTime α ν (A n)/(n : ℝ)) atTop (𝓝 1) →
        Tendsto (fun n => A n / B n) atTop (𝓝 1) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := (stableScaleTime_tendsto_atTop_of_stableSlowVariation hα hα2 hslow).comp hnat
  have hs : Tendsto (fun n : ℕ => ((n : ℝ) + 1)/(n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnat
    have hsum : Tendsto (fun n : ℕ => (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using hinv.const_add 1
    apply hsum.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [add_div, hn0]
  have hrat : Tendsto (fun n : ℕ => stableScaleTime α ν ((n : ℝ)+1) /
      stableScaleTime α ν (n : ℝ)) atTop (𝓝 1) := by
    simpa using clock_ratio_of_scale_ratio hslow hnat
      (tendsto_atTop_add_const_right atTop 1 hnat) zero_lt_one hs
  let L : ℕ → ℕ := fun k => ⌊stableScaleTime α ν (k : ℝ)⌋₊
  have hL : Tendsto L atTop atTop := tendsto_nat_floor_atTop.comp ht
  let B : ℕ → ℕ := fun n => BranchProc.Asymptotics.inverseScale L (n + 1)
  have hB : Tendsto B atTop atTop :=
    (BranchProc.Asymptotics.tendsto_inverseScale_atTop hL).comp (tendsto_add_atTop_nat 1)
  have hclock := BranchProc.Asymptotics.tendsto_apply_inverseScale_floor_div ht
    (by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hrat)
  have hclock' : Tendsto (fun n => stableScaleTime α ν (B n)/(n : ℝ))
      atTop (𝓝 1) := by
    simpa only [B, L, Function.comp_def] using hclock
  refine ⟨fun n => (B n : ℝ), hnat.comp hB, hclock', ?_⟩
  intro A hA hAnorm
  have hblock : Tendsto (fun n : ℕ => (n : ℝ)/stableScaleTime α ν (B n))
      atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hclock'.inv₀ one_ne_zero
  simpa only [Real.one_rpow, id_eq, Function.comp_def] using
    tendsto_normalization_div_scale_of_blockLengthRatio
      hA hAnorm hα hα2 hslow (hnat.comp hB) zero_lt_one tendsto_id hblock

end BranchProc.ProbabilityTheory
