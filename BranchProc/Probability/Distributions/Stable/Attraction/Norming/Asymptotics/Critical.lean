/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Basic
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import BranchProc.Probability.Distributions.Moments.Truncated.RegularVariation

namespace BranchProc

/-!
# Polynomial and logarithmic consequences of a lower scale-time balance

## Public declarations

In `ProbabilityTheory.StableScaleTime`:

* `exists_eventually_nat_le_cube`: for a locally finite measure ν, a_n→∞
  and an eventual lower bound `b≤a_n κ_X(a_n)/n` with b>0 give a constant
  K>0 with `n≤K a_n³` eventually.
* `tendsto_log_nat_div`: under the same hypotheses, `log(n)/a_n→0`.
* `tendsto_scale_div_of_criticalClock_ratio`: under slow variation of the
  increment-law factor and 0<α≤2, a ratio r of the critical clocks
  b_n κ(b_n)/(a_n κ(a_n)) gives b_n/a_n→r^(1/(α+1)). This is the
  regular-variation inversion in Mallein v2 Remark 3.2, p.8.

For the first two results there is no stable attraction or sign/range restriction on α,
regular variation, probability normalization or original-increment moment
assumption. The positive lower balance itself excludes zero truncated
second moments everywhere. A fixed positive truncation and its monotonicity
bound κ_X(a_n) above by a constant times a_n². Native logarithmic small-o
then removes the polynomial prefactor.

This proves the growing n-prefactor step in B. Mallein, *N-branching random
walk with α-stable spine*, arXiv:1503.03762v2, proof of Lemma 3.3, p.9,
from weaker scale hypotheses than its critical-balance limit (3.3).
-/

@[expose] public section
namespace ProbabilityTheory.StableScaleTime
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

/-- The prefactor estimate in Mallein v2 Lemma 3.3, p.9, under only
a positive eventual lower bound for the scale-time balance. -/
theorem exists_eventually_nat_le_cube
    {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {α b : ℝ}
    {scale : ℕ → ℝ} (hb : 0 < b) (hscale : Tendsto scale atTop atTop)
    (hbalance : ∀ᶠ n : ℕ in atTop, b ≤
      scale n * stableScaleTime α ν (scale n) / n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ K * scale n ^ 3 := by
  have he := (hscale.eventually_gt_atTop 0).and
    (hbalance.mono (fun _ hn => hb.trans_le hn))
  obtain ⟨n₀, hn₀, hbal₀⟩ := he.exists
  let R := scale n₀
  have hVR0 : 0 < truncatedSecondMoment ν R := by
    have hnonneg : 0 ≤ truncatedSecondMoment ν R := integral_nonneg (fun x => sq_nonneg x)
    have hne : truncatedSecondMoment ν R ≠ 0 := by
      intro hz
      simp only [stableScaleTime, stableSlowVariation, show truncatedSecondMoment ν (scale n₀) = 0 from hz,
        mul_zero, div_zero, zero_div] at hbal₀
      exact (lt_irrefl _ hbal₀)
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  let K := 2 / (b * truncatedSecondMoment ν R)
  have hK : 0 < K := div_pos (by norm_num) (mul_pos hb hVR0)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hscale.eventually_ge_atTop R,
    hbalance.mono (fun _ hn => (show b / 2 < b by linarith).trans_le hn),
    eventually_gt_atTop (0 : ℕ)] with n hR hbal hn
  have hs : 0 < scale n := hn₀.trans_le hR
  have hmono := truncatedSecondMoment_mono ν hn₀.le hR
  have hV : 0 < truncatedSecondMoment ν (scale n) := hVR0.trans_le hmono
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := (lt_div_iff₀ hnR).mp hbal
  rw [stableScaleTime_eq_square_div_truncatedSecondMoment hs hV, ← mul_div_assoc] at ht
  have ht' := (lt_div_iff₀ hV).mp ht
  have hbound : (n : ℝ) * (b * truncatedSecondMoment ν R) ≤ 2 * scale n ^ 3 := by
    have hp := mul_nonneg (mul_nonneg hb.le (Nat.cast_nonneg n)) (sub_nonneg.mpr hmono)
    nlinarith [ht', hp]
  change (n : ℝ) ≤ 2 / (b * truncatedSecondMoment ν R) * scale n ^ 3
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (mul_pos hb hVR0)).2 hbound

/-- The growing first-crossing prefactor has zero logarithmic cost.
This is the prefactor step in Mallein v2 Lemma 3.3, p.9. -/
theorem tendsto_log_nat_div
    {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {α b : ℝ}
    {scale : ℕ → ℝ} (hb : 0 < b) (hscale : Tendsto scale atTop atTop)
    (hbalance : ∀ᶠ n : ℕ in atTop, b ≤
      scale n * stableScaleTime α ν (scale n) / n) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / scale n) atTop (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := exists_eventually_nat_le_cube hb hscale hbalance
  have hlogA : Tendsto (fun n => Real.log (scale n) / scale n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hscale
  have hupper : Tendsto (fun n => (Real.log K + 3 * Real.log (scale n)) / scale n)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds.div_atTop hscale :
      Tendsto (fun n => Real.log K / scale n) atTop (𝓝 0)).add (hlogA.const_mul 3)
    simpa [add_div, mul_div_assoc] using h
  apply squeeze_zero' (g := fun n => (Real.log K + 3 * Real.log (scale n)) / scale n) ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (1 : ℕ), hscale.eventually_gt_atTop 0] with n hn hs
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hs.le
  · filter_upwards [hbound, eventually_gt_atTop (0 : ℕ), hscale.eventually_gt_atTop 0] with n hn hn0 hs
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hlog := Real.log_le_log hnR hn
    rw [Real.log_mul hK.ne' (pow_ne_zero 3 hs.ne'), Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    exact div_le_div_of_nonneg_right hlog hs.le


/-- The critical clock x κ(x) is inverted through the monotone truncated
second moment, without assuming monotonicity of κ itself. -/
theorem tendsto_scale_div_of_criticalClock_ratio
    {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {α r : ℝ} {a b : ℕ → ℝ}
    (hα : 0 < α) (hα₂ : α ≤ 2) (hr : 0 < r)
    (hslow : Asymptotics.IsSlowlyVaryingAtTop (stableSlowVariation α ν))
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hclock : Tendsto (fun n => b n*stableScaleTime α ν (b n) /
      (a n*stableScaleTime α ν (a n))) atTop (𝓝 r)) :
    Tendsto (fun n => b n/a n) atTop (𝓝 (r^(1/(α+1)))) := by
  have hV := truncatedSecondMoment_isRegularlyVarying_of_stableSlowVariation hslow
  have hratio : Tendsto (fun n =>
      (b n)^((3 : ℝ))/truncatedSecondMoment ν (b n) /
        ((a n)^((3 : ℝ))/truncatedSecondMoment ν (a n))) atTop (𝓝 r) := by
    apply hclock.congr'
    filter_upwards [ha.eventually_gt_atTop 0,hb.eventually_gt_atTop 0,
      ha.eventually hV.eventually_pos,hb.eventually hV.eventually_pos] with n han hbn hVa hVb
    rw [stableScaleTime_eq_square_div_truncatedSecondMoment han hVa,
      stableScaleTime_eq_square_div_truncatedSecondMoment hbn hVb]
    simp only [Real.rpow_ofNat]
    field_simp
  have hpow : (r^(1/(α+1)))^(3-(2-α))=r := by
    rw [← Real.rpow_mul hr.le]
    have he : 1/(α+1)*(3-(2-α))=1 := by field_simp [ne_of_gt (show 0 < α+1 by linarith)]; ring
    rw [he,Real.rpow_one]
  exact hV.tendsto_div_of_tendsto_powerQuotient_ratio (q := 3)
    (truncatedSecondMoment_isEventuallyMonotone ν) (by linarith)
    (by linarith) (Real.rpow_pos_of_pos hr _) ha hb (by simpa only [hpow] using hratio)

end ProbabilityTheory.StableScaleTime
end
