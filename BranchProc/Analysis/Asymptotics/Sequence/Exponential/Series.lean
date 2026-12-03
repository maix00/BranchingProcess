/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

namespace BranchProc

/-!
# Summability under an exponential rate gap

## Public declarations

* `BranchProc.Asymptotics.summable_exp_mul_of_slope_gap`: if `s_n/n→a`, eventually
  `|y_n|≤exp(bn)`, and `a+b<0`, then `∑ exp(s_n)y_n` is absolutely convergent.

This is a deterministic comparison with a native summable exponential series;
no probability, independence or positivity of `y_n` is required.
-/

@[expose] public section
namespace Asymptotics
open _root_.Asymptotics
open _root_.Filter
open scoped _root_.Topology

/-- Negative combined exponential rate gives summability, without requiring
ratios of successive terms or a uniform bound on the finite initial segment. -/
theorem summable_exp_mul_of_slope_gap
    {s y : ℕ → ℝ} {a b : ℝ} (hab : a + b < 0)
    (hs : Tendsto (fun n => s n / (n : ℝ)) atTop (𝓝 a))
    (hy : ∀ᶠ n in atTop, |y n| ≤ Real.exp (b * (n : ℝ))) :
    Summable (fun n => Real.exp (s n) * y n) := by
  let δ := -(a + b) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hc : a + δ + b < 0 := by dsimp [δ]; linarith
  have he : ∀ᶠ n in atTop, s n / (n : ℝ) < a + δ :=
    (tendsto_order.mp hs).2 _ (lt_add_of_pos_right _ hδ)
  apply (Real.summable_exp_nat_mul_iff.mpr hc).of_norm_bounded_eventually_nat
  filter_upwards [hy, he, eventually_gt_atTop 0] with n hyn hsn hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn' : s n ≤ (a + δ) * (n : ℝ) := (div_lt_iff₀ hnR).mp hsn |>.le
  calc
    ‖Real.exp (s n) * y n‖ = Real.exp (s n) * |y n| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp ((a + δ) * (n : ℝ)) * Real.exp (b * (n : ℝ)) :=
      mul_le_mul (Real.exp_le_exp.mpr hsn') hyn (abs_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp ((n : ℝ) * (a + δ + b)) := by rw [← Real.exp_add]; congr 1; ring

end Asymptotics
