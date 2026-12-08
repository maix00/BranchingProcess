/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace BranchProc

/-!
# Summability under an exponential rate gap

## Public declarations

* `summable_linear_mul_exp_neg_cubicRoot`: a linear prefactor times a negative cubic-root exponential is summable.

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

theorem summable_linear_mul_exp_neg_cubicRoot {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => (2*(n:ℝ)+1)*Real.exp (-c*(n:ℝ)^(1/3:ℝ))) := by
  have hs := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).bound
    (show 0 < c/4 by positivity)
  apply ((Real.summable_nat_rpow.mpr (by norm_num : (-3:ℝ)< -1)).mul_left 3).of_norm_bounded_eventually_nat
  filter_upwards [hs,eventually_ge_atTop (1:ℕ)] with n h hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  change ‖Real.log (n:ℝ)‖ ≤ c/4*‖(n:ℝ)^(1/3:ℝ)‖ at h
  rw [Real.norm_of_nonneg (Real.log_nonneg hnR),Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _)] at h
  rw [Real.norm_of_nonneg (by positivity)]
  have hExp : Real.exp (-c*(n:ℝ)^(1/3:ℝ)) ≤ (n:ℝ)^(-4:ℝ) := by
    rw [show (n:ℝ)^(-4:ℝ) = Real.exp (Real.log (n:ℝ)*(-4)) from Real.rpow_def_of_pos hnpos _]
    apply Real.exp_le_exp.mpr
    linarith
  calc
    _ ≤ (3*(n:ℝ))*((n:ℝ)^(-4:ℝ)) := mul_le_mul (by linarith) hExp (Real.exp_nonneg _) (by positivity)
    _ = 3*((n:ℝ)^(-3:ℝ)) := by
      rw [mul_assoc]
      congr 1
      calc
        (n:ℝ) * (n:ℝ)^(-4:ℝ) = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-4:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hnpos]; norm_num

end Asymptotics
