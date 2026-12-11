/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rounded cubic-scale capacities

The one-root critical-rate selection schedule is floor(exp(a n^(1/3))).
It eventually exceeds the generation index and its adjacent growth ratio
is eventually below every constant greater than one.
-/

@[expose] public section

open Filter
open scoped Topology
namespace BranchProc.Asymptotics

/-- Integer capacity for the one-root critical-rate process. -/
noncomputable def criticalRateCapacity (a : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.exp (a*(n:ℝ)^(1/3:ℝ))⌋₊

theorem criticalRateCapacity_pos (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    0 < criticalRateCapacity a n := by
  apply Nat.floor_pos.mpr
  exact Real.one_le_exp_iff.mpr (mul_nonneg ha (Real.rpow_nonneg (by positivity) _))

private theorem cube_cubicRoot (x : ℝ) (hx : 0 ≤ x) :
    (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem eventually_nat_le_criticalRateCapacity (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, n ≤ criticalRateCapacity a n := by
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have h := (tendsto_exp_mul_div_rpow_atTop 3 a ha).comp hr
  filter_upwards [h.eventually_ge_atTop 1, eventually_gt_atTop (0:ℕ)] with n hn hp
  change 1 ≤ Real.exp (a*(n:ℝ)^(1/3:ℝ))/((n:ℝ)^(1/3:ℝ))^(3:ℝ) at hn
  rw [show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast] at hn
  norm_num only [Nat.cast_ofNat] at hn
  rw [cube_cubicRoot _ (by positivity)] at hn
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast hp
  have he := (le_div_iff₀ hnpos).mp hn
  dsimp [criticalRateCapacity]
  exact Nat.le_floor (by simpa using he)

theorem eventually_cubicRoot_succ_sub_le (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((n+1:ℕ):ℝ)^(1/3:ℝ)-(n:ℝ)^(1/3:ℝ) ≤ δ := by
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually_ge_atTop (max 1 (1/δ))] with n hn
  let u := ((n+1:ℕ):ℝ)^(1/3:ℝ)
  let v := (n:ℝ)^(1/3:ℝ)
  have huv : v ≤ u := Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) (by norm_num)
  have hu : 0 ≤ u := Real.rpow_nonneg (by positivity) _
  have hv : 1 ≤ v := (le_max_left _ _).trans hn
  have hv' : 1/δ ≤ v := (le_max_right _ _).trans hn
  have h1 : 1 ≤ δ*v := by
    have hh := (div_le_iff₀ hδ).mp hv'
    nlinarith
  have hcube : u^3-v^3=1 := by
    dsimp [u,v]
    rw [cube_cubicRoot _ (by positivity),cube_cubicRoot _ (by positivity)]
    push_cast
    ring
  have hfactor : (u-v)*(u^2+u*v+v^2)=1 := by nlinarith only [hcube]
  have hsum : v ≤ u^2+u*v+v^2 := by
    nlinarith [sq_nonneg u,mul_nonneg hu (show 0 ≤ v by linarith),mul_nonneg (show 0 ≤ v by linarith) (show 0 ≤ v-1 by linarith)]
  have hl : (u-v)*v ≤ 1 := by
    calc
      _ ≤ (u-v)*(u^2+u*v+v^2) := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr huv)
      _ = _ := hfactor
  change u-v ≤ δ
  exact le_of_not_gt fun h => (not_lt_of_ge (hl.trans h1)) (mul_lt_mul_of_pos_right h (by linarith))

theorem eventually_criticalRateCapacity_succ_le (a s : ℝ) (ha : 0 < a) (hs : 1 < s) :
    ∀ᶠ n : ℕ in atTop, (criticalRateCapacity a (n+1):ℝ) ≤ s*(criticalRateCapacity a n:ℝ) := by
  let t := (1+s)/2
  have ht : 1 < t := by dsimp [t]; linarith
  have hts : t < s := by dsimp [t]; linarith
  have hlog : 0 < Real.log t := Real.log_pos ht
  have hδ : 0 < Real.log t/a := div_pos hlog ha
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have he := Real.tendsto_exp_atTop.comp (hr.const_mul_atTop ha)
  filter_upwards [eventually_cubicRoot_succ_sub_le _ hδ,he.eventually_ge_atTop (s/(s-t))] with n hd hlarge
  let x := Real.exp (a*((n+1:ℕ):ℝ)^(1/3:ℝ))
  let y := Real.exp (a*(n:ℝ)^(1/3:ℝ))
  have hxy : x ≤ t*y := by
    have h1 := (le_div_iff₀ ha).mp hd
    have heq : a*(((n+1:ℕ):ℝ)^(1/3:ℝ)) ≤ a*(n:ℝ)^(1/3:ℝ)+Real.log t := by nlinarith
    have hh := Real.exp_le_exp.mpr heq
    rw [Real.exp_add,Real.exp_log (by linarith : 0 < t)] at hh
    simpa [x,y,mul_comm] using hh
  have hy : s ≤ (s-t)*y := by
    have hh := (div_le_iff₀ (sub_pos.mpr hts)).mp hlarge
    simpa [y,mul_comm] using hh
  change (⌊x⌋₊ : ℝ) ≤ s*(⌊y⌋₊ : ℝ)
  calc
    _ ≤ x := Nat.floor_le (Real.exp_nonneg _)
    _ ≤ t*y := hxy
    _ ≤ s*(y-1) := by nlinarith
    _ ≤ s*(⌊y⌋₊ : ℝ) := mul_le_mul_of_nonneg_left (by linarith [Nat.lt_floor_add_one y]) (by linarith)

end BranchProc.Asymptotics
