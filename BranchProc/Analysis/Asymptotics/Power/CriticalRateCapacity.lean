/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import BranchProc.Analysis.Asymptotics.Power.CubicProfile
public import BranchProc.Analysis.Asymptotics.Scale.Block.Length
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Rounded cubic-scale capacities

The one-root critical-rate selection schedule is floor(exp(a n^(1/3))).
It eventually exceeds the generation index and its adjacent growth ratio
is eventually below every constant greater than one.

* `eventually_le_count_mul_probability_of_cubic_exponential`: for exponential
  cubic-scale counts and a polynomial lower event-probability bound,
  \(n\le M_n p_n\) eventually.
* `eventually_half_exp_le_criticalRateCapacity`: rounded capacity is eventually
  at least one half of the unrounded exponential for positive rate.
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

/-- At scale d*m the fixed positive profile with offset 1/d is exactly
the original critical-rate capacity after m generations. -/
theorem criticalRateCapacity_eq_shiftedProfile
    (b : ℝ) (d m k : ℕ) (hd : 0 < d) (hm : 0 < m) (hk : k ≤ d*m) :
    criticalRateCapacity b (m+k) =
      ⌊Real.exp (((d*m:ℕ):ℝ)^(1/3:ℝ) *
        shiftedCubicProfile b (1/(d:ℝ))
          (Set.projIcc 0 1 zero_le_one ((k:ℝ)/((d*m:ℕ):ℝ))))⌋₊ := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hN : 0 < ((d*m:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hd hm
  have hmem : (k:ℝ)/((d*m:ℕ):ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hN).mpr (by exact_mod_cast hk)⟩
  have hproj :
      ((Set.projIcc 0 1 zero_le_one ((k:ℝ)/((d*m:ℕ):ℝ)):unitInterval):ℝ) =
        (k:ℝ)/((d*m:ℕ):ℝ) := by exact_mod_cast congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
  unfold criticalRateCapacity
  change ⌊Real.exp (b*((m+k:ℕ):ℝ)^(1/3:ℝ))⌋₊ = _
  congr 2
  dsimp [shiftedCubicProfile]
  rw [hproj]
  have he : ((d*m:ℕ):ℝ)*((k:ℝ)/((d*m:ℕ):ℝ)+1/(d:ℝ)) = ((m+k:ℕ):ℝ) := by
    push_cast
    field_simp
    ring
  rw [← he, Real.mul_rpow hN.le (by positivity)]
  ring

/-- Residue-specific proportional horizon indexed by the scale parameter. -/
def restartHorizon (d j N : ℕ) : ℕ := min N (N-N/d+j)

theorem restartHorizon_le (d j N : ℕ) : restartHorizon d j N ≤ N :=
  min_le_left _ _

theorem restartHorizon_eq_on_multiples (d j m : ℕ) (hd : 0 < d) (hj : j ≤ m) :
    restartHorizon d j (d*m) = d*m+j-m := by
  unfold restartHorizon
  rw [Nat.mul_comm d m, Nat.mul_div_cancel _ hd]
  have hm : m ≤ m*d := Nat.le_mul_of_pos_right m hd
  rw [min_eq_right (by omega)]
  omega


theorem tendsto_nat_div_index_ratio (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((n/d:ℕ):ℝ)/n) atTop (𝓝 (1/(d:ℝ))) := by
  have h := tendsto_floorTime_div_nat (t:=1/(d:ℝ)) (by positivity)
  convert h using 1
  funext n
  congr 1
  simp only [floorBlockLength]
  have he : (n:ℝ)*(1/(d:ℝ)) = (n:ℝ)/(d:ℝ) := by ring
  rw [he, Nat.floor_div_natCast, Nat.floor_natCast]

theorem tendsto_restartHorizon_ratio (d j : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (restartHorizon d j n:ℝ)/n) atTop (𝓝 (1-1/(d:ℝ))) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (div_self (by exact_mod_cast hn.ne' : (n:ℝ)≠0)).symm
  have hdv := tendsto_nat_div_index_ratio d hd
  have hj : Tendsto (fun n : ℕ => (j:ℝ)/n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (j:ℝ)
  have h := h1.min ((h1.sub hdv).add hj)
  rw [add_zero, min_eq_right (by linarith [show 0 ≤ 1/(d:ℝ) by positivity] : 1-1/(d:ℝ) ≤ 1)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold restartHorizon
  rw [Nat.cast_min, Nat.cast_add, Nat.cast_sub (Nat.div_le_self _ _)]
  rw [show (n:ℝ)/n-((n/d:ℕ):ℝ)/n+(j:ℝ)/n = ((n:ℝ)-((n/d:ℕ):ℝ)+(j:ℝ))/n by ring]
  rw [min_div_div_right hnR.le]


theorem tendsto_cubicRoot_div_index_ratio (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((n/d:ℕ):ℝ)^(1/3:ℝ)/(n:ℝ)^(1/3:ℝ))
      atTop (𝓝 ((1/(d:ℝ))^(1/3:ℝ))) := by
  have hh := (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).continuousAt.tendsto.comp
    (tendsto_nat_div_index_ratio d hd)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact Real.div_rpow (by positivity) (by positivity) _

theorem tendsto_cubicRoot_multiple_div_index_ratio (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (((d*(n/d):ℕ):ℝ))^(1/3:ℝ)/(n:ℝ)^(1/3:ℝ))
      atTop (𝓝 1) := by
  have h := (tendsto_nat_div_index_ratio d hd).const_mul (d:ℝ)
  have hne : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mul_one_div_cancel hne] at h
  have hh := (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).continuousAt.tendsto.comp h
  rw [Real.one_rpow] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change ((d:ℝ)*(((n/d:ℕ):ℝ)/n))^(1/3:ℝ) = _
  rw [← mul_div_assoc,← Nat.cast_mul,Real.div_rpow (by positivity) (by positivity)]

/-- Exponentially many cubic-scale trials dominate every polynomial loss in event probability. -/
theorem eventually_le_count_mul_probability_of_cubic_exponential
    (M : ℕ → ℕ) (p : ℕ → ℝ) (a c d r : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hcount : ∀ᶠ n : ℕ in atTop, c * Real.exp (a * (n:ℝ)^(1/3:ℝ)) ≤ (M n:ℝ))
    (htail : ∀ᶠ n : ℕ in atTop, d / (n:ℝ)^r ≤ p n) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ (M n:ℝ) * p n := by
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have hgrowth := (tendsto_exp_mul_div_rpow_atTop (3*(r+1)) a ha).comp hr
  filter_upwards [hgrowth.eventually_ge_atTop (1/(c*d)), hcount, htail,
    eventually_gt_atTop (0:ℕ)] with n hn hM ht hnpos
  have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
  change 1/(c*d) ≤ Real.exp (a*(n:ℝ)^(1/3:ℝ)) /
    ((n:ℝ)^(1/3:ℝ))^(3*(r+1)) at hn
  rw [← Real.rpow_mul hnR.le, show (1/3:ℝ)*(3*(r+1)) = r+1 by ring,
    Real.rpow_add hnR, Real.rpow_one] at hn
  have hpower : 0 < (n:ℝ)^r := Real.rpow_pos_of_pos hnR _
  have hbound := (le_div_iff₀ (mul_pos hpower hnR)).mp hn
  have hbound' : (n:ℝ) ≤ (c*Real.exp (a*(n:ℝ)^(1/3:ℝ))) * (d/(n:ℝ)^r) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hpower).mpr
    -- rearrange positive factors
    have h := (div_le_iff₀ (mul_pos hc hd)).mp (show ((n:ℝ)^r * n)/(c*d) ≤ Real.exp (a*(n:ℝ)^(1/3:ℝ)) by
      calc
        _ = 1/(c*d)*((n:ℝ)^r*n) := by ring
        _ ≤ _ := hbound)
    nlinarith
  exact hbound'.trans (mul_le_mul hM ht (by positivity) (by exact_mod_cast Nat.zero_le (M n)))
/-- Rounding the cubic-scale capacity loses at most a fixed factor eventually. -/
theorem eventually_half_exp_le_criticalRateCapacity (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      (1/2:ℝ) * Real.exp (a * (n:ℝ)^(1/3:ℝ)) ≤ (criticalRateCapacity a n:ℝ) := by
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have he := Real.tendsto_exp_atTop.comp (hr.const_mul_atTop ha)
  filter_upwards [he.eventually_ge_atTop 2] with n hn
  change 2 ≤ Real.exp (a*(n:ℝ)^(1/3:ℝ)) at hn
  dsimp only [criticalRateCapacity]
  linarith [Nat.lt_floor_add_one (Real.exp (a*(n:ℝ)^(1/3:ℝ)))]

end BranchProc.Asymptotics
