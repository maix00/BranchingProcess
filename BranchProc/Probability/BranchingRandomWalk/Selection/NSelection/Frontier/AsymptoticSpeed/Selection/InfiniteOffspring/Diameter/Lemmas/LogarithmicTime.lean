/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diameter bound: LogarithmicTime

## Internal proof declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.exists_diameter_logarithmic_block`:
  For q≥0 and 0<p≤1, choose k≤C(log N+log y) so the three block errors are bounded by
  C(N(log N+log y)/y)², for N≥2 and y≥1.

Proof support for B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.3, pp.13–14, in the reflected left-selection convention.
-/

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed

private lemma growth_factor_pow_le_exp {p : ℝ} (hp : p ≤ 1) (k : ℕ) :
    (1-p/2)^k ≤ Real.exp (-(p/2)*(k : ℝ)) := by
  have hr : 0 ≤ 1-p/2 := by linarith
  calc
    _ ≤ (Real.exp (-(p/2)))^k := pow_le_pow_left₀ hr (by
      simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(p/2))) k
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma exists_diameter_logarithmic_block (R q p : ℝ) (hq : 0 ≤ q)
    (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ y : ℝ, 1 ≤ y →
      ∃ k : ℕ, (k : ℝ) ≤ C*(Real.log (N : ℝ)+Real.log y) ∧
        ENNReal.ofReal ((N : ℝ)^2*(1-p/2)^k) +
        ENNReal.ofReal ((2*(k : ℝ)^2*R^2+2*(k : ℝ)^2*N*q)/(y/2)^2) +
        ENNReal.ofReal ((N : ℝ)*Real.exp (-(y/2))) ≤
          ENNReal.ofReal (C*((N : ℝ)*(Real.log (N : ℝ)+Real.log y)/y)^2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := 4/p
  let K : ℝ := A+1/Real.log 2
  let C0 : ℝ := 9/(Real.log 2)^2
  let C1 : ℝ := 8*K^2*(R^2+q)
  let C : ℝ := K+C0+C1+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  have hKC : K ≤ C := by dsimp [C]; linarith
  have hCC : C0+C1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro N hN y hy1
  have hNR2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNR : (0 : ℝ) < N := by linarith
  have hy : 0 < y := by linarith
  let S : ℝ := Real.log (N : ℝ)+Real.log y
  let V : ℝ := ((N : ℝ)*S/y)^2
  have hSlog : Real.log 2 ≤ S := by
    have hn := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hNR2
    have hyv := Real.log_nonneg hy1
    dsimp [S]
    linarith
  have hS : 0 < S := hlog2.trans_le hSlog
  let k : ℕ := ⌈A*S⌉₊
  have hklo : A*S ≤ (k : ℝ) := Nat.le_ceil _
  have hkhi : (k : ℝ) ≤ K*S := by
    have hk := (Nat.ceil_lt_add_one (show 0 ≤ A*S by positivity)).le
    have hb : (1 : ℝ) ≤ (1/Real.log 2)*S := by
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ hlog2).mpr (by simpa using hSlog)
    calc
      _ ≤ A*S+1 := hk
      _ ≤ A*S+(1/Real.log 2)*S := add_le_add_right hb _
      _ = _ := by dsimp [K]; ring
  refine ⟨k,hkhi.trans (mul_le_mul_of_nonneg_right hKC hS.le),?_⟩
  have hgexp : Real.exp (-2*S) = ((N : ℝ)^2*y^2)⁻¹ := by
    have hz : 0 < (N : ℝ)^2*y^2 := by positivity
    have hl : Real.log ((N : ℝ)^2*y^2) = 2*S := by
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
      dsimp [S]
      ring
    rw [show -2*S = -Real.log ((N : ℝ)^2*y^2) by rw [hl]; ring,
      Real.exp_neg,Real.exp_log hz]
  have hmul : 2*S ≤ (p/2)*(k : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hklo (show 0 ≤ p/2 by positivity)
    have he : (p/2)*(A*S) = 2*S := by dsimp [A]; field_simp; ring
    rwa [he] at hh
  have hgrowth : (N : ℝ)^2*(1-p/2)^k ≤ 1/y^2 := by
    calc
      _ ≤ (N : ℝ)^2*Real.exp (-(p/2)*(k : ℝ)) :=
        mul_le_mul_of_nonneg_left (growth_factor_pow_le_exp hp1 k) (sq_nonneg _)
      _ ≤ (N : ℝ)^2*Real.exp (-2*S) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hmul])) (sq_nonneg _)
      _ = _ := by rw [hgexp]; field_simp
  have hex : (y/2)^2/2 ≤ Real.exp (y/2) := by
    simpa only [Nat.factorial_two,Nat.cast_ofNat] using
      Real.pow_div_factorial_le_exp (y/2) (show 0 ≤ y/2 by positivity) 2
  have he : y^2*Real.exp (-(y/2)) ≤ 8 := by
    rw [Real.exp_neg]
    apply (mul_inv_le_iff₀ (Real.exp_pos (y/2))).mpr
    nlinarith only [hex]
  have hneg : (N : ℝ)*Real.exp (-(y/2)) ≤ 8*N/y^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hy)).mpr
    have hh := mul_le_mul_of_nonneg_left he hNR.le
    nlinarith only [hh]
  have hN2 : (N : ℝ) ≤ (N : ℝ)^2 := by nlinarith only [hNR2,sq_nonneg ((N : ℝ)-1)]
  have hN21 : (1 : ℝ) ≤ (N : ℝ)^2 := by nlinarith only [hNR2,sq_nonneg ((N : ℝ)-1)]
  have hnum : 2*(k : ℝ)^2*R^2+2*(k : ℝ)^2*N*q ≤
      2*(k : ℝ)^2*(N : ℝ)^2*(R^2+q) := by
    have h1 := mul_le_mul_of_nonneg_left hN21 (show 0 ≤ 2*(k : ℝ)^2*R^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hN2 (show 0 ≤ 2*(k : ℝ)^2*q by positivity)
    nlinarith only [h1,h2]
  have hk2 : (k : ℝ)^2 ≤ (K*S)^2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkhi 2
  have hcost : (2*(k : ℝ)^2*R^2+2*(k : ℝ)^2*N*q)/(y/2)^2 ≤ C1*V := by
    calc
      _ ≤ (2*(k : ℝ)^2*(N : ℝ)^2*(R^2+q))/(y/2)^2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ ≤ (2*(K*S)^2*(N : ℝ)^2*(R^2+q))/(y/2)^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg (y/2))
        have hh := mul_le_mul_of_nonneg_left hk2
          (show 0 ≤ 2*(N : ℝ)^2*(R^2+q) by positivity)
        nlinarith only [hh]
      _ = _ := by dsimp [C1,V]; field_simp; ring
  have hs2 : (Real.log 2)^2 ≤ S^2 := pow_le_pow_left₀ hlog2.le hSlog 2
  have hratio : 1 ≤ S^2/(Real.log 2)^2 :=
    (le_div_iff₀ (sq_pos_of_pos hlog2)).mpr (by simpa using hs2)
  have hbase : 1/y^2+8*N/y^2 ≤ C0*V := by
    calc
      _ = (1+8*N)/y^2 := by ring
      _ ≤ 9*(N : ℝ)^2/y^2 := div_le_div_of_nonneg_right (by nlinarith only [hNR2,sq_nonneg ((N : ℝ)-1)]) (sq_nonneg _)
      _ ≤ (9*(N : ℝ)^2/y^2)*(S^2/(Real.log 2)^2) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio
          (show 0 ≤ 9*(N : ℝ)^2/y^2 by positivity)
      _ = _ := by dsimp [C0,V]; field_simp
  have hg0 : 0 ≤ (N : ℝ)^2*(1-p/2)^k := by
    have hr : 0 ≤ 1-p/2 := by linarith
    positivity
  have hc0 : 0 ≤ (2*(k : ℝ)^2*R^2+2*(k : ℝ)^2*N*q)/(y/2)^2 := by positivity
  have hn0 : 0 ≤ (N : ℝ)*Real.exp (-(y/2)) := by positivity
  rw [← ENNReal.ofReal_add hg0 hc0, ← ENNReal.ofReal_add (add_nonneg hg0 hc0) hn0]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 1/y^2+C1*V+8*N/y^2 := add_le_add (add_le_add hgrowth hcost) hneg
    _ = (1/y^2+8*N/y^2)+C1*V := by ring
    _ ≤ C0*V+C1*V := add_le_add_left hbase _
    _ = (C0+C1)*V := by ring
    _ ≤ C*V := mul_le_mul_of_nonneg_right hCC (sq_nonneg _)

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
