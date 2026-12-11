/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Positivity

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
open Filter
open scoped Topology Classical
/-!
# Normalized increments along a contracting predecessor

Geometric iteration of an eventual one-step increment bound gives a bound
on the normalized sequence, even when the increment constant is negative.
This is used in Mallein, *Branching random walk with selection at critical
rate*, arXiv:1502.07390v3, proof of Theorem 1.1 (pp. 26–27).
-/

@[expose] public section

namespace BranchProc.Asymptotics
/-- An eventual normalized increment bound along a contracting predecessor
implies the corresponding geometric-series upper bound, including negative increments. -/
theorem eventually_normalized_le_of_contracting_increment
    (f a : ℕ → ℝ) (m : ℕ → ℕ) (c ρ : ℝ) (hρ : ρ < 1)
    (ha : Tendsto a atTop atTop)
    (hm : ∀ᶠ n : ℕ in atTop, m n < n)
    (hratio : Tendsto (fun n => a (m n)/a n) atTop (𝓝 ρ))
    (hinc : ∀ᶠ n : ℕ in atTop, f n - f (m n) ≤ c * a n)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, f n/a n ≤ c/(1-ρ)+η := by
  let b := c/(1-ρ) + η/2
  have hbl : c+b*ρ < b := by
    have hden : 0 < 1-ρ := sub_pos.mpr hρ
    have he : (c/(1-ρ))*(1-ρ) = c := div_mul_cancel₀ _ hden.ne'
    have hp : 0 < η/2*(1-ρ) := mul_pos (by positivity) hden
    dsimp only [b]
    nlinarith
  have hratio' : Tendsto (fun n => c+b*(a (m n)/a n)) atTop (𝓝 (c+b*ρ)) :=
    tendsto_const_nhds.add (hratio.const_mul b)
  have hstep : ∀ᶠ n : ℕ in atTop, m n < n ∧ f n - f (m n) ≤ c*a n ∧
      0 < a n ∧ c+b*(a (m n)/a n) ≤ b := by
    filter_upwards [hm,hinc,ha.eventually_gt_atTop 0,hratio'.eventually_lt_const hbl] with n hn hf hp hl
    exact ⟨hn,hf,hp,hl.le⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hstep
  obtain ⟨D,hD⟩ := (Set.finite_range (fun i : Fin N => f i-b*a i)).bddAbove
  have hglobal : ∀ n : ℕ, f n ≤ b*a n+D := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hsmall : n < N
      · have hh := hD (Set.mem_range_self (⟨n,hsmall⟩ : Fin N))
        dsimp only at hh
        linarith
      · obtain ⟨hdown,hf,hp,hl⟩ := hN n (Nat.le_of_not_gt hsmall)
        have ih' := ih (m n) hdown
        have hc := mul_le_mul_of_nonneg_right hl hp.le
        have heq : (a (m n)/a n)*a n = a (m n) := div_mul_cancel₀ _ hp.ne'
        rw [add_mul,mul_assoc,heq] at hc
        linarith
  have hDlim : Tendsto (fun n => D/a n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha
  filter_upwards [ha.eventually_gt_atTop 0,hDlim.eventually_lt_const (show 0 < η/2 by positivity)] with n hp hn
  apply (div_le_iff₀ hp).2
  have hD' := (div_lt_iff₀ hp).mp hn
  have hf := hglobal n
  dsimp only [b] at hf
  nlinarith

/-- The matching lower bound for a contracting predecessor. -/
theorem eventually_normalized_ge_of_contracting_increment
    (f a : ℕ → ℝ) (m : ℕ → ℕ) (c ρ : ℝ) (hρ : ρ < 1)
    (ha : Tendsto a atTop atTop)
    (hm : ∀ᶠ n : ℕ in atTop, m n < n)
    (hratio : Tendsto (fun n => a (m n)/a n) atTop (𝓝 ρ))
    (hinc : ∀ᶠ n : ℕ in atTop, c * a n ≤ f n - f (m n))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, c/(1-ρ)-η ≤ f n/a n := by
  have hinc' : ∀ᶠ n : ℕ in atTop, -f n - (-f (m n)) ≤ (-c)*a n := by
    filter_upwards [hinc] with n hn
    linarith
  filter_upwards [eventually_normalized_le_of_contracting_increment (fun n => -f n) a m (-c) ρ hρ
    ha hm hratio hinc' η hη] with n hn
  simp only [neg_div] at hn
  linarith

end BranchProc.Asymptotics
