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

theorem eventually_normalized_cross_le (f g a : ℕ → ℝ) (m : ℕ → ℕ)
    (c B ρ : ℝ)
    (ha : Tendsto a atTop atTop) (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => a (m n)/a n) atTop (𝓝 ρ))
    (hinc : ∀ᶠ n : ℕ in atTop, f n - g (m n) ≤ c*a n)
    (hg : ∀ᶠ n : ℕ in atTop, g n/a n ≤ B)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, f n/a n ≤ c+B*ρ+η := by
  have hlim : Tendsto (fun n => c+B*(a (m n)/a n)) atTop (𝓝 (c+B*ρ)) :=
    tendsto_const_nhds.add (hratio.const_mul B)
  filter_upwards [hinc, hm.eventually hg, ha.eventually_gt_atTop 0,
    hm.eventually (ha.eventually_gt_atTop 0),
    hlim.eventually_lt_const (show c+B*ρ < c+B*ρ+η by linarith)] with n hi hg' hn hm' hl
  have hb : g (m n) ≤ B*a (m n) := (div_le_iff₀ hm').mp hg'
  have hr : c*a n+B*a (m n) = (c+B*(a (m n)/a n))*a n := by
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne']
  have h : f n ≤ c*a n+B*a (m n) := by linarith
  rw [hr] at h
  exact ((div_le_iff₀ hn).mpr h).trans hl.le

theorem eventually_normalized_cross_ge (f g a : ℕ → ℝ) (m : ℕ → ℕ)
    (c B ρ : ℝ)
    (ha : Tendsto a atTop atTop) (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => a (m n)/a n) atTop (𝓝 ρ))
    (hinc : ∀ᶠ n : ℕ in atTop, c*a n ≤ f n - g (m n))
    (hg : ∀ᶠ n : ℕ in atTop, B ≤ g n/a n)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, c+B*ρ-η ≤ f n/a n := by
  have hi : ∀ᶠ n : ℕ in atTop, -f n - (-g (m n)) ≤ (-c)*a n := by
    filter_upwards [hinc] with n h
    linarith
  have hg' : ∀ᶠ n : ℕ in atTop, (-g n)/a n ≤ -B := by
    filter_upwards [hg] with n h
    simp only [neg_div]
    linarith
  filter_upwards [eventually_normalized_cross_le (fun n => -f n) (fun n => -g n) a m
    (-c) (-B) ρ ha hm hratio hi hg' η hη] with n h
  simp only [neg_div,neg_mul] at h
  linarith

/-- Four normalized restart bounds, whose predecessor scale ratios vanish as
the restart parameter grows, determine both endpoint limits. -/
theorem tendsto_endpoints_of_contracting_restarts
    (L R a : ℕ → ℝ) (m : ℕ → ℕ → ℕ) (ρ c : ℕ → ℝ)
    (K b : ℝ) (ha : Tendsto a atTop atTop)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 K))
    (hm : ∀ d, Tendsto (m d) atTop atTop)
    (hdown : ∀ d, ∀ᶠ n in atTop, m d n < n)
    (hratio : ∀ d, Tendsto (fun n => a (m d n)/a n) atTop (𝓝 (ρ d)))
    (hinc : ∀ d, ∀ δ > (0:ℝ), ∀ᶠ n in atTop,
      (c d-δ)*a n ≤ L n-L (m d n) ∧
      (c d+b-δ)*a n ≤ R n-L (m d n) ∧
      L n-R (m d n) ≤ (c d+δ)*a n ∧
      R n-R (m d n) ≤ (c d+b+δ)*a n) :
    Tendsto (fun n => L n/a n) atTop (𝓝 K) ∧
    Tendsto (fun n => R n/a n) atTop (𝓝 (K+b)) := by
  have hden : Tendsto (fun d => 1-ρ d) atTop (𝓝 (1:ℝ)) := by
    simpa using tendsto_const_nhds.sub hρ
  have hρlt : ∀ᶠ d in atTop, ρ d < 1 := hρ.eventually_lt_const (by norm_num)
  have bounds (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ d in atTop,
      K-δ-δ-δ < (c d-δ)/(1-ρ d)-δ ∧
      (c d+b+δ)/(1-ρ d)+δ < K+b+δ+δ+δ ∧
      c d+δ+((c d+b+δ)/(1-ρ d)+δ)*ρ d+δ < K+δ+δ+δ ∧
      K+b-δ-δ-δ < c d+b-δ+((c d-δ)/(1-ρ d)-δ)*ρ d-δ := by
    have hcd : Tendsto (fun d => c d-δ) atTop (𝓝 (K-δ)) := hc.sub tendsto_const_nhds
    have hcb : Tendsto (fun d => c d+b) atTop (𝓝 (K+b)) := hc.add tendsto_const_nhds
    have hcplus : Tendsto (fun d => c d+δ) atTop (𝓝 (K+δ)) := hc.add tendsto_const_nhds
    have hcbplus : Tendsto (fun d => c d+b+δ) atTop (𝓝 (K+b+δ)) := hcb.add tendsto_const_nhds
    have hcbminus : Tendsto (fun d => c d+b-δ) atTop (𝓝 (K+b-δ)) := hcb.sub tendsto_const_nhds
    have hlo : Tendsto (fun d => (c d-δ)/(1-ρ d)-δ) atTop (𝓝 ((K-δ)/1-δ)) :=
      (hcd.div hden one_ne_zero).sub tendsto_const_nhds
    have hhi : Tendsto (fun d => (c d+b+δ)/(1-ρ d)+δ) atTop (𝓝 ((K+b+δ)/1+δ)) :=
      (hcbplus.div hden one_ne_zero).add tendsto_const_nhds
    have hcrossHi : Tendsto (fun d => c d+δ+((c d+b+δ)/(1-ρ d)+δ)*ρ d+δ) atTop
        (𝓝 (K+δ+((K+b+δ)/1+δ)*0+δ)) :=
      (hcplus.add (hhi.mul hρ)).add tendsto_const_nhds
    have hcrossLo : Tendsto (fun d => c d+b-δ+((c d-δ)/(1-ρ d)-δ)*ρ d-δ) atTop
        (𝓝 (K+b-δ+((K-δ)/1-δ)*0-δ)) :=
      (hcbminus.add (hlo.mul hρ)).sub tendsto_const_nhds
    simp only [div_one,mul_zero,add_zero] at hlo hhi hcrossHi hcrossLo
    filter_upwards [hlo.eventually (Ioi_mem_nhds (show K-δ-δ-δ < K-δ-δ by linarith)),
      hhi.eventually_lt_const (show K+b+δ+δ < K+b+δ+δ+δ by linarith),
      hcrossHi.eventually_lt_const (show K+δ+δ < K+δ+δ+δ by linarith),
      hcrossLo.eventually (Ioi_mem_nhds (show K+b-δ-δ-δ < K+b-δ-δ by linarith))] with d h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  have close (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      K-ε < L n/a n ∧ L n/a n < K+ε ∧
      K+b-ε < R n/a n ∧ R n/a n < K+b+ε := by
    let δ := ε/4
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨d,hd,h1,h2,h3,h4⟩ := (hρlt.and (bounds δ hδ)).exists
    have hi := hinc d δ hδ
    have hL := eventually_normalized_ge_of_contracting_increment L a (m d) (c d-δ) (ρ d)
      hd ha (hdown d) (hratio d) (hi.mono fun _ h => h.1) δ hδ
    have hR := eventually_normalized_le_of_contracting_increment R a (m d) (c d+b+δ) (ρ d)
      hd ha (hdown d) (hratio d) (hi.mono fun _ h => h.2.2.2) δ hδ
    have hL' := eventually_normalized_cross_le L R a (m d) (c d+δ)
      ((c d+b+δ)/(1-ρ d)+δ) (ρ d) ha (hm d) (hratio d) (hi.mono fun _ h => h.2.2.1) hR δ hδ
    have hR' := eventually_normalized_cross_ge R L a (m d) (c d+b-δ)
      ((c d-δ)/(1-ρ d)-δ) (ρ d) ha (hm d) (hratio d) (hi.mono fun _ h => h.2.1) hL δ hδ
    filter_upwards [hL,hR,hL',hR'] with n hl hr hl' hr'
    dsimp [δ] at h1 h2 h3 h4 hl hr hl' hr'
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (close ε hε)
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq,abs_lt]
    obtain ⟨h1,h2,_,_⟩ := hN n hn
    constructor <;> linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (close ε hε)
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq,abs_lt]
    obtain ⟨_,_,h3,h4⟩ := hN n hn
    constructor <;> linarith

end BranchProc.Asymptotics
