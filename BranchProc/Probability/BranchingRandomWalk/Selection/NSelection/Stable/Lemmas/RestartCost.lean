/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# First-moment restart error at the stable clock

## Internal proof declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.tendsto_clock_restart_firstMoment_error`:
  if κ_N→∞, κ_N≤C(log N)² eventually and H_N=floor(λ log(N)κ_N), then
  κ_N[H_N M exp(−N^δ)+H_N N I exp(−γN)]→0 for δ,γ,λ>0.

This combines the actual bounded-offspring failure budget with the time
scale used in B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, §4.4, pp.18–19. Unlike the original Cauchy–Schwarz
budget, its constants involve only a one-sided first moment.
-/
section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas
open _root_.Filter
open scoped _root_.Topology

private lemma power_exp_zero {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    Tendsto (fun N : ℕ => (N : ℝ)^6 * Real.exp (-r*(N : ℝ)^δ)) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6/δ) r hr).comp
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop)
  apply hh.congr'
  filter_upwards [] with N
  simp only [Function.comp_def]
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  have he : δ*(6/δ)=(6 : ℝ) := by field_simp
  rw [he,Real.rpow_ofNat]
lemma tendsto_clock_restart_firstMoment_error {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop) {C lam δ γ M I : ℝ}
    (hC : 0 < C) (hlam : 0 < lam) (hδ : 0 < δ) (hγ : 0 < γ)
    (hbound : ∀ᶠ N : ℕ in atTop, κ N ≤ C*Real.log (N : ℝ)^2) :
    Tendsto (fun N : ℕ => κ N *
      ((⌊lam*(Real.log (N : ℝ)*κ N)⌋₊ : ℝ)*M*Real.exp (-(N : ℝ)^δ) +
        (⌊lam*(Real.log (N : ℝ)*κ N)⌋₊ : ℝ)*N*I*Real.exp (-γ*N))) atTop (𝓝 0) := by
  let H := fun N : ℕ => (⌊lam*(Real.log (N : ℝ)*κ N)⌋₊ : ℝ)
  have hcommon (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
      Tendsto (fun N : ℕ => κ N*H N*N*Real.exp (-r*(N : ℝ)^s)) atTop (𝓝 0) := by
    have hmajor : Tendsto (fun N : ℕ => lam*C^2*((N : ℝ)^6*Real.exp (-r*(N : ℝ)^s)))
        atTop (𝓝 0) := by simpa using (power_exp_zero hs hr).const_mul (lam*C^2)
    apply squeeze_zero' ?_ ?_ hmajor
    · filter_upwards [hκ.eventually_ge_atTop 0] with N hk
      dsimp [H]
      positivity
    · filter_upwards [hbound,hκ.eventually_ge_atTop 0,eventually_ge_atTop (1 : ℕ)] with N hb hk hn
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
      have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN
      have hLN : Real.log (N : ℝ) ≤ N := Real.log_le_self (Nat.cast_nonneg _)
      have hkN : κ N ≤ C*(N : ℝ)^2 := hb.trans (by gcongr)
      have hH : H N ≤ lam*C*(N : ℝ)^3 := by
        calc
          _ ≤ lam*(Real.log (N : ℝ)*κ N) := Nat.floor_le (by positivity)
          _ ≤ lam*((N : ℝ)*(C*(N : ℝ)^2)) := by gcongr
          _ = _ := by ring
      calc
        _ ≤ (C*(N : ℝ)^2)*(lam*C*(N : ℝ)^3)*N*Real.exp (-r*(N : ℝ)^s) := by gcongr
        _ = _ := by ring
  have hfirst : Tendsto (fun N : ℕ => κ N*H N*Real.exp (-(N : ℝ)^δ)) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ (by simpa using hcommon δ 1 hδ zero_lt_one)
    · filter_upwards [hκ.eventually_ge_atTop 0] with N hk
      dsimp [H]
      positivity
    · filter_upwards [hκ.eventually_ge_atTop 0,eventually_ge_atTop (1 : ℕ)] with N hk hn
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
      calc
        _ = κ N*H N*1*Real.exp (-(N : ℝ)^δ) := by ring
        _ ≤ κ N*H N*N*Real.exp (-(N : ℝ)^δ) := by gcongr
  have hsecond : Tendsto (fun N : ℕ => κ N*H N*N*Real.exp (-γ*N)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using hcommon 1 γ zero_lt_one hγ
  have ht : Tendsto (fun N : ℕ => (κ N*H N*Real.exp (-(N : ℝ)^δ))*M +
      (κ N*H N*N*Real.exp (-γ*N))*I) atTop (𝓝 0) := by
    simpa using (hfirst.mul_const M).add (hsecond.mul_const I)
  apply ht.congr'
  filter_upwards [] with N
  dsimp [H]
  ring


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas
