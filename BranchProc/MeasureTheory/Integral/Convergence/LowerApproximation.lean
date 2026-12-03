/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

namespace BranchProc

/-!
# First-moment convergence from a common lower approximation

## Public declarations

* `BranchProc.MeasureTheory.tendsto_eLpNorm_one_of_lower_approximation`: if integrable real
  functions `X_n` and `X` have convergent means, and `0 ≤ A_n ≤ min X_n X`
  almost everywhere with `A_n → X` almost everywhere, then `X_n → X` in `L¹`.
  The measure is arbitrary; monotonicity of the approximations is unnecessary.

This is the lower-approximation form of the nonnegative Scheffé argument.
It is the analytic limiting step in Biggins–Kyprianou, *Measure change in
multitype branching* (2004), Lemmas 14.3–14.4, pp. 578–579,
DOI 10.1239/aap/1086957585, without tree or martingale hypotheses.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace MeasureTheory
open _root_.MeasureTheory
open _root_.Filter
open scoped _root_.Topology _root_.ENNReal

/-- A common nonnegative lower approximation and convergence of the means
imply `L¹` convergence. No probability, filtration or monotonicity is required. -/
theorem tendsto_eLpNorm_one_of_lower_approximation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X A : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ n, Integrable (X n) μ) (hY : Integrable Y μ)
    (hA : ∀ n, AEStronglyMeasurable (A n) μ)
    (hbelow : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ A n ω ∧ A n ω ≤ X n ω ∧ A n ω ≤ Y ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 (Y ω)))
    (hmean : Tendsto (fun n => ∫ ω, X n ω ∂μ) atTop (𝓝 (∫ ω, Y ω ∂μ))) :
    Tendsto (fun n => eLpNorm (X n - Y) 1 μ) atTop (𝓝 0) := by
  have hbound n : ∀ᵐ ω ∂μ, ‖A n ω‖ ≤ Y ω := by
    filter_upwards [hbelow n] with ω hω
    simpa only [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2.2
  have hiA n : Integrable (A n) μ := hY.mono' (hA n) (hbound n)
  have hIA := tendsto_integral_of_dominated_convergence Y hA hY hbound hlim
  have hupper : Tendsto (fun n => (∫ ω, X n ω ∂μ) + (∫ ω, Y ω ∂μ) -
      2 * ∫ ω, A n ω ∂μ) atTop (𝓝 0) := by
    have h := (hmean.add (tendsto_const_nhds (x := ∫ ω, Y ω ∂μ))).sub
      (hIA.const_mul 2)
    have he : (∫ ω, Y ω ∂μ) + (∫ ω, Y ω ∂μ) - 2 * (∫ ω, Y ω ∂μ) = 0 := by ring
    rwa [he] at h
  have hnorm : Tendsto (fun n => ∫ ω, ‖X n ω - Y ω‖ ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg fun ω => norm_nonneg _) _ hupper
    intro n
    have h := integral_mono_ae ((hX n).sub hY).norm
      (((hX n).add hY).sub ((hiA n).const_mul 2)) ?_
    · change (∫ ω, ‖X n ω - Y ω‖ ∂μ) ≤
        ∫ ω, ((X n + Y) - fun ω => 2 * A n ω) ω ∂μ at h
      simp only [Pi.sub_apply] at h
      rw [integral_sub ((hX n).add hY) ((hiA n).const_mul 2)] at h
      simp only [Pi.add_apply] at h
      rw [integral_add (hX n) hY, integral_const_mul] at h
      exact h
    · filter_upwards [hbelow n] with ω hω
      change |X n ω - Y ω| ≤ X n ω + Y ω - 2 * A n ω
      rw [abs_le]
      constructor <;> linarith [hω.2.1, hω.2.2]
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  simp only [ENNReal.ofReal_zero] at ht
  exact ht.congr (fun n => by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hX n).sub hY).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm ((hX n).sub hY)]
    rfl)

end MeasureTheory
