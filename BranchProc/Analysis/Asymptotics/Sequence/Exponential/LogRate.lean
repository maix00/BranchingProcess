/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace BranchProc

/-!
# Logarithmic rates from exponential bounds

## Public declarations

- `BranchProc.Asymptotics.tendsto_mul_log_of_eventually_exp_bounds`:
  if r is eventually positive and for every d<L<e eventually
  exp(d/r) ≤ p ≤ exp(e/r), then p has a positive finite real value
  eventually and r log(p) → L. No limit assumption on r is needed.

This is an elementary order squeeze. It applies to extended nonnegative
values, so neither finiteness nor positivity of p is an extra input.
-/

@[expose] public section
namespace Asymptotics
open _root_.Filter
open scoped _root_.Topology _root_.ENNReal

/-- Matching exponential bounds imply positivity and the normalized logarithmic
limit. Finiteness follows from any one of the upper bounds. -/
theorem tendsto_mul_log_of_eventually_exp_bounds
    {I : Type*} {l : Filter I} {r : I → ℝ} {p : I → ℝ≥0∞} {L : ℝ}
    (hr : ∀ᶠ n in l, 0 < r n)
    (hlower : ∀ D < L, ∀ᶠ n in l, ENNReal.ofReal (Real.exp (D / r n)) ≤ p n)
    (hupper : ∀ D > L, ∀ᶠ n in l, p n ≤ ENNReal.ofReal (Real.exp (D / r n))) :
    (∀ᶠ n in l, 0 < (p n).toReal) ∧
      Tendsto (fun n => r n * Real.log (p n).toReal) l (𝓝 L) := by
  have hfinite : ∀ᶠ n in l, p n ≠ ⊤ := by
    filter_upwards [hupper (L + 1) (by linarith)] with n hn
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn
  have hpositive : ∀ᶠ n in l, 0 < (p n).toReal := by
    filter_upwards [hlower (L - 1) (by linarith), hfinite] with n hn hf
    exact ENNReal.toReal_pos_iff.mpr
      ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hn, lt_top_iff_ne_top.mpr hf⟩
  refine ⟨hpositive, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hb
    obtain ⟨D, hbD, hDL⟩ := exists_between hb
    filter_upwards [hlower D hDL, hpositive, hfinite, hr] with n hn hp hf hrn
    have hreal := ENNReal.toReal_mono hf hn
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
    have hlog := (Real.le_log_iff_exp_le hp).2 hreal
    have hnorm := mul_le_mul_of_nonneg_left hlog hrn.le
    rw [mul_div_cancel₀ _ hrn.ne'] at hnorm
    exact hbD.trans_le hnorm
  · intro b hb
    obtain ⟨D, hLD, hDb⟩ := exists_between hb
    filter_upwards [hupper D hLD, hpositive, hr] with n hn hp hrn
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
    have hlog := (Real.log_le_iff_le_exp hp).2 hreal
    have hnorm := mul_le_mul_of_nonneg_left hlog hrn.le
    rw [mul_div_cancel₀ _ hrn.ne'] at hnorm
    exact hnorm.trans_lt hDb

end Asymptotics
end
