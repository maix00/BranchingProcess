/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Algebra.Order.Floor.Semiring

namespace BranchProc

/-!
# Discrete tail sums dominate nonnegative moments

## Public declarations

* `BranchProc.MeasureTheory.lintegral_ofReal_le_mul_tsum_tail`: for a measurable real `f`
  and `c>0`, `∫ f⁺ ≤ c ∑ₙ μ{cn<f}`. No finiteness assumption on the measure.
* `BranchProc.MeasureTheory.tsum_tail_eq_top_of_lintegral_eq_top`: an infinite positive
  first moment forces divergence of the discrete tail sum at every positive
  linear scale.

Counting the integers below `f/c` gives the bound; integration uses native
Tonelli and indicator integrals. This is the tail-sum input to the second
Borel–Cantelli argument, not another Borel–Cantelli proof.
-/

@[expose] public section
namespace MeasureTheory
open _root_.MeasureTheory
open scoped _root_.ENNReal _root_.BigOperators

/-- A discrete upper bound for the positive first moment, valid for any measure. -/
theorem lintegral_ofReal_le_mul_tsum_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ} (hf : Measurable f) {c : ℝ} (hc : 0 < c) :
    (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤
      ENNReal.ofReal c * ∑' n : ℕ, μ {ω | c * (n : ℝ) < f ω} := by
  classical
  let a (n : ℕ) (ω : Ω) : ℝ≥0∞ := if c * (n : ℝ) < f ω then 1 else 0
  have ha (n : ℕ) : Measurable (a n) :=
    measurable_const.ite (measurableSet_lt measurable_const hf) measurable_const
  have hb (ω : Ω) : ENNReal.ofReal (f ω) ≤ ENNReal.ofReal c * ∑' n, a n ω := by
    let k := ⌈f ω / c⌉₊
    have hk : f ω ≤ c * (k : ℝ) := by
      have hh := Nat.le_ceil (f ω / c)
      exact (div_le_iff₀ hc).mp hh |>.trans_eq (mul_comm _ _)
    have he : (∑ n ∈ Finset.range k, a n ω) = (k : ℝ≥0∞) := by
      have hh (n : ℕ) (hn : n ∈ Finset.range k) : c * (n : ℝ) < f ω := by
        have := (Nat.lt_ceil.mp (Finset.mem_range.mp hn) : (n : ℝ) < f ω / c)
        simpa only [mul_comm] using (lt_div_iff₀ hc).mp this
      calc
        _ = ∑ _n ∈ Finset.range k, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl (fun n hn => by simp [a, hh n hn])
        _ = _ := by simp
    calc
      _ ≤ ENNReal.ofReal (c * (k : ℝ)) := ENNReal.ofReal_le_ofReal hk
      _ = ENNReal.ofReal c * (k : ℝ≥0∞) := by rw [ENNReal.ofReal_mul hc.le]; simp
      _ = ENNReal.ofReal c * ∑ n ∈ Finset.range k, a n ω := by rw [he]
      _ ≤ _ := mul_le_mul le_rfl (sum_le_tsum (Finset.range k)) zero_le zero_le
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal c * ∑' n, a n ω ∂μ := lintegral_mono hb
    _ = ENNReal.ofReal c * ∑' n, ∫⁻ ω, a n ω ∂μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum (fun n => (ha n).aemeasurable)]
    _ = _ := by
      congr 1
      apply tsum_congr
      intro n
      exact lintegral_indicator_one (measurableSet_lt measurable_const hf)

/-- Infinite positive first moment gives infinite tail sum at every positive scale. -/
theorem tsum_tail_eq_top_of_lintegral_eq_top {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ} (hf : Measurable f)
    (hi : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) = ∞) {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, μ {ω | c * (n : ℝ) < f ω}) = ∞ := by
  have hh := lintegral_ofReal_le_mul_tsum_tail μ hf hc
  rw [hi, top_le_iff] at hh
  rcases ENNReal.mul_eq_top.mp hh with h | h
  · exact h.2
  · exact False.elim (ENNReal.ofReal_ne_top h.1)

end MeasureTheory
