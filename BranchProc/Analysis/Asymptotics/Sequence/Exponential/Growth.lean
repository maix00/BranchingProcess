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
# Large amplitudes dominate exponential decay

## Public declarations

* `BranchProc.Asymptotics.limsup_mul_eq_top_of_log_rate_gap`: finite positive `R_n`
  with eventual `log R_n ≥ an`, and `log⁺Y_n > cn` infinitely often, satisfy
  `limsup R_n Y_n = ∞` when `c>0` and `a+c>0`.

No independence, moments, convergence of logarithmic slopes or finiteness
assumption on `Y_n` is required. The proof compares the product on the repeated
large-amplitude indices with an exponentially increasing deterministic sequence.
-/

@[expose] public section
namespace Asymptotics
open _root_.Asymptotics
open _root_.Filter
open scoped _root_.ENNReal _root_.Topology
set_option backward.isDefEq.respectTransparency false

/-- A positive combined exponential rate on infinitely many indices makes
products unbounded in limsup, even if the amplitude is otherwise arbitrary. -/
theorem limsup_mul_eq_top_of_log_rate_gap {R Y : ℕ → ℝ≥0∞} {a c : ℝ}
    (hc : 0 < c) (hgap : 0 < a + c)
    (hpos : ∀ n, R n ≠ 0) (hfin : ∀ n, R n ≠ ∞)
    (hR : ∀ᶠ (n : ℕ) in atTop, a * (n : ℝ) ≤ Real.log (R n).toReal)
    (hY : ∃ᶠ (n : ℕ) in atTop, c * (n : ℝ) < max (Real.log (Y n).toReal) 0) :
    limsup (fun n => R n * Y n) atTop = ∞ := by
  have hcomp : ∃ᶠ (n : ℕ) in atTop,
      ENNReal.ofReal (Real.exp ((a+c) * (n : ℝ))) ≤ R n * Y n := by
    apply (hY.and_eventually hR).mono
    rintro n ⟨hy, hr⟩
    have hcn : 0 ≤ c * (n : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg n)
    have hlog : c * (n : ℝ) < Real.log (Y n).toReal :=
      (lt_max_iff.mp hy).resolve_right (not_lt.mpr hcn)
    have hyp : 0 < (Y n).toReal := by
      apply lt_of_le_of_ne ENNReal.toReal_nonneg
      intro he
      rw [← he, Real.log_zero] at hlog
      exact (not_lt.mpr hcn) hlog
    have hrp := ENNReal.toReal_pos (hpos n) (hfin n)
    have he : Real.exp ((a+c) * (n : ℝ)) ≤ (R n).toReal * (Y n).toReal := by
      calc
        _ ≤ Real.exp (Real.log (R n).toReal + Real.log (Y n).toReal) := by
          apply Real.exp_le_exp.mpr
          nlinarith
        _ = _ := by rw [Real.exp_add, Real.exp_log hrp, Real.exp_log hyp]
    calc
      _ ≤ ENNReal.ofReal ((R n).toReal * (Y n).toReal) := ENNReal.ofReal_le_ofReal he
      _ = ENNReal.ofReal (R n).toReal * ENNReal.ofReal (Y n).toReal :=
        ENNReal.ofReal_mul ENNReal.toReal_nonneg
      _ ≤ _ := mul_le_mul ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le zero_le zero_le
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp ((a+c) * (n : ℝ))))
      atTop (𝓝 ∞) := ENNReal.tendsto_ofReal_atTop.comp
    (Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hgap).mpr
      tendsto_natCast_atTop_atTop))
  by_contra hn
  obtain ⟨b, hb, hbfin⟩ := exists_between (lt_top_iff_ne_top.mpr hn)
  have he : ∀ᶠ n in atTop, R n * Y n < b := eventually_lt_of_limsup_lt hb
  have ht' : ∀ᶠ (n : ℕ) in atTop,
      b < ENNReal.ofReal (Real.exp ((a+c) * (n : ℝ))) :=
    ht.eventually (Ioi_mem_nhds hbfin)
  obtain ⟨n, hle, hlt, hgt⟩ := (hcomp.and_eventually (he.and ht')).exists
  exact (not_lt_of_ge hle) (hlt.trans hgt)

end Asymptotics
