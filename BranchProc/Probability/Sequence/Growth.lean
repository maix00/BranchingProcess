/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace BranchProc

/-!
# Growth of identically distributed integrable observations

## Public declarations

In `ProbabilityTheory`:

* `ae_eventually_abs_le_mul_nat_of_identDistrib`: if `X_n` have the same law
  and `X_0` is integrable, `|X_n|≤εn` eventually a.s. for each `ε>0`.
* `ae_eventually_abs_le_exp_mul_nat_of_integrable_logPlus`: an integrable
  `log⁺|Y_0|` and identical marginal laws imply `|Y_n|≤exp(εn)` eventually a.s.

Neither result assumes independence. They use Mathlib's integrable tail-sum
bound and first Borel–Cantelli lemma, rather than a second proof of either.
The logarithmic consequence is the subexponential-family-growth input to
Russell Lyons, *A Simple Path to Biggins' Martingale Convergence for Branching
Random Walk* (1997), p. 5, corrected version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. The stronger independence in that
branching application is unnecessary for these growth bounds themselves.
-/

@[expose] public section
namespace ProbabilityTheory
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.Filter
open scoped _root_.ENNReal _root_.Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
set_option backward.isDefEq.respectTransparency false

/-- Integrability plus identical marginal laws gives eventual linear bounds
with any positive slope. Independence is not needed. -/
theorem ae_eventually_abs_le_mul_nat_of_identDistrib
    {X : ℕ → Ω → ℝ} (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hX : Integrable (X 0) μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |X n ω| ≤ ε * (n : ℝ) := by
  let : MeasureSpace Ω := { toMeasurableSpace := mΩ, volume := μ }
  let Y n ω := |X n ω| / ε
  have hi n : IdentDistrib (Y n) (Y 0) μ μ :=
    (hident n).comp (show Measurable (fun x : ℝ => |x| / ε) from by fun_prop)
  have hs : (∑' n : ℕ, μ {ω | Y n ω ∈ Set.Ioi (n : ℝ)}) < ∞ := by
    have ht := tsum_prob_mem_Ioi_lt_top (hX.abs.div_const ε)
      (show 0 ≤ Y 0 from fun ω => div_nonneg (abs_nonneg _) hε.le)
    convert ht using 2
    ext n
    exact (hi n).measure_mem_eq measurableSet_Ioi
  filter_upwards [ae_eventually_notMem hs.ne] with ω hω
  filter_upwards [hω] with n hn
  exact (div_le_iff₀ hε).mp (not_lt.mp hn) |>.trans_eq (mul_comm _ _)

/-- A finite positive logarithmic moment gives subexponential magnitude for
identically distributed observations, even with arbitrary dependence. -/
theorem ae_eventually_abs_le_exp_mul_nat_of_integrable_logPlus
    {Y : ℕ → Ω → ℝ} (hident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hlog : Integrable (fun ω => max (Real.log |Y 0 ω|) 0) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |Y n ω| ≤ Real.exp (ε * (n : ℝ)) := by
  have hi n : IdentDistrib (fun ω => max (Real.log |Y n ω|) 0)
      (fun ω => max (Real.log |Y 0 ω|) 0) μ μ :=
    (hident n).comp (show Measurable (fun x : ℝ => max (Real.log |x|) 0) from by fun_prop)
  filter_upwards [ae_eventually_abs_le_mul_nat_of_identDistrib hi hlog hε] with ω hω
  filter_upwards [hω] with n hn
  apply Real.le_exp_of_log_le
  exact (le_max_left _ _).trans ((le_abs_self _).trans hn)

end ProbabilityTheory
