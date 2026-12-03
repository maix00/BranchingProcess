/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Sequence.Growth
public import BranchProc.Analysis.Asymptotics.Sequence.Exponential.Series

namespace BranchProc

/-!
# Random exponentially discounted series

## Public declarations

* `BranchProc.ProbabilityTheory.ae_summable_exp_mul_of_negative_slope_of_integrable_logPlus`:
  if `S_n/n→a<0` a.s. and `Y_n` have identical marginal laws with integrable
  `log⁺|Y_0|`, then `∑ exp(S_n)Y_n` is absolutely convergent a.s.
* `BranchProc.ProbabilityTheory.ae_summable_exp_sum_mul_of_negative_mean` derives the
  slope condition from Mathlib’s SLLN for pairwise independent identically
  distributed increments of negative mean; amplitudes may depend on them.

The slope-based theorem needs no independence. The negative-mean corollary
requires pairwise independence only for increments; amplitude dependence and
dependence between amplitudes and increments are unrestricted.
This is the summability input to Russell Lyons, *A Simple Path to Biggins'
Martingale Convergence for Branching Random Walk* (1997), p. 5, corrected version
of 20 April 2012, https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. The actual conditional sibling-immigration identity and its UI application
are proved in `Spine/LocalBias/Density/{Immigration,UniformIntegrability}`
by applying these sequence results to the existing biased tree law.
-/

@[expose] public section
namespace ProbabilityTheory
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An a.s. negative slope discounts identically distributed logarithmically
integrable amplitudes into a summable series. No independence is needed. -/
theorem ae_summable_exp_mul_of_negative_slope_of_integrable_logPlus
    {S Y : ℕ → Ω → ℝ} {a : ℝ} (ha : a < 0)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun n => S n ω / (n : ℝ)) atTop (𝓝 a))
    (hident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hlog : Integrable (fun ω => max (Real.log |Y 0 ω|) 0) μ) :
    ∀ᵐ ω ∂μ, Summable (fun n => Real.exp (S n ω) * Y n ω) := by
  have hb : 0 < -a / 2 := by linarith
  filter_upwards [hS, ae_eventually_abs_le_exp_mul_nat_of_integrable_logPlus
    hident hlog hb] with ω hSω hYω
  exact Asymptotics.summable_exp_mul_of_slope_gap (by linarith) hSω hYω

/-- Pairwise independent identically distributed integrable increments with
negative mean give an exponentially discounted summable amplitude series.
The amplitudes need not be independent of one another or of the increments. -/
theorem ae_summable_exp_sum_mul_of_negative_mean
    {X Y : ℕ → Ω → ℝ}
    (hX : Integrable (X 0) μ)
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hidentX : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : (∫ ω, X 0 ω ∂μ) < 0)
    (hidentY : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hlog : Integrable (fun ω => max (Real.log |Y 0 ω|) 0) μ) :
    ∀ᵐ ω ∂μ, Summable (fun n => Real.exp (∑ i ∈ Finset.range n, X i ω) * Y n ω) := by
  apply ae_summable_exp_mul_of_negative_slope_of_integrable_logPlus hmean
    (Y := Y) (S := fun n ω => ∑ i ∈ Finset.range n, X i ω) _ hidentY hlog
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    strong_law_ae X hX hindep hidentX

end ProbabilityTheory
