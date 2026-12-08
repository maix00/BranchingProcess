/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Lower-tail concentration of independent sums

## Public declarations

* `measure_sum_le_half_mean_of_pairwise_indep`: For pairwise independent square-integrable summands, P(S ≤ mE[X]/2) ≤ m E[X²]/(mE[X]/2)².

The Chebyshev bound for a sum with common positive first moment and an upper bound on the second moments. Pairwise independence is sufficient.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace BranchProc.ProbabilityTheory

/-- Lower-tail concentration of the total count (not merely the number of
successful roots), from a common first moment and a bound on the second moment.
The pairwise independence hypothesis suffices. -/
theorem measure_sum_le_half_mean_of_pairwise_indep
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Finset ι) (hA : 0 < A.card) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ A, MemLp (X i) 2 μ)
    (hInd : Set.Pairwise ↑A (fun i j => IndepFun (X i) (X j) μ))
    (mean second : ℝ) (hmean : 0 < mean)
    (hfirst : ∀ i ∈ A, (∫ ω, X i ω ∂μ) = mean)
    (hsecond : ∀ i ∈ A, (∫ ω, (X i ω)^2 ∂μ) ≤ second) :
    μ {ω | (∑ i ∈ A, X i ω) ≤ (A.card : ℝ) * mean / 2} ≤
      ENNReal.ofReal ((A.card : ℝ) * second / ((A.card : ℝ) * mean / 2)^2) := by
  classical
  let S : Ω → ℝ := fun ω => ∑ i ∈ A, X i ω
  have hS : MemLp S 2 μ := memLp_finsetSum A hX
  have hSmean : (∫ ω, S ω ∂μ) = (A.card : ℝ) * mean := by
    dsimp [S]
    rw [integral_finsetSum A (fun i hi => (hX i hi).integrable (by norm_num))]
    rw [Finset.sum_congr rfl hfirst]
    simp
  have hSVar : variance S μ ≤ (A.card : ℝ) * second := by
    have heq : S = ∑ i ∈ A, X i := by ext ω; simp [S]
    rw [heq, IndepFun.variance_sum hX hInd]
    calc
      _ ≤ ∑ i ∈ A, second := Finset.sum_le_sum fun i hi =>
        (variance_le_expectation_sq (hX i hi).aestronglyMeasurable).trans
          (by simpa only [Pi.pow_apply] using hsecond i hi)
      _ = _ := by simp
  have hc : 0 < (A.card : ℝ) * mean / 2 := by positivity
  refine (measure_mono ?_).trans ((meas_ge_le_variance_div_sq hS hc).trans ?_)
  · intro ω hω
    change S ω ≤ (A.card : ℝ) * mean / 2 at hω
    change (A.card : ℝ) * mean / 2 ≤ |S ω - ∫ x, S x ∂μ|
    rw [hSmean]
    exact le_abs.mpr (Or.inr (by linarith))
  · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hSVar (sq_nonneg _))

end BranchProc.ProbabilityTheory
