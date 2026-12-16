/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Lower-tail concentration of independent sums

## Public declarations

* `measure_sum_le_half_mean_of_pairwise_indep`: For pairwise independent square-integrable summands, P(S ≤ mE[X]/2) ≤ m E[X²]/(mE[X]/2)².

* `measure_iid_nonnegative_sum_le_half_mean`: An exponential lower-tail bound from the first two moments, for iid nonnegative summands.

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

private theorem exp_neg_le_one_sub_add_square {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x^2 := by
  have hpos : 0 < 1 + x := by linarith
  calc
    Real.exp (-x) = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / (1+x) := one_div_le_one_div_of_le hpos (by simpa [add_comm] using Real.add_one_le_exp x)
    _ ≤ 1 - x + x^2 := by
      apply (div_le_iff₀ hpos).mpr
      nlinarith [pow_nonneg hx 3]

private theorem mgf_neg_le_of_secondMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (h0 : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hI : Integrable X μ)
    (h2 : Integrable (fun ω => (X ω)^2) μ) {t : ℝ} (ht : 0 ≤ t) :
    mgf X μ (-t) ≤ Real.exp (-(t * ∫ ω, X ω ∂μ) +
        t^2 * ∫ ω, (X ω)^2 ∂μ) := by
  have he : Integrable (fun ω => Real.exp ((-t)*X ω)) μ := by
    apply Integrable.of_bound ((hX.const_mul (-t)).exp).aestronglyMeasurable 1
    filter_upwards [h0] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hω)
  have hp : Integrable (fun ω => 1 - t*X ω + t^2*(X ω)^2) μ :=
    ((integrable_const 1).sub (hI.const_mul t)).add (h2.const_mul (t^2))
  calc
    mgf X μ (-t) ≤ ∫ ω, (1 - t*X ω + t^2*(X ω)^2) ∂μ := by
      apply integral_mono_ae he hp
      filter_upwards [h0] with ω hω
      rw [neg_mul]
      simpa only [mul_pow] using exp_neg_le_one_sub_add_square (mul_nonneg ht hω)
    _ = 1 - t * (∫ ω, X ω ∂μ) + t^2 * (∫ ω, (X ω)^2 ∂μ) := by
      have ha : Integrable (fun ω => (1 : ℝ) - t*X ω) μ :=
        (integrable_const 1).sub (hI.const_mul t)
      calc
        (∫ ω, (1 - t*X ω + t^2*(X ω)^2) ∂μ) =
            (∫ ω, (1 - t*X ω) ∂μ) + ∫ ω, t^2*(X ω)^2 ∂μ :=
          integral_add ha (h2.const_mul (t^2))
        _ = _ := by
          have hs : (∫ ω, (1 - t*X ω) ∂μ) = (∫ _ : Ω, (1 : ℝ) ∂μ) - ∫ ω, t*X ω ∂μ :=
            integral_sub (integrable_const 1) (hI.const_mul t)
          rw [hs]
          simp [integral_const_mul]
    _ ≤ _ := by
      linarith [Real.add_one_le_exp (-(t * ∫ ω, X ω ∂μ) + t^2 * ∫ ω, (X ω)^2 ∂μ)]

/-- The negative exponential transform needs only the first two moments. -/
theorem measure_iid_nonnegative_sum_le_half_mean
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (A : Finset ι) (j : ι) (hj : j ∈ A)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hident : ∀ i ∈ A, ∀ k ∈ A, IdentDistrib (X i) (X k) μ μ)
    (hnonneg : ∀ i ω, 0 ≤ X i ω)
    (hI : Integrable (X j) μ) (h2 : Integrable (fun ω => (X j ω)^2) μ)
    (m s : ℝ) (hm : 0 < m) (hs : 0 < s)
    (hmean : m ≤ ∫ ω, X j ω ∂μ) (hsecond : (∫ ω, (X j ω)^2 ∂μ) ≤ s) :
    μ {ω | (∑ i ∈ A, X i ω) ≤ (A.card : ℝ)*m/2} ≤
      ENNReal.ofReal (Real.exp (-((A.card : ℝ)*m^2/(16*s)))) := by
  let t := m/(4*s)
  have ht : 0 < t := div_pos hm (by positivity)
  let total : Ω → ℝ := fun ω => ∑ i ∈ A, X i ω
  have htotal : Measurable total := Finset.measurable_sum _ fun i _ => hX i
  have hsum : (∑ i ∈ A, X i) = total := by
    funext ω
    simp [total, Finset.sum_apply]
  have hg : mgf total μ (-t) = mgf (X j) μ (-t)^A.card := by
    rw [← hsum]
    exact mgf_sum_of_identDistrib (X := X) (s := A) (j := j) hX hindep hident hj (-t)
  have hsingle : mgf (X j) μ (-t) ≤ Real.exp (-t*m+t^2*s) := by
    apply (mgf_neg_le_of_secondMoment (hX j) (ae_of_all μ (hnonneg j)) hI h2 ht.le).trans
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hmean ht.le,
      mul_le_mul_of_nonneg_left hsecond (sq_nonneg t)]
  have hg' : mgf total μ (-t) ≤ Real.exp ((A.card : ℝ)*(-t*m+t^2*s)) := by
    rw [hg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ mgf_nonneg hsingle A.card
  have hExp : Integrable (fun ω => Real.exp (-t * total ω)) μ := by
    apply Integrable.of_bound ((htotal.const_mul (-t)).exp).aestronglyMeasurable 1
    apply ae_of_all μ
    intro ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
      (Finset.sum_nonneg fun i _ => hnonneg i ω))
  have htail := measure_le_le_exp_mul_mgf (X := total) (μ := μ) (t := -t)
    ((A.card : ℝ)*m/2) (neg_nonpos.mpr ht.le) hExp
  let E := {ω | total ω ≤ (A.card : ℝ)*m/2}
  have hh : μ.real E ≤ Real.exp (-((A.card : ℝ)*m^2/(16*s))) := by
    calc
      _ ≤ Real.exp (t*((A.card : ℝ)*m/2)) * mgf total μ (-t) := by
        simpa only [neg_mul, neg_neg, E] using htail
      _ ≤ Real.exp (t*((A.card : ℝ)*m/2)) * Real.exp ((A.card : ℝ)*(-t*m+t^2*s)) :=
        mul_le_mul_of_nonneg_left hg' (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        dsimp [t]
        field_simp
        ring
  exact (ENNReal.ofReal_toReal (measure_ne_top μ E)).symm.le.trans
    (ENNReal.ofReal_le_ofReal hh)

end BranchProc.ProbabilityTheory
