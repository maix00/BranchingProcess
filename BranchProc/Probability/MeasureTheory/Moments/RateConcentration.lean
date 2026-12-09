/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.MeasureTheory.Moments.Concentration

/-!
# Lower-tail concentration below a fixed growth rate

## Public declarations

* `measure_sum_le_rate_of_pairwise_indep`: For m pairwise independent summands of mean a and second moment ≤ b, the probability of sum ≤ mr is ≤ b/(m(a-r)^2).
* `measure_adapted_badEvent_le_of_uniform`: A past-adapted countable choice preserves a uniform probability bound for independent future events.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace BranchProc.ProbabilityTheory

/-- Lower-tail concentration of the total count (not merely the number of
successful roots), from a common first moment and a bound on the second moment.
The pairwise independence hypothesis suffices. -/
theorem measure_sum_le_rate_of_pairwise_indep
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Finset ι) (hA : 0 < A.card) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ A, MemLp (X i) 2 μ)
    (hInd : Set.Pairwise ↑A (fun i j => IndepFun (X i) (X j) μ))
    (mean second rate : ℝ) (hrate : rate < mean)
    (hfirst : ∀ i ∈ A, (∫ ω, X i ω ∂μ) = mean)
    (hsecond : ∀ i ∈ A, (∫ ω, (X i ω)^2 ∂μ) ≤ second) :
    μ {ω | (∑ i ∈ A, X i ω) ≤ (A.card : ℝ) * rate} ≤
      ENNReal.ofReal ((A.card : ℝ) * second / ((A.card : ℝ) * (mean-rate))^2) := by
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
  have hc : 0 < (A.card : ℝ) * (mean-rate) :=
    mul_pos (by exact_mod_cast hA) (sub_pos.mpr hrate)
  refine (measure_mono ?_).trans ((meas_ge_le_variance_div_sq hS hc).trans ?_)
  · intro ω hω
    change S ω ≤ (A.card : ℝ) * rate at hω
    change (A.card : ℝ) * (mean-rate) ≤ |S ω - ∫ x, S x ∂μ|
    rw [hSmean]
    exact le_abs.mpr (Or.inr (by linarith))
  · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hSVar (sq_nonneg _))

end BranchProc.ProbabilityTheory

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace BranchProc.ProbabilityTheory

/-- Uniform conditional failure bounds transfer to an adapted countable
partition when the corresponding future events are independent of each cell. -/
theorem measure_adapted_badEvent_le_of_uniform
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ι) (bad : ι → Set Ω) (c : ℝ≥0∞)
    (hcell : ∀ a, MeasurableSet {ω | f ω = a})
    (hfactor : ∀ a, μ ({ω | f ω = a} ∩ bad a) = μ {ω | f ω = a} * μ (bad a))
    (hbound : ∀ a, μ (bad a) ≤ c) :
    μ {ω | ω ∈ bad (f ω)} ≤ c := by
  have heq : {ω | ω ∈ bad (f ω)} = ⋃ a, {ω | f ω = a} ∩ bad a := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨f ω,rfl,h⟩
    · rintro ⟨a,ha,h⟩
      simpa [ha] using h
  have hdisj : Pairwise (fun a b : ι => Disjoint {ω | f ω = a} {ω | f ω = b}) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro ω ha hb
    exact hab (ha.symm.trans hb)
  have hcover : (⋃ a : ι, {ω | f ω = a}) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
    exact ⟨f ω,rfl⟩
  have hsum : (∑' a : ι, μ {ω | f ω = a}) = 1 := by
    rw [← measure_iUnion hdisj hcell,hcover,measure_univ]
  rw [heq]
  calc
    _ ≤ ∑' a : ι, μ ({ω | f ω = a} ∩ bad a) := measure_iUnion_le _
    _ = ∑' a : ι, μ {ω | f ω = a} * μ (bad a) := tsum_congr hfactor
    _ ≤ ∑' a : ι, μ {ω | f ω = a} * c :=
      tsum_le_tsum (fun a => by gcongr; exact hbound a)
    _ = c := by rw [ENNReal.tsum_mul_right,hsum,one_mul]


end BranchProc.ProbabilityTheory
