/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.Real

namespace BranchProc

/-!
# Finite exceptional observations with prescribed marginal laws

## Public declarations

- `BranchProc.ProbabilityTheory.measureReal_exists_mem_finset_le_of_hasLaw`:
  for finitely many observations with laws `ν_i`,
  `P(∃i∈I, X_i∈B_i) ≤ ∑_(i∈I) ν_i(B_i)`. Independence, identical laws,
  real-valued observations and moments are unnecessary.
- `BranchProc.ProbabilityTheory.measureReal_sub_sum_le_inter_all_of_hasLaw`:
  under a finite ambient measure, every event `A` satisfies
  `P(A)-∑_(i∈I)ν_i(B_i) ≤ P(A ∩ {∀i∈I, X_i∉B_i})`, uniformly in `A`.

This is the finite-union step used on individual return blocks in B. Mallein,
“N-branching random walk with α-stable spine,” arXiv:1503.03762v2, Lemma 2.6,
p. 6, immediately after (2.8). Its scale-free form keeps the block length
and the original mark threshold separate.
-/

@[expose] public section
namespace ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory

/-- A union bound using only the finitely many prescribed marginals. -/
theorem measureReal_exists_mem_finset_le_of_hasLaw
    {ι Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {X : ι → Ω → E} {ν : ι → Measure E}
    (indices : Finset ι) (hX : ∀ i ∈ indices, HasLaw (X i) (ν i) P)
    (bad : ι → Set E) (hbad : ∀ i ∈ indices, MeasurableSet (bad i)) :
    P.real {ω | ∃ i ∈ indices, X i ω ∈ bad i} ≤ ∑ i ∈ indices, (ν i).real (bad i) := by
  have he : {ω | ∃ i ∈ indices, X i ω ∈ bad i} =
      ⋃ i ∈ indices, {ω | X i ω ∈ bad i} := by ext ω; simp
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i hi => (hX i hi).measureReal_eq (hbad i hi)

/-- Discarding finitely many exceptional observations loses at most their
summed marginal probabilities, for every event with arbitrary dependence. -/
theorem measureReal_sub_sum_le_inter_all_of_hasLaw
    {ι Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → E} {ν : ι → Measure E}
    (indices : Finset ι) (hX : ∀ i ∈ indices, HasLaw (X i) (ν i) P)
    (bad : ι → Set E) (hbad : ∀ i ∈ indices, MeasurableSet (bad i)) (A : Set Ω) :
    P.real A - ∑ i ∈ indices, (ν i).real (bad i) ≤
      P.real (A ∩ {ω | ∀ i ∈ indices, X i ω ∉ bad i}) := by
  have hcover : A ⊆ (A ∩ {ω | ∀ i ∈ indices, X i ω ∉ bad i}) ∪
      {ω | ∃ i ∈ indices, X i ω ∈ bad i} := by
    intro ω hω
    by_cases h : ∀ i ∈ indices, X i ω ∉ bad i
    · exact Or.inl ⟨hω, h⟩
    · exact Or.inr (by simpa only [Set.mem_ofPred_eq, not_forall, exists_prop, not_not] using h)
  have h := (measureReal_mono (μ := P) hcover).trans (measureReal_union_le _ _)
  have he := measureReal_exists_mem_finset_le_of_hasLaw indices hX bad hbad
  linarith

end ProbabilityTheory

end
