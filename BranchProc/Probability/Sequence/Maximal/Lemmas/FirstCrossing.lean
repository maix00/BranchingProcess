/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Normed.Group.Basic

namespace BranchProc

/-!
# Finite first-crossing cells

## Internal proof declarations

- `BranchProc.ProbabilityTheory.Maximal.firstCrossingCell` is the strict first-crossing
  event at a fixed index.
- `BranchProc.ProbabilityTheory.Maximal.prefixCrossingSet` is its finite-prefix coordinate set.
- `BranchProc.ProbabilityTheory.Maximal.measurableSet_prefixCrossingSet` and
  `BranchProc.ProbabilityTheory.Maximal.preimage_prefixCrossingSet` express each cell as
  a measurable prefix event.
- `BranchProc.ProbabilityTheory.Maximal.pairwiseDisjoint_firstCrossingCell` and
  `BranchProc.ProbabilityTheory.Maximal.iUnion_firstCrossingCell` partition the maximum
  event into these cells.

These are shared proof support for the finite Ottaviani and two-excursion
inequalities, not a second public stopping-time interface.
-/

open _root_.MeasureTheory _root_.Set

namespace ProbabilityTheory.Maximal

variable {I Ω E : Type*} [LinearOrder I]
  [NormedAddCommGroup E]

def firstCrossingCell (Y : I → Ω → E) (a : ℝ) (i : I) : Set Ω :=
  {ω | a < ‖Y i ω‖ ∧ ∀ j < i, ‖Y j ω‖ ≤ a}

def prefixCrossingSet (E : Type*) [NormedAddCommGroup E] (a : ℝ) (i : I) :
    Set (Iic i → E) :=
  {v | a < ‖v ⟨i, le_rfl⟩‖ ∧ ∀ j : Iic i, j.val < i → ‖v j‖ ≤ a}

lemma measurableSet_prefixCrossingSet [Fintype I] [MeasurableSpace E] [OpensMeasurableSpace E]
    (a : ℝ) (i : I) : MeasurableSet (prefixCrossingSet E a i) := by
  change MeasurableSet ({v : Iic i → E | a < ‖v ⟨i, le_rfl⟩‖} ∩
    {v | ∀ j : Iic i, j.val < i → ‖v j‖ ≤ a})
  apply (measurableSet_lt measurable_const
    ((measurable_pi_apply (⟨i, le_rfl⟩ : Iic i)).norm)).inter
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  by_cases hj : j.val < i
  · simp only [hj, true_implies]
    exact measurableSet_le (measurable_pi_apply j |>.norm) measurable_const
  · simp only [hj, false_implies]
    exact MeasurableSet.univ

lemma preimage_prefixCrossingSet (Y : I → Ω → E) (a : ℝ) (i : I) :
    (fun ω (j : Iic i) => Y j ω) ⁻¹' prefixCrossingSet E a i =
      firstCrossingCell Y a i := by
  ext ω
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr Iff.rfl
  constructor
  · intro h j hj
    exact h ⟨j, hj.le⟩ hj
  · intro h j hj
    exact h j hj

lemma pairwiseDisjoint_firstCrossingCell (Y : I → Ω → E) (a : ℝ) :
    Pairwise (fun i j => Disjoint (firstCrossingCell Y a i) (firstCrossingCell Y a j)) := by
  intro i j hij
  apply disjoint_left.2
  intro ω hi hj
  obtain hlt | hlt := lt_or_gt_of_ne hij
  · exact (not_lt_of_ge (hj.2 i hlt)) hi.1
  · exact (not_lt_of_ge (hi.2 j hlt)) hj.1

lemma iUnion_firstCrossingCell [Fintype I] (Y : I → Ω → E) (a : ℝ) :
    (⋃ i, firstCrossingCell Y a i) = {ω | ∃ i, a < ‖Y i ω‖} := by
  classical
  ext ω
  constructor
  · intro hω
    obtain ⟨i, hi⟩ := mem_iUnion.1 hω
    exact ⟨i, hi.1⟩
  · rintro ⟨i, hi⟩
    let s := Finset.univ.filter (fun j => a < ‖Y j ω‖)
    have hs : s.Nonempty := ⟨i, by simp [s, hi]⟩
    refine mem_iUnion.2 ⟨s.min' hs, ?_, ?_⟩
    · exact (Finset.mem_filter.1 (Finset.min'_mem s hs)).2
    · intro j hj
      by_contra h
      have hmem : j ∈ s := by simp [s, not_le.1 h]
      exact (not_le_of_gt hj) (Finset.min'_le s j hmem)

end ProbabilityTheory.Maximal
