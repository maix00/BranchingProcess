/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import BranchProc.Probability.BranchingProcess.Offspring.Count
import BranchProc.Combinatorics.BranchingWalk.Step.Ordering.Monotone
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Growth

/-!
# Diameter bound: Split

## Internal proof declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.exists_positive_slot_one_cutoff`:
  For a sibling-closed supercritical offspring law, some finite cutoff R gives positive
  probability of a surviving slot-one child below R.

Proof support for B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.3, pp.13–14, in the reflected left-selection convention.
-/

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingProcess
open scoped _root_.ENNReal

lemma exists_positive_slot_one_cutoff (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hsibling : ∀ᵐ ξ ∂μ, Step.IsSiblingClosed ξ)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ) :
    ∃ R : ℕ, 0 < μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ (R : ℝ)} := by
  have hsplit := Offspring.measure_pos_childCount_ge_two_of_expectedChildCount_gt_one μ hsuper
  have hdom : μ Offspring.offspringSplitSet ≤ μ {ξ | survive ξ 1} := by
    apply measure_mono_ae
    filter_upwards [hsibling] with ξ hξ
    intro hx
    rw [Offspring.offspringSplitSet_eq_nontrivialSupport] at hx
    obtain ⟨i,j,hij,hi,hj⟩ := hx
    by_cases h1i : 1 ≤ i
    · exact hξ.survive_of_le h1i hi
    · exact hξ.survive_of_le (by omega : 1 ≤ j) hj
  have hpos : 0 < μ {ξ | survive ξ 1} := hsplit.trans_le hdom
  have hcover : {ξ : Step ℕ ℝ | survive ξ 1} ⊆
      ⋃ R : ℕ, {ξ | survive ξ 1 ∧ value' ξ 1 ≤ (R : ℝ)} := by
    intro ξ hξ
    obtain ⟨R,hR⟩ := exists_nat_gt (value' ξ 1)
    exact Set.mem_iUnion.mpr ⟨R,hξ,hR.le⟩
  obtain ⟨R,hR⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (ne_of_gt (hpos.trans_le (measure_mono hcover)))
  exact ⟨R,ENNReal.toReal_pos (ne_of_gt hR) (measure_ne_top _ _)⟩

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
