/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Run
public import BranchProc.Combinatorics.Selection.NSelection.Mechanism.Infinite.ThresholdCount

/-!
# Threshold counts in the actual ranked offspring transition

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.infiniteOffspringTransition_encard_filter_eq_min`:
  the number of selected coordinates at most a equals the minimum of capacity
  and the actual candidate threshold count, including infinite candidates and ties.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.infiniteOffspringTransition_count_bounded_children_ge`:
  finite valid child families below a give at least their capacity-capped total
  size among the actual selected coordinates.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.infiniteOffspringTransition_count_below_growth`:
  z parents below a and b of those having a second child below R yield at
  least min(N,z+b) selected coordinates below a+max(R,D), where D is the
  existing absolute slot-zero batch envelope.

The rank representation is transported to the existing generic first-N threshold
formula; the selection rule is unchanged. This is the counting step used for
bounded-family growth in B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 4.3, pp.13–14.
-/

@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.Selection.NSelection
open _root_.Set
attribute [local instance] Classical.propDecidable

/-- Exact threshold counts of the actual ranked transition, obtained from the
generic first-N theorem without changing the tie-breaking order. -/
theorem infiniteOffspringTransition_encard_filter_eq_min
    {N : ℕ} (position : Fin N → ℝ) (offspring : Fin N → Step ℕ ℝ)
    (hgood : IsGoodInfiniteOffspringBatch offspring) (a : ℝ) :
    ((Finset.univ.filter fun i => infiniteOffspringTransition position offspring hgood i ≤ a).card : ℕ∞) =
      min (N : ℕ∞) {q | q ∈ infiniteOffspringCandidates offspring ∧
        infiniteOffspringPosition position offspring q ≤ a}.encard := by
  classical
  let value := infiniteOffspringPosition position offspring
  let selected := infiniteOffspringFirstN position offspring hgood.finiteWeight
  have hcard : selected.card = N := infiniteOffspringFirstN_card position offspring hgood
  let f := selectedLabelAtRank value selected hcard
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    calc
      i.val = rankBy value selected (f i) := (selectedLabelAtRank_rank value selected hcard i).symm
      _ = rankBy value selected (f j) := congrArg _ hij
      _ = j.val := selectedLabelAtRank_rank value selected hcard j
  have himage : Finset.univ.image f = selected := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      exact selectedLabelAtRank_mem value selected hcard i
    · rw [Finset.card_image_of_injective _ hf]
      simpa only [Finset.card_univ,Fintype.card_fin] using hcard.le
  have hcounts : (Finset.univ.filter fun i =>
      infiniteOffspringTransition position offspring hgood i ≤ a).card =
      (selected.filter fun q => value q ≤ a).card := by
    rw [← himage,Finset.filter_image,Finset.card_image_of_injective _ hf]
    rfl
  rw [hcounts]
  exact (infiniteOffspringFirstN_spec position offspring hgood.finiteWeight).encard_filter_eq_min a

/-- Bounded child witnesses give a lower count for the same selected population;
parents without chosen witnesses need satisfy no position bound. -/
theorem infiniteOffspringTransition_count_bounded_children_ge
    {N : ℕ} (position : Fin N → ℝ) (offspring : Fin N → Step ℕ ℝ)
    (hgood : IsGoodInfiniteOffspringBatch offspring) (children : Fin N → Finset ℕ) (a : ℝ)
    (hsurvive : ∀ i j, j ∈ children i → survive (offspring i) j)
    (hbound : ∀ i j, j ∈ children i → position i + value' (offspring i) j ≤ a) :
    min (N : ℕ∞) (∑ i : Fin N, (children i).card : ℕ∞) ≤
      ((Finset.univ.filter fun i => infiniteOffspringTransition position offspring hgood i ≤ a).card : ℕ∞) := by
  rw [infiniteOffspringTransition_encard_filter_eq_min]
  exact min_le_min_left _
    (sum_card_le_encard_infiniteOffspringCandidates_below position offspring children a hsurvive hbound)

/-- One generation amplifies the number below a threshold by the number of
bounded splits among those same parents. Every parent keeps its slot-zero
candidate; no independence or ordering assumption is used. -/
theorem infiniteOffspringTransition_count_below_growth
    {N : ℕ} (hN : 0 < N) (position : Fin N → ℝ) (offspring : Fin N → Step ℕ ℝ)
    (hgood : IsGoodInfiniteOffspringBatch offspring)
    (hfirst : ∀ i, survive (offspring i) 0) (a R : ℝ) :
    min N ((Finset.univ.filter fun i => position i ≤ a).card +
      (Finset.univ.filter fun i => position i ≤ a ∧
        survive (offspring i) 1 ∧ value' (offspring i) 1 ≤ R).card) ≤
      (Finset.univ.filter fun i => infiniteOffspringTransition position offspring hgood i ≤
        a + max R (infiniteOffspringBatchSlotZeroNorm hN offspring)).card := by
  classical
  let split := fun i : Fin N => survive (offspring i) 1 ∧ value' (offspring i) 1 ≤ R
  let children := fun i : Fin N => if position i ≤ a then
    (if split i then ({0,1} : Finset ℕ) else {0}) else ∅
  have hs (i : Fin N) (j : ℕ) (hj : j ∈ children i) : survive (offspring i) j := by
    by_cases hi : position i ≤ a
    · by_cases hb : split i
      · simp only [children,ite_eq_left hi,ite_eq_left hb,Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact hfirst i
        · exact hb.1
      · have hj0 : j = 0 := by simpa [children,hi,hb] using hj
        subst j
        exact hfirst i
    · simp [children,hi] at hj
  have hbound (i : Fin N) (j : ℕ) (hj : j ∈ children i) :
      position i + value' (offspring i) j ≤
        a + max R (infiniteOffspringBatchSlotZeroNorm hN offspring) := by
    have hi : position i ≤ a := by
      by_contra h
      simp [children,h] at hj
    apply add_le_add hi
    by_cases hb : split i
    · simp only [children,ite_eq_left hi,ite_eq_left hb,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact (le_abs_self _).trans ((Finset.le_sup' (fun l => |value' (offspring l) 0|)
          (Finset.mem_univ i)).trans (le_max_right _ _))
      · exact hb.2.trans (le_max_left _ _)
    · have hj0 : j = 0 := by simpa [children,hi,hb] using hj
      subst j
      exact (le_abs_self _).trans ((Finset.le_sup' (fun l => |value' (offspring l) 0|)
        (Finset.mem_univ i)).trans (le_max_right _ _))
  have hcard : ∑ i : Fin N, (children i).card =
      (Finset.univ.filter fun i => position i ≤ a).card +
        (Finset.univ.filter fun i => position i ≤ a ∧ split i).card := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : position i ≤ a <;> by_cases hb : split i <;> simp [children,hi,hb]
  have h := infiniteOffspringTransition_count_bounded_children_ge position offspring hgood
    children (a + max R (infiniteOffspringBatchSlotZeroNorm hN offspring)) hs hbound
  simp only [← Nat.cast_sum,hcard] at h
  have hcast (x y : ℕ) : ((min x y : ℕ) : ℕ∞) = min (x : ℕ∞) (y : ℕ∞) := by
    by_cases hxy : x ≤ y
    · rw [min_eq_left hxy, min_eq_left (ENat.natCast_le_natCast.mpr hxy)]
    · have hyx := le_of_not_ge hxy
      rw [min_eq_right hyx, min_eq_right (ENat.natCast_le_natCast.mpr hyx)]
  apply ENat.natCast_le_natCast.mp
  rw [hcast]
  simpa only [split] using h

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
