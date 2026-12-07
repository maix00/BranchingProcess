/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.Selection.NSelection.Mechanism.Infinite.Basic

namespace BranchProc

/-!
# Exact threshold counts after first-N selection

## Public declarations

- `IsFirstNBy.encard_filter_eq_min`: the number of selected values at most `a`
  is the minimum of capacity and the candidate threshold count in `ℕ∞`.
  No countability or finite-sublevel assumption is needed. Infinite families,
  infinitely many equal values, empty populations and zero capacity are included.
- `IsFirstNBy.filter_card_eq_of_cappedThresholdCounts`: equal capacity-capped candidate counts give
  equal selected counts, independently of the two label types and tie orders.
- `IsFirstNBy.value_le_of_le_encard`: at least `N` candidates with value at most
  `a` imply that every selected value is at most `a`, with no countability premise.
-/

@[expose] public section

namespace Combinatorics.Selection.NSelection

private theorem filter_card_eq_min_of_finite
    {ι Value : Type*} [LinearOrder ι] [LinearOrder Value]
    (N : ℕ) (value : ι → Value) (candidates : Set ι) (selected : Finset ι)
    (hselected : IsFirstNBy N value candidates selected) (a : Value)
    (hfinite : {q | q ∈ candidates ∧ value q ≤ a}.Finite) :
    (selected.filter fun q => value q ≤ a).card = min N hfinite.toFinset.card := by
  classical
  let retained := selectFirstNBy N value hfinite.toFinset
  have hsub (q) (hq : q ∈ retained) : q ∈ candidates ∧ value q ≤ a :=
    hfinite.mem_toFinset.mp (selectFirstNBy_subset N value hfinite.toFinset hq)
  have hc : retained.card = min N hfinite.toFinset.card := card_selectFirstNBy _ _ _
  have hf : retained.filter (fun q => value q ≤ a) = retained :=
    Finset.filter_eq_self.mpr fun q hq => (hsub q hq).2
  apply le_antisymm
  · apply le_min
    · exact (Finset.card_filter_le _ _).trans hselected.card_le
    · apply Finset.card_le_card
      intro q hq
      exact hfinite.mem_toFinset.mpr
        ⟨hselected.subset (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  · have h := filter_card_le_filter_of_isFirstNBy N value candidates selected retained
      hselected (fun q hq => (hsub q hq).1) (hc.trans_le (min_le_left _ _)) a
    simpa only [hf, hc] using h

/-- Exact counts with extended cardinalities, including infinite threshold sets. -/
theorem IsFirstNBy.encard_filter_eq_min
    {ι Value : Type*} [LinearOrder ι] [LinearOrder Value]
    {N : ℕ} {value : ι → Value} {candidates : Set ι} {selected : Finset ι}
    (hselected : IsFirstNBy N value candidates selected) (a : Value) :
    ((selected.filter fun q => value q ≤ a).card : ℕ∞) =
      min (N : ℕ∞) {q | q ∈ candidates ∧ value q ≤ a}.encard := by
  classical
  rcases ({q | q ∈ candidates ∧ value q ≤ a}).finite_or_infinite with hf | hi
  · rw [hf.encard_eq_coe_toFinset_card]
    rw [filter_card_eq_min_of_finite N value candidates selected hselected a hf]
    exact WithTop.coe_min N hf.toFinset.card
  · have hsub : {q | q ∈ candidates ∧ value q ≤ a} ⊆ candidates := fun _ hq => hq.1
    have hc : candidates.Infinite := hi.mono hsub
    have hbelow : selected.filter (fun q => value q ≤ a) = selected := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      by_contra h
      have ha : a < value p := lt_of_not_ge h
      have hsub : {q | q ∈ candidates ∧ value q ≤ a} ⊆ (selected : Set ι) := by
        intro q hq
        apply hselected.lower p hp q hq.1
        change Prod.Lex (· < ·) (· < ·) (value q, q) (value p, p)
        exact Prod.Lex.left q p (lt_of_le_of_lt hq.2 ha)
      exact hi ((Finset.finite_toSet selected).subset hsub)
    rw [hbelow, hselected.card_infinite hc, hi.encard_eq, min_top_right]

/-- A full threshold count controls all selected values, including ties. -/
theorem IsFirstNBy.value_le_of_le_encard
    {ι Value : Type*} [LinearOrder ι] [LinearOrder Value]
    {N : ℕ} {value : ι → Value} {candidates : Set ι} {selected : Finset ι}
    (hselected : IsFirstNBy N value candidates selected) (a : Value)
    (hcount : (N : ℕ∞) ≤ {q | q ∈ candidates ∧ value q ≤ a}.encard)
    {q : ι} (hq : q ∈ selected) : value q ≤ a := by
  classical
  have hc := hselected.encard_filter_eq_min a
  rw [min_eq_left hcount] at hc
  have hcard : (selected.filter fun p => value p ≤ a).card = N := by
    exact_mod_cast hc
  have heq : selected.filter (fun p => value p ≤ a) = selected :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (hselected.card_le.trans_eq hcard.symm)
  rw [← heq] at hq
  exact (Finset.mem_filter.mp hq).2

/-- Only candidate threshold multiplicities matter, not tie-breaking labels. -/
theorem IsFirstNBy.filter_card_eq_of_cappedThresholdCounts
    {ι κ Value : Type*} [LinearOrder ι] [LinearOrder κ] [LinearOrder Value]
    {N : ℕ} {value : ι → Value} {other : κ → Value}
    {candidates : Set ι} {partners : Set κ} {selected : Finset ι} {chosen : Finset κ}
    (hselected : IsFirstNBy N value candidates selected)
    (hchosen : IsFirstNBy N other partners chosen)
    (hcounts : ∀ a, min (N : ℕ∞) {q | q ∈ candidates ∧ value q ≤ a}.encard =
      min (N : ℕ∞) {q | q ∈ partners ∧ other q ≤ a}.encard) (a : Value) :
    (selected.filter fun q => value q ≤ a).card =
      (chosen.filter fun q => other q ≤ a).card := by
  exact Nat.cast_injective (R := ℕ∞) (by
    rw [hselected.encard_filter_eq_min a, hchosen.encard_filter_eq_min a]
    exact hcounts a)

end Combinatorics.Selection.NSelection
