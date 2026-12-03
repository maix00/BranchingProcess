module

public import BranchProc.MeasureTheory.Selection.NSelection.CountingMeasure
public import BranchProc.Combinatorics.Selection.NSelection.Matching.ByRank
public import Mathlib.Tactic.FunProp

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Selection.NSelection

namespace BranchingProcessTest.SelectionCountingMeasure

private theorem constant_lowerFinite :
    IsLowerFiniteBy (fun _ : ℕ => (0 : ℝ)) Set.univ := by
  intro p _
  have hset : {q : ℕ | q ∈ Set.univ ∧
      valueKey (fun _ : ℕ => (0 : ℝ)) q ≤ valueKey (fun _ : ℕ => (0 : ℝ)) p} =
        Set.Iic p := by
    ext q
    simp [valueKey, Prod.Lex.le_iff]
  rw [hset]
  exact Set.finite_Iic p

-- Infinite candidate multiplicity and a finite two-particle population can
-- have the same first-two measure, even though their total masses differ.
example : selectedCountingMeasure 2 (fun (_ : Unit) (_ : Fin 2) => (0 : ℝ))
      (fun _ => Set.univ) () =
    selectedCountingMeasure 2 (fun (_ : Unit) (_ : ℕ) => (0 : ℝ))
      (fun _ => Set.univ) () := by
  apply selectedCountingMeasure_eq_of_cappedThresholdCounts
  · intro p _; exact Set.toFinite _
  · exact constant_lowerFinite
  · intro a
    by_cases h : (0 : ℝ) ≤ a
    · simp [h, Set.encard_univ]
    · simp [h]

-- A selection smaller than capacity is legal; the rank-matching theorem no
-- longer demands that both populations have size N.
example : let value : Fin 2 → ℝ := fun _ => 0
    let selected := selectFirstNFromSetTotalized 5 (fun _ : Unit => value)
      (fun _ => Set.univ) ()
    (selected.filter fun p => value p ≤ 0).card = 2 := by
  dsimp only
  have hspec := selectFirstNFromSetTotalized_spec 5
    (fun (_ : Unit) (_ : Fin 2) => (0 : ℝ)) (fun _ => Set.univ) ()
    (by intro p _; exact Set.toFinite _)
  have h := hspec.encard_filter_eq_min 0
  norm_num [Set.encard_univ] at h
  simpa using (Nat.cast_injective (R := ℕ∞) h)

-- No parents/children: the same observable is zero, with no repaired offspring.
example (N : ℕ) : selectedCountingMeasure N (fun (_ : Unit) (_ : ℕ) => (0 : ℝ))
    (fun _ => ∅) () = 0 := by
  have hg : IsLowerFiniteBy (fun _ : ℕ => (0 : ℝ)) ∅ := by
    intro p hp; exact False.elim hp
  have hs := selectFirstNFromSetTotalized_spec N
    (fun (_ : Unit) (_ : ℕ) => (0 : ℝ)) (fun _ => ∅) () hg
  have he : selectFirstNFromSetTotalized N
      (fun (_ : Unit) (_ : ℕ) => (0 : ℝ)) (fun _ => ∅) () = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hs.subset hp
  simp [selectedCountingMeasure, he]

private def pairValue (x : ℝ × ℝ) (b : Bool) : ℝ := if b then x.1 else x.2

-- A genuine change of fresh input coordinates: their law need not itself be
-- symmetric, but swapping the two candidates preserves the selected measure.
example (μ : Measure (ℝ × ℝ)) (N : ℕ) :
    (μ.map Prod.swap).map (selectedCountingMeasure N pairValue (fun _ => Set.univ)) =
      μ.map (selectedCountingMeasure N pairValue (fun _ => Set.univ)) := by
  apply selectedCountingMeasure_map_eq μ Prod.swap (by fun_prop) N pairValue
    (fun _ => Set.univ) measurable_const
  · intro b
    cases b <;> simp only [pairValue, Bool.false_eq_true, ite_false, ite_true]
    · exact measurable_snd
    · exact measurable_fst
  · filter_upwards [] with x
    constructor <;> intro b _ <;> exact Set.toFinite _
  · filter_upwards [] with x
    intro a
    let e : {b : Bool // b ∈ Set.univ ∧ pairValue x b ≤ a} ≃
        {b : Bool // b ∈ Set.univ ∧ pairValue x.swap b ≤ a} :=
      { toFun := fun b => ⟨!b, Set.mem_univ _, by
          cases hb : b.val <;> simpa [pairValue, hb] using b.property.2⟩
        invFun := fun b => ⟨!b, Set.mem_univ _, by
          cases hb : b.val <;> simpa [pairValue, hb] using b.property.2⟩
        left_inv := fun b => Subtype.ext (Bool.not_not b)
        right_inv := fun b => Subtype.ext (Bool.not_not b) }
    exact congrArg (min (N : ℕ∞)) (Set.encard_congr e)

#print axioms BranchProc.Combinatorics.Selection.NSelection.IsFirstNBy.encard_filter_eq_min
#print axioms BranchProc.Combinatorics.Selection.NSelection.IsFirstNBy.filter_card_eq_of_cappedThresholdCounts
#print axioms BranchProc.Combinatorics.Selection.NSelection.IsFirstNBy.countingMeasure_eq_of_cappedThresholdCounts
#print axioms BranchProc.Combinatorics.Selection.NSelection.selectedCountingMeasure
#print axioms BranchProc.Combinatorics.Selection.NSelection.measurable_selectedCountingMeasure
#print axioms BranchProc.Combinatorics.Selection.NSelection.selectedCountingMeasure_eq_of_cappedThresholdCounts
#print axioms BranchProc.Combinatorics.Selection.NSelection.selectedCountingMeasure_map_eq
#print axioms BranchProc.Combinatorics.Selection.NSelection.firstNBy_orderKey_thresholdCounts_eq_of_bijectivePartnerSets

end BranchingProcessTest.SelectionCountingMeasure
