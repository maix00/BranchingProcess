/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Step.Selection.Finite
public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.LeftLocalFiniteness
public import BranchProc.Combinatorics.BranchingWalk.Step.Count

/-!
# Thinning an offspring step by a certified finite selection

## Public declarations

* `restrictStep`: Restrict a step to its certified finite surviving slots.
* `restrictStep_survive_iff`: A restricted slot survives iff it belongs to the finite selection.
* `restrictStep_support`: The restricted support equals the selected finite set.
* `restrictStep_isLeftLocallyFinite`: A restricted real-valued step is left-locally finite.
* `restrictStep_childCount`: The restricted child count equals the selected cardinality.
* `restrictStep_measurable`: Measurable finite selection induces measurable restriction.
* `restrictStep_value'_eq`: Retained slot marks agree with the original step.
-/

@[expose] public section
open MeasureTheory
namespace BranchProc.Combinatorics.Branching.Step.FiniteSelection

noncomputable def restrictStep {α X : Type*} (S : Step.FiniteSelection α X)
    (ξ : Step α X) : Step α X := by
  classical
  exact fun i => if i ∈ S ξ then ξ i else none

theorem restrictStep_survive_iff {α X : Type*} (S : Step.FiniteSelection α X)
    (ξ : Step α X) (i : α) : survive (S.restrictStep ξ) i ↔ i ∈ S ξ := by
  classical
  rw [survive_iff_ne_none]
  change (if i ∈ S ξ then ξ i else none) ≠ none ↔ i ∈ S ξ
  by_cases h : i ∈ S ξ
  · simpa [h] using (survive_iff_ne_none ξ i).mp (S.mem_support ξ h)
  · simp [h]

theorem restrictStep_support {α X : Type*} (S : Step.FiniteSelection α X)
    (ξ : Step α X) : support (S.restrictStep ξ) = ↑(S ξ) := by
  ext i
  exact S.restrictStep_survive_iff ξ i

theorem restrictStep_isLeftLocallyFinite {α : Type*} (S : Step.FiniteSelection α ℝ)
    (ξ : Step α ℝ) : (S.restrictStep ξ).IsLeftLocallyFinite := by
  intro a
  exact (S ξ).finite_toSet.subset fun i hi => (S.restrictStep_survive_iff ξ i).1 hi.1

theorem restrictStep_childCount {α X : Type*} (S : Step.FiniteSelection α X)
    (ξ : Step α X) : (S.restrictStep ξ).childCount = (S ξ).card := by
  simp [Step.childCount, S.restrictStep_support]

theorem restrictStep_measurable {α X : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace X] (S : Step.FiniteSelection α X)
    (hS : Measurable S.select) : Measurable S.restrictStep := by
  classical
  apply Measurable.of_eval
  intro i
  have hkeep : MeasurableSet {ξ : Step α X | i ∈ S ξ} :=
    hS ((Set.to_countable {A : Finset α | i ∈ A}).measurableSet)
  change Measurable ({ξ : Step α X | i ∈ S ξ}.piecewise (fun ξ => ξ i) (fun _ => none))
  exact (measurable_pi_apply i).piecewise hkeep measurable_const

theorem restrictStep_value'_eq {α X : Type*} [Zero X] (S : Step.FiniteSelection α X)
    (ξ : Step α X) (i : α) (hi : survive (S.restrictStep ξ) i) :
    value' (S.restrictStep ξ) i = value' ξ i := by
  have h := (S.restrictStep_survive_iff ξ i).1 hi
  rw [value'_eq_getD,value'_eq_getD]
  simp [restrictStep,h]

end BranchProc.Combinatorics.Branching.Step.FiniteSelection
