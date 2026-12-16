/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.RootIndexed
import BranchProc.Combinatorics.UlamHarris.Relation
import BranchProc.Combinatorics.BranchingWalk.Step.Measurability

namespace BranchProc
/-!
# Joint measurability of a parameterized root-indexed population

For $m$ roots indexed by `Fin m`, let `initial : Fin m → ℝ` and let the
root-indexed step field be sampled as part of the input. This module defines
the totalized first-$N$ population and its leftmost endpoint as functions of
both inputs, and proves that these functions are measurable at each finite
generation.

## Public declarations

- `measurable_observedPositionAtGeneration_withInitialPosition` proves joint
  measurability of the generation position \(x_u\) in the initial vector and field.
- `measurable_selectedPopulationTotalized_withInitialPosition` proves joint
  measurability of \(Z_n^N\) from any fixed finite set of initial roots.

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationWithParameter`
  maps an initial position vector and root-indexed field to the totalized
  first-$N$ population at generation $n$.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.measurable_selectedPopulationWithParameter`
  proves joint measurability of this finite-generation population map.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationEndpointWithParameter`
  gives the minimum observed position of that population, with value $0$ when
  it is empty.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.measurable_selectedPopulationEndpointWithParameter`
  proves joint measurability of the endpoint map.
-/

@[expose] public section

open _root_.MeasureTheory

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk

attribute [local instance] Classical.propDecidable Classical.decEq

noncomputable def selectedPopulationWithParameter
    (m N n : ℕ)
    [DecidableEq (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)] :
    ((Fin m → ℝ) × RootIndexed.StepField (Fin m) ℕ ℝ) →
      Finset (RootIndexed.TreeNode (Fin m) ℕ) :=
  fun p => RootIndexed.selectedPopulationTotalized N Finset.univ p.1 id id n p.2

/-- The position observable is jointly measurable in the initial positions and step field. -/
theorem measurable_observedPositionAtGeneration_withInitialPosition
    {Root α : Type*} (n : ℕ)
    (q : RootIndexed.TreeNode Root α) :
    Measurable (fun p : (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
      RootIndexed.observedPositionAtGeneration p.1 id id n p.2 q) := by
  classical
  let F := RootIndexed.stepFiltration (Root := Root) (α := α) (X := ℝ)
  by_cases hdepth : q.2.length = n
  · have hdisp : Measurable (fun field : RootIndexed.StepField Root α ℝ =>
        Combinatorics.Branching.displaceWith (fun x : ℝ => x)
          (field q.1) [] q.2) := by
      have h := RootIndexed.displace_measurable (fun x : ℝ => x) measurable_id
        q.1 [] q.2 n (by simp [hdepth])
      exact h.mono (F.le n) le_rfl
    have hdisp' : Measurable (fun p :
        (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
          Combinatorics.Branching.displaceWith (fun x : ℝ => x)
            (p.2 q.1) [] q.2) := hdisp.comp measurable_snd
    have hinitial : Measurable (fun p :
        (Root → ℝ) × RootIndexed.StepField Root α ℝ => p.1 q.1) :=
      (measurable_pi_apply q.1).comp measurable_fst
    change Measurable (fun p :
      (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
      RootIndexed.positionAtGeneration p.1 id n q.1 q.2 p.2)
    simp only [RootIndexed.positionAtGeneration, hdepth, ite_eq_left,
      RootIndexed.position]
    exact hinitial.add hdisp'
  · change Measurable (fun p :
      (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
      RootIndexed.positionAtGeneration p.1 id n q.1 q.2 p.2)
    simp [RootIndexed.positionAtGeneration, hdepth]

private lemma measurable_childrenAtGenerationWithParameter
    {Root α : Type*} (n : ℕ)
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (parents : ((Root → ℝ) × RootIndexed.StepField Root α ℝ) →
      Finset (RootIndexed.TreeNode Root α))
    (hparents : Measurable parents) :
    Measurable (fun p : (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
      Combinatorics.Branching.Population.childrenAtGeneration n (parents p) p.2) := by
  classical
  rw [measurable_set_iff]
  intro q
  by_cases hdepth : q.2.length = n + 1
  · have hnonempty : q.2 ≠ [] := by
      intro h
      simp [h] at hdepth
    let j := q.2.getLast hnonempty
    have hlast : q.2.getLast? = some j :=
      List.getLast?_eq_some_getLast hnonempty
    have hparent : Measurable (fun p :
        (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
          RootIndexed.parent q ∈ parents p) :=
      (measurable_finset_mem (RootIndexed.parent q)).comp hparents
    have hmark : Measurable (fun p :
        (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
          p.2 (RootIndexed.parent q).1 (RootIndexed.parent q).2) :=
      (measurable_pi_apply (RootIndexed.parent q).2).comp
        ((measurable_pi_apply (RootIndexed.parent q).1).comp measurable_snd)
    have hsurvive : MeasurableSet {p :
        (Root → ℝ) × RootIndexed.StepField Root α ℝ |
          survive (p.2 (RootIndexed.parent q).1 (RootIndexed.parent q).2) j} :=
      (survive_measurableSet j).preimage hmark
    change Measurable (fun p :
        (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
          q ∈ Combinatorics.Branching.Population.childrenAtGeneration n (parents p) p.2)
    simp only [Combinatorics.Branching.Population.childrenAtGeneration, Set.mem_ofPred_eq, hdepth, hlast]
    simp only [true_and]
    exact hparent.and (measurableSet_setOfPred.mp hsurvive)
  · change Measurable (fun p :
      (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
        q ∈ Combinatorics.Branching.Population.childrenAtGeneration n (parents p) p.2)
    simp [Combinatorics.Branching.Population.childrenAtGeneration, Set.mem_ofPred_eq, hdepth]

/-- The totalized selected population is measurable jointly in its initial
position vector and the pre-sampled field, at every finite generation. -/
theorem measurable_selectedPopulationTotalizedWithCapacity_withInitialPosition
    {Root α : Type*} (C : ℕ → ℕ) (roots : Finset Root)
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [treeOrder : LinearOrder (RootIndexed.TreeNode Root α)] :
    ∀ n, Measurable (fun sample : (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
      RootIndexed.selectedPopulationTotalizedWithCapacity C roots sample.1 id id n sample.2) := by
  letI : LinearOrder (RootIndexed.TreeNode Root α) := treeOrder
  letI : Preorder (RootIndexed.TreeNode Root α) := treeOrder.toPreorder
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      let parents := fun sample : (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
        RootIndexed.selectedPopulationTotalizedWithCapacity C roots sample.1 id id n sample.2
      have hchildren := measurable_childrenAtGenerationWithParameter
        n parents ih
      let value : ((Root → ℝ) × RootIndexed.StepField Root α ℝ) →
          RootIndexed.TreeNode Root α → ℝ := fun p =>
        RootIndexed.observedPositionAtGeneration p.1 id id (n + 1) p.2
      have hvalue (q : RootIndexed.TreeNode Root α) :
          Measurable (fun p : (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
            value p q) := by
        simpa [value] using measurable_observedPositionAtGeneration_withInitialPosition (n + 1) q
      have hkey (p q : RootIndexed.TreeNode Root α) : Measurable
          (fun x : (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
            valueKey (value x) q < valueKey (value x) p) := by
        exact @Combinatorics.Selection.NSelection.measurable_valueKey_lt
          ((Root → ℝ) × RootIndexed.StepField Root α ℝ)
          (RootIndexed.TreeNode Root α) ℝ _ _ _ _ _ _ _ _ treeOrder
          value hvalue p q
      have hselected :=
        @Combinatorics.Selection.NSelection.measurable_selectFirstNFromSetTotalized
        ((Root → ℝ) × RootIndexed.StepField Root α ℝ)
        (RootIndexed.TreeNode Root α) ℝ inferInstance inferInstance
        treeOrder inferInstance (C (n+1)) value
        (fun x => Combinatorics.Branching.Population.childrenAtGeneration n (parents x) x.2)
        hchildren hkey
      change Measurable (fun p :
        (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
        Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized (C (n+1))
          (fun p => RootIndexed.observedPositionAtGeneration p.1 id id
            (n + 1) p.2)
          (fun p => Combinatorics.Branching.Population.childrenAtGeneration n
            (RootIndexed.selectedPopulationTotalizedWithCapacity C roots
              p.1 id id n p.2) p.2) p)
      exact hselected

/-- The totalized selected population is measurable jointly in its initial
position vector and the pre-sampled field, at every finite generation. -/
theorem measurable_selectedPopulationTotalized_withInitialPosition
    {Root α : Type*} (N : ℕ) (roots : Finset Root)
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [treeOrder : LinearOrder (RootIndexed.TreeNode Root α)] :
    ∀ n, Measurable (fun sample : (Root → ℝ) × RootIndexed.StepField Root α ℝ =>
      RootIndexed.selectedPopulationTotalized N roots sample.1 id id n sample.2) :=
  measurable_selectedPopulationTotalizedWithCapacity_withInitialPosition (fun _ => N) roots

theorem measurable_selectedPopulationWithParameter
    (m N : ℕ)
    [MeasurableSpace (RootIndexed.TreeNode (Fin m) ℕ)]
    [Countable (RootIndexed.TreeNode (Fin m) ℕ)]
    [DecidableEq (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)] :
    ∀ n, Measurable (selectedPopulationWithParameter m N n) :=
  measurable_selectedPopulationTotalized_withInitialPosition N Finset.univ

/-- The leftmost position in a totalized selected population, set to zero
when the selected set is empty. This endpoint is measurable jointly in the
initial position vector and the pre-sampled field. -/
noncomputable def selectedPopulationEndpointWithParameter
    (m N n : ℕ)
    [DecidableEq (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (p : (Fin m → ℝ) × RootIndexed.StepField (Fin m) ℕ ℝ) : ℝ := by
  classical
  let population := selectedPopulationWithParameter m N n p
  let value := RootIndexed.observedPositionAtGeneration p.1 id id n p.2
  exact if h : population.Nonempty then population.inf' h value else 0

theorem measurable_selectedPopulationEndpointWithParameter
    (m N n : ℕ)
    [MeasurableSpace (RootIndexed.TreeNode (Fin m) ℕ)]
    [Countable (RootIndexed.TreeNode (Fin m) ℕ)]
    [DecidableEq (RootIndexed.TreeNode (Fin m) ℕ)]
    [treeOrder : LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)] :
    Measurable (selectedPopulationEndpointWithParameter m N n) := by
  classical
  letI : LinearOrder (RootIndexed.TreeNode (Fin m) ℕ) := treeOrder
  letI : Preorder (RootIndexed.TreeNode (Fin m) ℕ) := treeOrder.toPreorder
  let population := selectedPopulationWithParameter m N n
  let value : ((Fin m → ℝ) × RootIndexed.StepField (Fin m) ℕ ℝ) →
      RootIndexed.TreeNode (Fin m) ℕ → ℝ := fun p =>
        RootIndexed.observedPositionAtGeneration p.1 id id n p.2
  have hpopulation : Measurable population :=
    measurable_selectedPopulationWithParameter m N _
  have hvalue (q : RootIndexed.TreeNode (Fin m) ℕ) :
      Measurable (fun p : (Fin m → ℝ) × RootIndexed.StepField (Fin m) ℕ ℝ =>
        value p q) := by
    simpa [value] using measurable_observedPositionAtGeneration_withInitialPosition n q
  apply measurable_of_Iic
  intro x
  have hbelow : {p | selectedPopulationEndpointWithParameter m N n p ≤ x} =
      (⋃ q : RootIndexed.TreeNode (Fin m) ℕ,
        {p | q ∈ population p ∧ value p q ≤ x}) ∪
      (if 0 ≤ x then {p | population p = ∅} else ∅) := by
    ext p
    change selectedPopulationEndpointWithParameter m N n p ≤ x ↔ _
    by_cases hne : (population p).Nonempty
    · have hnotEmpty : population p ≠ ∅ := hne.ne_empty
      rw [show selectedPopulationEndpointWithParameter m N n p =
        (population p).inf' hne (value p) by
          simp [selectedPopulationEndpointWithParameter, population, value, hne]]
      simp [Finset.inf'_le_iff, hnotEmpty, Set.mem_iUnion]
    · have hempty : population p = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [selectedPopulationEndpointWithParameter, population, value, hempty]
  change MeasurableSet
    {p : (Fin m → ℝ) × RootIndexed.StepField (Fin m) ℕ ℝ |
      selectedPopulationEndpointWithParameter m N n p ≤ x}
  rw [hbelow]
  have hterms : MeasurableSet
      (⋃ q : RootIndexed.TreeNode (Fin m) ℕ,
        {p : (Fin m → ℝ) × RootIndexed.StepField (Fin m) ℕ ℝ |
          q ∈ population p ∧ value p q ≤ x}) := by
    apply MeasurableSet.iUnion
    intro q
    have hmem : MeasurableSet
        {p : (Fin m → ℝ) × RootIndexed.StepField (Fin m) ℕ ℝ |
          q ∈ population p} := hpopulation (measurableSet_mem_finset q)
    have hvalueBelow : MeasurableSet
        {p : (Fin m → ℝ) × RootIndexed.StepField (Fin m) ℕ ℝ |
          value p q ≤ x} := measurableSet_Iic.preimage (hvalue q)
    exact hmem.inter hvalueBelow
  have hempty : MeasurableSet
      {p : (Fin m → ℝ) × RootIndexed.StepField (Fin m) ℕ ℝ |
        population p = ∅} := hpopulation (measurableSet_singleton ∅)
  by_cases hx : 0 ≤ x
  · simp only [ite_eq_left hx]
    exact hterms.union hempty
  · simp only [ite_eq_right hx]
    exact hterms.union MeasurableSet.empty

end ProbabilityTheory.BranchingRandomWalk.RootIndexed
