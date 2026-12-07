/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Restarted.Basic

namespace BranchProc

/-!
# First-N specifications on installed stages

## Internal proof declarations

- `installedFirstN_spec_ae` proves that almost surely the slice of each
  installed successor field is the first $N$ of its candidate children.
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

/-- Lower finiteness on the original field transfers to the installed field,
which has the same law. -/
lemma installedFirstNWithCapacity_spec_ae
    {Root α : Type*} [Countable α]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initialPosition : Root → ℝ)
    (admissible : ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root) μ, ∀ k,
      IsLowerFiniteBy
        (RootIndexed.observedPositionAtGeneration initialPosition id id (k + 1) field)
        (Combinatorics.Branching.Population.childrenAtGeneration k
          (RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initialPosition id id k field) field))
    (selectedBRWPopulation : RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α ℝ) Root α ℝ
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := ℝ))
      RootIndexed.StepField.left)
    (hselectedBRWPopulationFiniteSlices : selectedBRWPopulation.FiniteSlices) :
    ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ, ∀ k,
      IsFirstNBy (capacity (k + 1))
        (RootIndexed.observedPositionAtGeneration initialPosition id id (k + 1)
          (RootIndexed.restartedRealPositionSelectedBRWFieldWithCapacity capacity roots initialPosition id
            (hselectedBRWPopulationFiniteSlices.toFinset) (k + 1) field))
        (Combinatorics.Branching.Population.childrenAtGeneration k
          (RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initialPosition id id k
            (RootIndexed.restartedRealPositionSelectedBRWFieldWithCapacity capacity roots initialPosition id
              (hselectedBRWPopulationFiniteSlices.toFinset) (k + 1) field))
          (RootIndexed.restartedRealPositionSelectedBRWFieldWithCapacity capacity roots initialPosition id
            (hselectedBRWPopulationFiniteSlices.toFinset) (k + 1) field))
        (RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initialPosition id id
          (k + 1) (RootIndexed.restartedRealPositionSelectedBRWFieldWithCapacity capacity roots
            initialPosition id (hselectedBRWPopulationFiniteSlices.toFinset) (k + 1) field)) := by
  let P := RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ
  have hspec : ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root) μ, ∀ k,
      IsFirstNBy (capacity (k + 1))
        (RootIndexed.observedPositionAtGeneration initialPosition id id (k + 1) field)
        (Combinatorics.Branching.Population.childrenAtGeneration k
          (RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initialPosition id id k field) field)
        (RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initialPosition id id (k + 1) field) := by
    filter_upwards [admissible] with field hfield
    exact fun k => RootIndexed.selectedPopulationTotalizedWithCapacity_succ_spec
      capacity roots initialPosition id id k field (hfield k)
  apply ae_all_iff.2
  intro k
  let nSelectedBRWField := RootIndexed.restartedRealPositionSelectedBRWFieldWithCapacity capacity roots
    initialPosition id (hselectedBRWPopulationFiniteSlices.toFinset) (k + 1)
  have hleft : RootIndexed.StepField.left =
      (RootIndexed.StepField.reindex Sum.inl :
        RootIndexed.StepField (Root ⊕ Root) α ℝ →
          RootIndexed.StepField Root α ℝ) := rfl
  have hnSelectedBRWFieldLaw : Measurable nSelectedBRWField ∧
      P.map nSelectedBRWField = RootIndexed.stepFieldLaw (Root := Root) μ := by
    change Measurable
        (RootIndexed.restartedRealPositionSelectedBRWFieldWithCapacity capacity roots initialPosition id
          (hselectedBRWPopulationFiniteSlices.toFinset) (k + 1)) ∧
      P.map (RootIndexed.restartedRealPositionSelectedBRWFieldWithCapacity capacity roots initialPosition id
        (hselectedBRWPopulationFiniteSlices.toFinset) (k + 1)) = RootIndexed.stepFieldLaw (Root := Root) μ
    simpa only [P, RootIndexed.restartedRealPositionSelectedBRWFieldWithCapacity, RootIndexed.adaptedTargetField, hleft] using
      (RootIndexed.rankInstalledField_causalPopulationWithCapacity_measurable_law
        μ capacity roots initialPosition id measurable_id id measurable_id selectedBRWPopulation
        hselectedBRWPopulationFiniteSlices (k + 1))
  have hspecMap : ∀ᵐ sample ∂P.map nSelectedBRWField,
      ∀ j, IsFirstNBy (capacity (j + 1))
        (RootIndexed.observedPositionAtGeneration initialPosition id id (j + 1) sample)
        (Combinatorics.Branching.Population.childrenAtGeneration j
          (RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initialPosition id id j sample)
          sample)
        (RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initialPosition id id
          (j + 1) sample) := by
    rw [hnSelectedBRWFieldLaw.2]
    exact hspec
  have hspecFieldAtStage :=
    MeasureTheory.ae_of_ae_map hnSelectedBRWFieldLaw.1.aemeasurable hspecMap
  filter_upwards [hspecFieldAtStage] with field hstage
  exact hstage k

/-- Fixed-capacity specialization. -/
lemma installedFirstN_spec_ae
    {Root α : Type*} [Countable α]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α ℝ)) [IsProbabilityMeasure μ]
    (N : ℕ) (roots : Finset Root) (initialPosition : Root → ℝ)
    (admissible : ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root) μ, ∀ k,
      IsLowerFiniteBy
        (RootIndexed.observedPositionAtGeneration initialPosition id id (k + 1) field)
        (Combinatorics.Branching.Population.childrenAtGeneration k
          (RootIndexed.selectedPopulationTotalized N roots initialPosition id id k field) field))
    (selectedBRWPopulation : RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α ℝ) Root α ℝ
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := ℝ))
      RootIndexed.StepField.left)
    (hselectedBRWPopulationFiniteSlices : selectedBRWPopulation.FiniteSlices) :
    ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ, ∀ k,
      IsFirstNBy N
        (RootIndexed.observedPositionAtGeneration initialPosition id id (k + 1)
          (RootIndexed.restartedRealPositionNSelectedBRWField N roots initialPosition id
            (hselectedBRWPopulationFiniteSlices.toFinset) (k + 1) field))
        (Combinatorics.Branching.Population.childrenAtGeneration k
          (RootIndexed.selectedPopulationTotalized N roots initialPosition id id k
            (RootIndexed.restartedRealPositionNSelectedBRWField N roots initialPosition id
              (hselectedBRWPopulationFiniteSlices.toFinset) (k + 1) field))
          (RootIndexed.restartedRealPositionNSelectedBRWField N roots initialPosition id
            (hselectedBRWPopulationFiniteSlices.toFinset) (k + 1) field))
        (RootIndexed.selectedPopulationTotalized N roots initialPosition id id
          (k + 1) (RootIndexed.restartedRealPositionNSelectedBRWField N roots
            initialPosition id (hselectedBRWPopulationFiniteSlices.toFinset) (k + 1) field)) :=
  installedFirstNWithCapacity_spec_ae μ (fun _ => N) roots initialPosition admissible
    selectedBRWPopulation hselectedBRWPopulationFiniteSlices


end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection

end
