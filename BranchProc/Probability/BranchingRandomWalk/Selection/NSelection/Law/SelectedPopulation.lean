/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Coupling.Field.Ranked.Law
public import BranchProc.Probability.BranchingRandomWalk.Coupling.Field.Ranked.Measurability.Observables

namespace BranchProc

/-!
# Product law with a concrete first-\(N\) population

This file closes the causal induction for recursive rank matching from an
input selected population to the intrinsic first-\(N\) population of the
field built so far.  Abstract matching remains independent of countability.
Countability is used here only for the concrete enumerable particle labels,
which makes the finite-population range countable and supplies the existing
measurable-selection theorem.


## Public declarations

- `RootIndexed.rankInstalledField_adaptedTargetPopulation_measurable_law`: Rank installation preserves the product law for an adapted target population.

At every finite stage \(n\), recursive equal-rank installation is measurable
and preserves the product step-field law:

\[
\operatorname{Measurable}(V_n),\qquad
\mu\circ V_n^{-1}=\operatorname{offspringFieldLaw}(\mu).
\]

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.rankInstalledField_totalizedSelectedPopulation_measurable_law`:
  for every stage `n`, the rank-installed field is measurable and its image
  law under the product field measure equals the original one,
  `μ.map Vₙ = offspringFieldLaw μ`.
* `RootIndexed.rankInstalledField_adaptedTargetPopulation_measurable_law`:
  the product-field law is preserved for any adapted finite target population.
* `RootIndexed.rankInstalledField_totalizedSelectedPopulation_filtration_measurable`:
  the stage-$n$ field map $V_n$ sends the joint generation-$n$ past to the
  selected field's generation-$n$ past measurably.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw offspringFieldLaw_coordinate offspringFieldLaw_independent offspringFieldLaw_mapMarks)

open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Selection.NSelection

private lemma rankInstalledAdaptedPopulation_blockChoices
    {Root α Mark Position Value : Type*}
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [AddCommMonoid Position] [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [LinearOrder Value]
    [SecondCountableTopology Value] [OrderClosedTopology Value]
    [MeasurableEq Value]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (target : ℕ → RootIndexed.StepField Root α Mark → Finset (RootIndexed.TreeNode Root α))
    (htarget : ∀ n, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := Mark) n] (target n))
    (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ)
    (selectedBRWPopulationOrderKey : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (hselectedBRWPopulationDepth : ∀ k field p, p ∈ selectedBRWPopulation k field → p.2.length = k)
    (hselectedBRWPopulationFiber : ∀ k s, MeasurableSet[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) k]
      {field | selectedBRWPopulation k field = s})
    (hselectedBRWPopulationRange : ∀ k, (Set.range (selectedBRWPopulation k)).Countable)
    (hselectedBRWPopulationOrderKeyMeasurable : ∀ k p q, Measurable[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) k]
      fun field => valueKey (selectedBRWPopulationOrderKey k field) q <
        valueKey (selectedBRWPopulationOrderKey k field) p) :
    let nSelectedBRWPopulationOrderKey := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.observedPositionAtGeneration initial d φ k field
    let nSelectedBRWPopulation := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      target k field
    ∀ n,
      (Set.range (RootIndexed.rankInstalledBlockChoice
        selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation n)).Countable ∧
      ∀ choices, MeasurableSet[RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark) n]
        {field | RootIndexed.rankInstalledBlockChoice selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey
          selectedBRWPopulation nSelectedBRWPopulation n field = choices} := by
    intro nSelectedBRWPopulationOrderKey nSelectedBRWPopulation n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hpriorCount : ∀ k, k < n → (Set.range
          (RootIndexed.rankInstalledBlockChoice selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey
            selectedBRWPopulation nSelectedBRWPopulation k)).Countable := fun k hk => (ih k hk).1
      have hpriorFiber : ∀ k, k < n → ∀ choices,
          MeasurableSet[RootIndexed.stepFiltration
            (Root := Root ⊕ Root) (α := α) (X := Mark) k]
            {field | RootIndexed.rankInstalledBlockChoice selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey
              selectedBRWPopulation nSelectedBRWPopulation k field = choices} :=
        fun k hk => (ih k hk).2
      have hnSelectedBRWPopulationMeasurable : Measurable[RootIndexed.stepFiltration
          (Root := Root ⊕ Root) (α := α) (X := Mark) n]
          (fun field => nSelectedBRWPopulation n field
            (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
              RootIndexed.StepField.left RootIndexed.StepField.right n field)) :=
        (htarget n).comp (RootIndexed.rankInstalledField_domainFlow_measurable_of_lt
          selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          hselectedBRWPopulationDepth n hpriorCount hpriorFiber)
      have hnSelectedBRWPopulationFiber : ∀ s, MeasurableSet[RootIndexed.stepFiltration
          (Root := Root ⊕ Root) (α := α) (X := Mark) n]
          {field | nSelectedBRWPopulation n field
            (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
              RootIndexed.StepField.left RootIndexed.StepField.right n field) = s} :=
        fun s => hnSelectedBRWPopulationMeasurable (measurableSet_singleton s)
      have hnSelectedBRWPopulationRange : (Set.range fun field => nSelectedBRWPopulation n field
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
            RootIndexed.StepField.left RootIndexed.StepField.right n field)
          ).Countable := Set.to_countable _
      have hnSelectedBRWPopulationOrderKeyMeasurable : ∀ p q, Measurable[RootIndexed.stepFiltration
          (Root := Root ⊕ Root) (α := α) (X := Mark) n]
          fun field => valueKey (nSelectedBRWPopulationOrderKey n field
            (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
              RootIndexed.StepField.left RootIndexed.StepField.right n field)) q <
            valueKey (nSelectedBRWPopulationOrderKey n field
              (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
                RootIndexed.StepField.left RootIndexed.StepField.right n field)) p := by
        let _ : MeasurableSpace
            (RootIndexed.StepField (Root ⊕ Root) α Mark) :=
          RootIndexed.stepFiltration
            (Root := Root ⊕ Root) (α := α) (X := Mark) n
        intro p q
        exact measurable_valueKey_lt
          (fun field r => nSelectedBRWPopulationOrderKey n field
            (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
              RootIndexed.StepField.left RootIndexed.StepField.right n field) r)
          (fun r => RootIndexed.observedPosition_rankInstalledField_measurable_of_lt
            initial d hd φ hφ selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation hselectedBRWPopulationDepth
            n hpriorCount hpriorFiber r) p q
      constructor
      · exact RootIndexed.rankBlockChoice_range_countable_of_supports n
          (selectedBRWPopulationOrderKey n)
          (fun field => nSelectedBRWPopulationOrderKey n field
            (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
              RootIndexed.StepField.left RootIndexed.StepField.right n field))
          (selectedBRWPopulation n)
          (fun field => nSelectedBRWPopulation n field
            (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
              RootIndexed.StepField.left RootIndexed.StepField.right n field))
          (hselectedBRWPopulationRange n) hnSelectedBRWPopulationRange
      · intro choices
        exact RootIndexed.measurableSet_rankBlockChoice_eq_of_supports n
          (selectedBRWPopulationOrderKey n)
          (fun field => nSelectedBRWPopulationOrderKey n field
            (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
              RootIndexed.StepField.left RootIndexed.StepField.right n field))
          (selectedBRWPopulation n)
          (fun field => nSelectedBRWPopulation n field
            (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
              RootIndexed.StepField.left RootIndexed.StepField.right n field))
          (hselectedBRWPopulationFiber n) (hselectedBRWPopulationRange n) hnSelectedBRWPopulationFiber hnSelectedBRWPopulationRange
          (hselectedBRWPopulationOrderKeyMeasurable n) hnSelectedBRWPopulationOrderKeyMeasurable choices

/-- Rank installation preserves the product law for any adapted target population. -/
theorem RootIndexed.rankInstalledField_adaptedTargetPopulation_measurable_law
    {Root α Mark Position Value : Type*}
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [AddCommMonoid Position] [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [LinearOrder Value]
    [SecondCountableTopology Value] [OrderClosedTopology Value]
    [MeasurableEq Value]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α Mark)) [IsProbabilityMeasure μ]
    (target : ℕ → RootIndexed.StepField Root α Mark → Finset (RootIndexed.TreeNode Root α))
    (htarget : ∀ n, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := Mark) n] (target n))
    (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ)
    (selectedBRWPopulationOrderKey : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (hselectedBRWPopulationDepth : ∀ k field p, p ∈ selectedBRWPopulation k field → p.2.length = k)
    (hselectedBRWPopulationFiber : ∀ k s, MeasurableSet[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) k]
      {field | selectedBRWPopulation k field = s})
    (hselectedBRWPopulationRange : ∀ k, (Set.range (selectedBRWPopulation k)).Countable)
    (hselectedBRWPopulationOrderKeyMeasurable : ∀ k p q, Measurable[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) k]
      fun field => valueKey (selectedBRWPopulationOrderKey k field) q <
        valueKey (selectedBRWPopulationOrderKey k field) p) :
    let nSelectedBRWPopulationOrderKey := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.observedPositionAtGeneration initial d φ k field
    let nSelectedBRWPopulation := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      target k field
    ∀ n, Measurable
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          RootIndexed.StepField.left RootIndexed.StepField.right n) ∧
      (RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ).map
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
            RootIndexed.StepField.left RootIndexed.StepField.right n) =
        RootIndexed.stepFieldLaw (Root := Root) μ := by
  dsimp only
  let nSelectedBRWPopulationOrderKey := fun k
      (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
      (field : RootIndexed.StepField Root α Mark) =>
    RootIndexed.observedPositionAtGeneration initial d φ k field
  let nSelectedBRWPopulation := fun k
      (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
      (field : RootIndexed.StepField Root α Mark) =>
    target k field
  have hstage := rankInstalledAdaptedPopulation_blockChoices target htarget initial d hd φ hφ selectedBRWPopulationOrderKey selectedBRWPopulation
    hselectedBRWPopulationDepth hselectedBRWPopulationFiber hselectedBRWPopulationRange
    hselectedBRWPopulationOrderKeyMeasurable
  have hnSelectedBRWPopulationMeasurable (n : ℕ) : Measurable[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) n]
      (fun field => nSelectedBRWPopulation n field
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          RootIndexed.StepField.left RootIndexed.StepField.right n field)) :=
    (htarget n).comp (RootIndexed.rankInstalledField_domainFlow_measurable_of_lt
      selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
      hselectedBRWPopulationDepth n (fun k hk => (hstage k).1) (fun k hk => (hstage k).2))
  have hnSelectedBRWPopulationFiber (n : ℕ) (s : Finset (RootIndexed.TreeNode Root α)) :
      MeasurableSet[RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark) n]
        {field | nSelectedBRWPopulation n field
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
            RootIndexed.StepField.left RootIndexed.StepField.right n field) = s} :=
    hnSelectedBRWPopulationMeasurable n (measurableSet_singleton s)
  have hnSelectedBRWPopulationRange (n : ℕ) : (Set.range fun field => nSelectedBRWPopulation n field
      (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
        RootIndexed.StepField.left RootIndexed.StepField.right n field)
      ).Countable := Set.to_countable _
  have hnSelectedBRWPopulationOrderKeyMeasurable (n : ℕ) : ∀ p q, Measurable[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) n]
      fun field => valueKey (nSelectedBRWPopulationOrderKey n field
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          RootIndexed.StepField.left RootIndexed.StepField.right n field)) q <
        valueKey (nSelectedBRWPopulationOrderKey n field
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
            RootIndexed.StepField.left RootIndexed.StepField.right n field)) p := by
    let _ : MeasurableSpace
        (RootIndexed.StepField (Root ⊕ Root) α Mark) :=
      RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark) n
    intro p q
    exact measurable_valueKey_lt
      (fun field r => nSelectedBRWPopulationOrderKey n field
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          RootIndexed.StepField.left RootIndexed.StepField.right n field) r)
      (fun r => RootIndexed.observedPosition_rankInstalledField_measurable_of_lt
        initial d hd φ hφ selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation hselectedBRWPopulationDepth n
        (fun k hk => (hstage k).1) (fun k hk => (hstage k).2) r) p q
  have hmeas := RootIndexed.rankInstalledField_measurable_of_supports
    selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation hselectedBRWPopulationFiber hselectedBRWPopulationRange
    hnSelectedBRWPopulationFiber hnSelectedBRWPopulationRange hselectedBRWPopulationOrderKeyMeasurable hnSelectedBRWPopulationOrderKeyMeasurable
  have hlaw := RootIndexed.rankInstalledField_law_of_supports μ selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey
    selectedBRWPopulation nSelectedBRWPopulation hselectedBRWPopulationDepth hselectedBRWPopulationFiber hselectedBRWPopulationRange hnSelectedBRWPopulationFiber
    hnSelectedBRWPopulationRange hselectedBRWPopulationOrderKeyMeasurable hnSelectedBRWPopulationOrderKeyMeasurable
  exact fun n => ⟨hmeas n, hlaw n⟩


/-- The installed field up to generation `n` uses only the joint past up to
that generation. -/
theorem RootIndexed.rankInstalledField_totalizedSelectedPopulationWithCapacity_filtration_measurable
    {Root α Mark Position Value : Type*}
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [AddCommMonoid Position] [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [LinearOrder Value]
    [SecondCountableTopology Value] [OrderClosedTopology Value]
    [MeasurableEq Value]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ)
    (selectedBRWPopulationOrderKey : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (hselectedBRWPopulationDepth : ∀ k field p, p ∈ selectedBRWPopulation k field → p.2.length = k)
    (hselectedBRWPopulationFiber : ∀ k s, MeasurableSet[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) k]
      {field | selectedBRWPopulation k field = s})
    (hselectedBRWPopulationRange : ∀ k, (Set.range (selectedBRWPopulation k)).Countable)
    (hselectedBRWPopulationOrderKeyMeasurable : ∀ k p q, Measurable[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) k]
      fun field => valueKey (selectedBRWPopulationOrderKey k field) q <
        valueKey (selectedBRWPopulationOrderKey k field) p) :
    let nSelectedBRWPopulationOrderKey := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.observedPositionAtGeneration initial d φ k field
    let nSelectedBRWPopulation := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial d φ k field
    ∀ n, @Measurable
      (RootIndexed.StepField (Root ⊕ Root) α Mark)
      (RootIndexed.StepField Root α Mark)
      (RootIndexed.stepFiltration (Root := Root ⊕ Root) (α := α) (X := Mark) n)
      (RootIndexed.stepFiltration (Root := Root) (α := α) (X := Mark) n)
      (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey
        selectedBRWPopulation nSelectedBRWPopulation RootIndexed.StepField.left
        RootIndexed.StepField.right n) := by
  dsimp only
  intro n
  have hstage := rankInstalledAdaptedPopulation_blockChoices
    (fun k field => RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial d φ k field)
    (RootIndexed.selectedPopulationTotalizedWithCapacity_adapted capacity roots initial d hd φ hφ)
    initial d hd φ hφ selectedBRWPopulationOrderKey selectedBRWPopulation
    hselectedBRWPopulationDepth hselectedBRWPopulationFiber hselectedBRWPopulationRange
    hselectedBRWPopulationOrderKeyMeasurable
  exact RootIndexed.rankInstalledField_domainFlow_measurable_of_lt
    _ _ _ _ hselectedBRWPopulationDepth n (fun k _ => (hstage k).1) (fun k _ => (hstage k).2)

/-- Fixed-capacity specialization. -/
theorem RootIndexed.rankInstalledField_totalizedSelectedPopulation_filtration_measurable
    {Root α Mark Position Value : Type*}
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [AddCommMonoid Position] [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [LinearOrder Value]
    [SecondCountableTopology Value] [OrderClosedTopology Value]
    [MeasurableEq Value]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ)
    (selectedBRWPopulationOrderKey : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (hselectedBRWPopulationDepth : ∀ k field p, p ∈ selectedBRWPopulation k field → p.2.length = k)
    (hselectedBRWPopulationFiber : ∀ k s, MeasurableSet[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) k]
      {field | selectedBRWPopulation k field = s})
    (hselectedBRWPopulationRange : ∀ k, (Set.range (selectedBRWPopulation k)).Countable)
    (hselectedBRWPopulationOrderKeyMeasurable : ∀ k p q, Measurable[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) k]
      fun field => valueKey (selectedBRWPopulationOrderKey k field) q <
        valueKey (selectedBRWPopulationOrderKey k field) p) :
    let nSelectedBRWPopulationOrderKey := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.observedPositionAtGeneration initial d φ k field
    let nSelectedBRWPopulation := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.selectedPopulationTotalized N roots initial d φ k field
    ∀ n, @Measurable
      (RootIndexed.StepField (Root ⊕ Root) α Mark)
      (RootIndexed.StepField Root α Mark)
      (RootIndexed.stepFiltration (Root := Root ⊕ Root) (α := α) (X := Mark) n)
      (RootIndexed.stepFiltration (Root := Root) (α := α) (X := Mark) n)
      (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey
        selectedBRWPopulation nSelectedBRWPopulation RootIndexed.StepField.left
        RootIndexed.StepField.right n) :=
  RootIndexed.rankInstalledField_totalizedSelectedPopulationWithCapacity_filtration_measurable (fun _ => N) roots initial d hd φ hφ
    selectedBRWPopulationOrderKey selectedBRWPopulation hselectedBRWPopulationDepth
    hselectedBRWPopulationFiber hselectedBRWPopulationRange hselectedBRWPopulationOrderKeyMeasurable

/-- Recursive equal-rank installation from a selected population into the
totalized first-`N` population is measurable and preserves the product
step-field law. Adaptedness of the input population remains explicit, so the
result applies to selected inputs, including restarted populations. -/
theorem RootIndexed.rankInstalledField_totalizedSelectedPopulationWithCapacity_measurable_law
    {Root α Mark Position Value : Type*}
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [AddCommMonoid Position] [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [LinearOrder Value]
    [SecondCountableTopology Value] [OrderClosedTopology Value]
    [MeasurableEq Value]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α Mark)) [IsProbabilityMeasure μ]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ)
    (selectedBRWPopulationOrderKey : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (hselectedBRWPopulationDepth : ∀ k field p, p ∈ selectedBRWPopulation k field → p.2.length = k)
    (hselectedBRWPopulationFiber : ∀ k s, MeasurableSet[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) k]
      {field | selectedBRWPopulation k field = s})
    (hselectedBRWPopulationRange : ∀ k, (Set.range (selectedBRWPopulation k)).Countable)
    (hselectedBRWPopulationOrderKeyMeasurable : ∀ k p q, Measurable[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) k]
      fun field => valueKey (selectedBRWPopulationOrderKey k field) q <
        valueKey (selectedBRWPopulationOrderKey k field) p) :
    let nSelectedBRWPopulationOrderKey := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.observedPositionAtGeneration initial d φ k field
    let nSelectedBRWPopulation := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial d φ k field
    ∀ n, Measurable
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          RootIndexed.StepField.left RootIndexed.StepField.right n) ∧
      (RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ).map
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
            RootIndexed.StepField.left RootIndexed.StepField.right n) =
        RootIndexed.stepFieldLaw (Root := Root) μ :=
  RootIndexed.rankInstalledField_adaptedTargetPopulation_measurable_law μ
    (fun k field => RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial d φ k field)
    (RootIndexed.selectedPopulationTotalizedWithCapacity_adapted capacity roots initial d hd φ hφ)
    initial d hd φ hφ selectedBRWPopulationOrderKey selectedBRWPopulation hselectedBRWPopulationDepth
    hselectedBRWPopulationFiber hselectedBRWPopulationRange hselectedBRWPopulationOrderKeyMeasurable

/-- Fixed-capacity specialization. -/
theorem RootIndexed.rankInstalledField_totalizedSelectedPopulation_measurable_law
    {Root α Mark Position Value : Type*}
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [AddCommMonoid Position] [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [LinearOrder Value]
    [SecondCountableTopology Value] [OrderClosedTopology Value]
    [MeasurableEq Value]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (μ : Measure (Step α Mark)) [IsProbabilityMeasure μ]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ)
    (selectedBRWPopulationOrderKey : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      RootIndexed.TreeNode Root α → Value)
    (selectedBRWPopulation : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (hselectedBRWPopulationDepth : ∀ k field p, p ∈ selectedBRWPopulation k field → p.2.length = k)
    (hselectedBRWPopulationFiber : ∀ k s, MeasurableSet[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) k]
      {field | selectedBRWPopulation k field = s})
    (hselectedBRWPopulationRange : ∀ k, (Set.range (selectedBRWPopulation k)).Countable)
    (hselectedBRWPopulationOrderKeyMeasurable : ∀ k p q, Measurable[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) k]
      fun field => valueKey (selectedBRWPopulationOrderKey k field) q <
        valueKey (selectedBRWPopulationOrderKey k field) p) :
    let nSelectedBRWPopulationOrderKey := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.observedPositionAtGeneration initial d φ k field
    let nSelectedBRWPopulation := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.selectedPopulationTotalized N roots initial d φ k field
    ∀ n, Measurable
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
          RootIndexed.StepField.left RootIndexed.StepField.right n) ∧
      (RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ).map
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulation nSelectedBRWPopulation
            RootIndexed.StepField.left RootIndexed.StepField.right n) =
        RootIndexed.stepFieldLaw (Root := Root) μ :=
  RootIndexed.rankInstalledField_totalizedSelectedPopulationWithCapacity_measurable_law μ (fun _ => N) roots initial d hd φ hφ
    selectedBRWPopulationOrderKey selectedBRWPopulation hselectedBRWPopulationDepth
    hselectedBRWPopulationFiber hselectedBRWPopulationRange hselectedBRWPopulationOrderKeyMeasurable

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
