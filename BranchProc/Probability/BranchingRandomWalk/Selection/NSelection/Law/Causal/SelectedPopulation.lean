/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Population

namespace BranchProc

/-!
# Causal interface for first-N BRW populations

The totalized first-\(N\) BRW population is a finite causal population on the
same pre-sampled field. It serves as the \(N\)-selected BRW population in
rank-installed couplings.


## Public declarations

* `RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation` and
  `RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation_finiteSlices`:
  the finite causal interface for deterministic varying capacity.

The totalized first-\(N\) BRW is a finite causal population, and every
positive-generation slice obeys the capacity bound:

\[
\forall n,\omega,\quad
P_{n+1}(\omega)\text{ is finite},\qquad
|P_{n+1}(\omega)|\le N.
\]

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.nSelectedBRWPopulationTotalizedCausalPopulation`:
  views the totalized first-`N` population on the left coordinate of a
  two-copy pre-sampled field as a causal population.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.nSelectedBRWPopulationTotalizedCausalPopulation_finiteSlices`:
  proves that every generation slice of that causal BRW population is finite.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.selectedPopulationTotalized_card_le`:
  every positive-generation totalized selected slice satisfies
  `card (selectedPopulationTotalized (n + 1) field) ≤ N`, including fields
  where the selector uses its empty-set fallback.
-/

open _root_.MeasureTheory

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

/-- The totalized population with a deterministic capacity schedule from a finite set of roots, viewed on
the left half of a two-copy pre-sampled field as a causal population. -/
noncomputable def RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation
    {Root α Mark Position Value : Type*}
    [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Position] [AddCommMonoid Position]
    [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ) :
    RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark))
      RootIndexed.StepField.left := by
  let leftMeasurable (n : ℕ) : @Measurable
      (RootIndexed.StepField (Root ⊕ Root) α Mark)
      (RootIndexed.StepField Root α Mark)
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark) n)
      (RootIndexed.stepFiltration (Root := Root) (α := α) (X := Mark) n)
      RootIndexed.StepField.left := by
    rw [show RootIndexed.StepField.left =
      (RootIndexed.StepField.reindex Sum.inl :
        RootIndexed.StepField (Root ⊕ Root) α Mark →
          RootIndexed.StepField Root α Mark) by rfl]
    exact RootIndexed.StepField.reindex_filtration_measurable
      (X := Mark) Sum.inl n
  refine {
    toPopulation := ?_
    adapted := ?_
  }
  · intro field
    refine {
      particles := fun n =>
        ((RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial d φ n
          (RootIndexed.StepField.left field) :
            Finset (RootIndexed.TreeNode Root α)) :
          Set (RootIndexed.TreeNode Root α))
      depth := ?_
      successor := ?_
    }
    · intro n p hp
      exact RootIndexed.selectedPopulationTotalizedWithCapacity_depth capacity roots initial d φ n
        (RootIndexed.StepField.left field) p hp
    · intro n p hp
      have hchild := RootIndexed.selectedPopulationTotalizedWithCapacity_succ_subset capacity roots
        initial d φ n (RootIndexed.StepField.left field) hp
      rw [Combinatorics.Branching.Population.childrenAtGeneration_eq_offspringAddressSet n
        (RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial d φ n
          (RootIndexed.StepField.left field))
        (RootIndexed.StepField.left field)] at hchild
      · exact hchild
      · intro q hq
        exact RootIndexed.selectedPopulationTotalizedWithCapacity_depth capacity roots initial d φ n
          (RootIndexed.StepField.left field) q hq
  · intro p n
    let _ : MeasurableSpace (RootIndexed.StepField (Root ⊕ Root) α Mark) :=
      RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark) n
    have hmeas : Measurable[RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark) n]
        (fun field => RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial
          d φ n (RootIndexed.StepField.left field)) := by
      exact (RootIndexed.selectedPopulationTotalizedWithCapacity_adapted capacity roots initial d hd
        φ hφ n).comp (leftMeasurable n)
    exact (measurable_finset_iff.mp hmeas p)

/-- The selected BRW with a deterministic capacity schedule has finite slices on every raw field. -/
theorem RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation_finiteSlices
    {Root α Mark Position Value : Type*}
    [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Position] [AddCommMonoid Position]
    [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ) :
    RootIndexed.CausalPopulation.FiniteSlices
      (RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation (Root := Root) (α := α)
        (Mark := Mark) (Position := Position) (Value := Value)
        capacity roots initial d hd φ hφ) := by
  intro n field
  change ((RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial d φ n
    (RootIndexed.StepField.left field) : Finset (RootIndexed.TreeNode Root α)) :
      Set (RootIndexed.TreeNode Root α)).Finite
  exact (RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial d φ n
    (RootIndexed.StepField.left field)).finite_toSet

/-- The totalized first-N population from a finite set of roots, viewed on
the left half of a two-copy pre-sampled field as a causal population. -/
noncomputable def RootIndexed.nSelectedBRWPopulationTotalizedCausalPopulation
    {Root α Mark Position Value : Type*}
    [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Position] [AddCommMonoid Position]
    [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ) :
    RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark))
      RootIndexed.StepField.left :=
  RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation
    (fun _ => N) roots initial d hd φ hφ

/-- The selected first-\(N\) BRW has finite slices on every raw field. -/
theorem RootIndexed.nSelectedBRWPopulationTotalizedCausalPopulation_finiteSlices
    {Root α Mark Position Value : Type*}
    [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [Countable (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Position] [AddCommMonoid Position]
    [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ) :
    RootIndexed.CausalPopulation.FiniteSlices
      (RootIndexed.nSelectedBRWPopulationTotalizedCausalPopulation (Root := Root) (α := α)
        (Mark := Mark) (Position := Position) (Value := Value)
        N roots initial d hd φ hφ) :=
  RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation_finiteSlices
    (fun _ => N) roots initial d hd φ hφ

/-- Every positive-generation slice of totalized first-N selection contains
at most N particles, including on raw fields where selection falls back to
the empty set. -/
theorem RootIndexed.selectedPopulationTotalized_card_le
    {Root α Mark Position Value : Type*}
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (n : ℕ) (field : RootIndexed.StepField Root α Mark) :
    (RootIndexed.selectedPopulationTotalized N roots initial d φ (n + 1)
      field).card ≤ N := by
  classical
  let value := RootIndexed.observedPositionAtGeneration initial d φ (n + 1) field
  let candidates := Combinatorics.Branching.Population.childrenAtGeneration n
    (RootIndexed.selectedPopulationTotalized N roots initial d φ n field) field
  by_cases hgood : IsLowerFiniteBy value candidates
  · have hspec := RootIndexed.selectedPopulationTotalized_succ_spec
      N roots initial d φ n field (by simpa [value, candidates] using hgood)
    exact hspec.card_le
  · simp [RootIndexed.selectedPopulationTotalized_succ,
      selectFirstNFromSetTotalized_empty_of_not_lowerFinite,
      value, candidates, hgood]

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection

end
