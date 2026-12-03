/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.SelectedPopulation
public import BranchProc.MeasureTheory.Selection.Process

namespace BranchProc

/-!
# Product law for a causal selected population

This file connects recursive equal-rank matching to the general causal
finite-selection interface.  The selection rule may depend on the whole
generation domain and may vary with time.  In particular, it need not be a
time-homogeneous rule applied separately to each branching step.


## Public declarations

For every stage \(n\), recursive rank installation from a measurable causal
finite selected population gives a measurable first-\(N\) field with the
original product step-field law:

\[
\operatorname{Measurable}(V_n),\qquad
\mu\circ V_n^{-1}=\operatorname{offspringFieldLaw}(\mu).
\]

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.rankInstalledField_causalSelection_law`:
  for a measurable causal finite-selection mechanism, the recursively
  rank-installed field is measurable at every stage and preserves the
  product step-field law, `μ.map Vₙ = offspringFieldLaw μ`.
-/

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.MeasureTheory.Selection

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw offspringFieldLaw_coordinate offspringFieldLaw_independent offspringFieldLaw_mapMarks)

open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Selection.NSelection

/-- Equal-rank installation couples any causal finite selected population to
the concrete first-`N` population while preserving the product-field law.

The candidate process may itself be recursively generated.  Its adaptation
is the only measurability premise needed here; the causal mechanism then
supplies adaptation of the retained population. -/
theorem RootIndexed.rankInstalledField_causalSelection_law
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
    (R : CausalFiniteMechanism ℕ
      (RootIndexed.StepField (Root ⊕ Root) α Mark)
      (RootIndexed.TreeNode Root α)
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark)))
    (candidates : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (hcandidates : ∀ k, Measurable[RootIndexed.stepFiltration
      (Root := Root ⊕ Root) (α := α) (X := Mark) k] (candidates k))
    (selectedBRWPopulationOrderKey : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      RootIndexed.TreeNode Root α → Value)
    (hselectedBRWPopulationDepth : ∀ k field p,
      p ∈ R.population candidates k field → p.2.length = k)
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
    ∀ n,
      (RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ).map
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey
            (R.population candidates) nSelectedBRWPopulation RootIndexed.StepField.left
            RootIndexed.StepField.right n) =
        RootIndexed.stepFieldLaw (Root := Root) μ := by
  dsimp only
  have hselectedBRWPopulationFiber : ∀ k s,
      MeasurableSet[RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark) k]
        {field | R.population candidates k field = s} := by
    intro k s
    exact (R.measurable_population candidates hcandidates k)
      (measurableSet_singleton s)
  have hselectedBRWPopulationRange : ∀ k,
      (Set.range (R.population candidates k)).Countable :=
    fun _ => Set.to_countable _
  exact fun n =>
    (RootIndexed.rankInstalledField_totalizedSelectedPopulation_measurable_law
      μ N roots initial d hd φ hφ selectedBRWPopulationOrderKey
      (R.population candidates) hselectedBRWPopulationDepth hselectedBRWPopulationFiber hselectedBRWPopulationRange
      hselectedBRWPopulationOrderKeyMeasurable n).2

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection

end
