/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.SelectedPopulation
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Basic
public import BranchProc.Probability.Coupling.Basic
public import BranchProc.Probability.BranchingRandomWalk.Coupling.Field.Position

namespace BranchProc

/-!
# Coupled product law for a causal selected population

The input selected population may be any finite genealogical process adapted
to the generation domain flow.  Its selection rule may depend on time,
ancestral positions, and all information exposed by the current generation.


## Public declarations

Write (P_n(\omega)) for the input population and (P_n^{(N)}(\omega)) for
the recursively coupled first-\(N\) population.  For a finite causal input,
recursive equal-rank installation preserves the product field law and gives a
slice-dominating injection whenever the input slice has size at most \(N\):

\[
\mu\circ V_n^{-1}=\operatorname{offspringFieldLaw}(\mu),\qquad
|P_n(\omega)|\le N
\Longrightarrow
\exists\,\iota_n^\omega:P_n(\omega)\hookrightarrow P_n^{(N)}(V_n(\omega)),
\quad
\phi(X_{P^{(N)}}(\iota_n^\omega(p)))\le\phi(X_P(p)).
\]

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.rankInstalledField_causalPopulation_measurable_law`:
  for every stage `n`, the first-`N` field installed from a finite causal
  selected population is measurable and has the original product-field law,
  `μ.map Vₙ = offspringFieldLaw μ`.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.causalPopulationCoupledInjection`:
  on each sample whose selected-population slices have capacity at most `N`,
  constructs a `SliceDominatingMap` into the coupled first-`N` slice, assuming
  an initial slice map and monotonicity under translation.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.causalPopulationCoupling`:
  constructs a coupling of two copies of `offspringFieldLaw μ`, with one coordinate
  the input projection and the other the recursively rank-installed field.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw offspringFieldLaw_coordinate offspringFieldLaw_independent offspringFieldLaw_mapMarks)

open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Selection.NSelection

/-- Matching an arbitrary causal branching population with finite slices against the
concrete first-`N` population is measurable and preserves the latter's
product step-field law. -/
theorem RootIndexed.rankInstalledField_causalPopulationWithCapacity_measurable_law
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
    (selectedBRWPopulation : RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark))
      RootIndexed.StepField.left)
    (hselectedBRWPopulationFiniteSlices : selectedBRWPopulation.FiniteSlices) :
    let selectedBRWPopulationFinset := hselectedBRWPopulationFiniteSlices.toFinset
    let selectedBRWPopulationOrderKey := fun k
        (field : RootIndexed.StepField (Root ⊕ Root) α Mark) =>
      RootIndexed.observedPositionAtGeneration initial d φ k
        (field.reindex Sum.inl)
    let nSelectedBRWPopulationOrderKey := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.observedPositionAtGeneration initial d φ k field
    let nSelectedBRWPopulation := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initial d φ k field
    ∀ n, Measurable
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulationFinset nSelectedBRWPopulation
          RootIndexed.StepField.left RootIndexed.StepField.right n) ∧
      (RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ).map
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulationFinset nSelectedBRWPopulation
            RootIndexed.StepField.left RootIndexed.StepField.right n) =
        RootIndexed.stepFieldLaw (Root := Root) μ := by
  dsimp only
  let selectedBRWPopulationFinset := hselectedBRWPopulationFiniteSlices.toFinset
  let selectedBRWPopulationOrderKey := fun k
      (field : RootIndexed.StepField (Root ⊕ Root) α Mark) =>
    RootIndexed.observedPositionAtGeneration initial d φ k
      (field.reindex Sum.inl)
  apply RootIndexed.rankInstalledField_totalizedSelectedPopulationWithCapacity_measurable_law
    μ capacity roots initial d hd
    φ hφ selectedBRWPopulationOrderKey selectedBRWPopulationFinset
  · intro k field p hp
    exact selectedBRWPopulation.depth k field p ((hselectedBRWPopulationFiniteSlices.mem_toFinset k field p).mp hp)
  · intro k s
    exact (hselectedBRWPopulationFiniteSlices.measurable_toFinset k) (measurableSet_singleton s)
  · intro k
    exact Set.to_countable _
  · intro k p q
    let _ : MeasurableSpace
        (RootIndexed.StepField (Root ⊕ Root) α Mark) :=
      RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark) k
    apply measurable_valueKey_lt
    intro r
    exact hφ.comp ((RootIndexed.positionAtGeneration_measurable
      initial d hd k r.1 r.2).comp
      (RootIndexed.StepField.reindex_filtration_measurable Sum.inl k))

/-- Fixed-capacity specialization. -/
theorem RootIndexed.rankInstalledField_causalPopulation_measurable_law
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
    (selectedBRWPopulation : RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark))
      RootIndexed.StepField.left)
    (hselectedBRWPopulationFiniteSlices : selectedBRWPopulation.FiniteSlices) :
    let selectedBRWPopulationFinset := hselectedBRWPopulationFiniteSlices.toFinset
    let selectedBRWPopulationOrderKey := fun k
        (field : RootIndexed.StepField (Root ⊕ Root) α Mark) =>
      RootIndexed.observedPositionAtGeneration initial d φ k
        (field.reindex Sum.inl)
    let nSelectedBRWPopulationOrderKey := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.observedPositionAtGeneration initial d φ k field
    let nSelectedBRWPopulation := fun k
        (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
        (field : RootIndexed.StepField Root α Mark) =>
      RootIndexed.selectedPopulationTotalized N roots initial d φ k field
    ∀ n, Measurable
        (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulationFinset nSelectedBRWPopulation
          RootIndexed.StepField.left RootIndexed.StepField.right n) ∧
      (RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ).map
          (RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulationFinset nSelectedBRWPopulation
            RootIndexed.StepField.left RootIndexed.StepField.right n) =
        RootIndexed.stepFieldLaw (Root := Root) μ :=
  RootIndexed.rankInstalledField_causalPopulationWithCapacity_measurable_law μ (fun _ => N) roots initial d hd φ hφ
    selectedBRWPopulation hselectedBRWPopulationFiniteSlices

/-- A capacity-bounded causal population on the left pre-sampled field is
pathwise dominated by first-`N` selection on the recursively coupled field.
The causal successor axiom supplies the offspring-slot inclusion, so callers
do not need to expose an auxiliary selection mechanism. -/
noncomputable def RootIndexed.causalPopulationCoupledInjection
    {Root α Mark Position Value : Type*}
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [MeasurableSpace Mark]
    [AddCommMonoid Position]
    [LinearOrder Value]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark → Position) (φ : Position → Value)
    (hadmits : ∀ (k : ℕ) (field : RootIndexed.StepField Root α Mark)
        (parents : Finset (RootIndexed.TreeNode Root α)),
      AdmitsFirstNBy N
        (RootIndexed.observedPositionAtGeneration initial d φ (k + 1) field)
        (Combinatorics.Branching.Population.childrenAtGeneration k parents field))
    (selectedBRWPopulation : RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark))
      RootIndexed.StepField.left)
    (hselectedBRWPopulationFiniteSlices : selectedBRWPopulation.FiniteSlices)
    (initialInjection : ∀ field, Cloud.SliceDominatingMap φ
      (Combinatorics.Branching.Selection.Coupling.populationCloud d
        (RootIndexed.BranchingWalk.ofStepField initial
          (RootIndexed.StepField.left field))
        (hselectedBRWPopulationFiniteSlices.toFinset 0 field))
      (Combinatorics.Branching.Selection.Coupling.populationCloud d
        (RootIndexed.BranchingWalk.ofStepField initial
          (RootIndexed.StepField.right field))
        (RootIndexed.coupledPopulation N roots (fun _ => initial) d φ
          (fun _ => hadmits) RootIndexed.StepField.left
          RootIndexed.StepField.right hselectedBRWPopulationFiniteSlices.toFinset 0 field)) ())
    (htranslate : ∀ x y z : Position,
      φ y ≤ φ x → φ (y + z) ≤ φ (x + z))
    (n : ℕ) (field : RootIndexed.StepField (Root ⊕ Root) α Mark)
    (hselectedBRWPopulation_card_le_N : ∀ k < n,
      (hselectedBRWPopulationFiniteSlices.toFinset (k + 1) field).card ≤ N) :
    Cloud.SliceDominatingMap φ
      (Combinatorics.Branching.Selection.Coupling.populationCloud d
        (RootIndexed.BranchingWalk.ofStepField initial
          (RootIndexed.StepField.left field))
        (hselectedBRWPopulationFiniteSlices.toFinset n field))
      (Combinatorics.Branching.Selection.Coupling.populationCloud d
        (RootIndexed.BranchingWalk.ofStepField initial
          (RootIndexed.coupledField N roots (fun _ => initial) d φ
            (fun _ => hadmits) RootIndexed.StepField.left
            RootIndexed.StepField.right hselectedBRWPopulationFiniteSlices.toFinset n field))
        (RootIndexed.coupledPopulation N roots (fun _ => initial) d φ
          (fun _ => hadmits) RootIndexed.StepField.left
          RootIndexed.StepField.right hselectedBRWPopulationFiniteSlices.toFinset n field)) () := by
  apply RootIndexed.coupledInjection N roots (fun _ => initial) d φ
    (fun _ => hadmits) RootIndexed.StepField.left
    RootIndexed.StepField.right hselectedBRWPopulationFiniteSlices.toFinset
    (fun _ field p => support (RootIndexed.StepField.left field p.1 p.2))
    initialInjection
  · intro k sample
    simpa only [RootIndexed.CausalPopulation.FiniteSlices.coe_toFinset] using
      selectedBRWPopulation.successor k sample
  · intro k sample p hp i hi
    exact hi
  · exact htranslate
  · exact hselectedBRWPopulation_card_le_N

/-- The common pre-sampled field and its recursively rank-installed first-`N`
field define a coupling of two copies of the root-indexed product law.  The
first marginal is the left root projection; the second is the measurable
matched field. -/
noncomputable def RootIndexed.causalPopulationCoupling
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
    (selectedBRWPopulation : RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark))
      RootIndexed.StepField.left)
    (hselectedBRWPopulationFiniteSlices : selectedBRWPopulation.FiniteSlices)
    (n : ℕ) :
    ProbabilityTheory.Coupling
      (RootIndexed.stepFieldLaw (Root := Root) μ)
      (RootIndexed.stepFieldLaw (Root := Root) μ) := by
  let selectedBRWPopulationFinset := hselectedBRWPopulationFiniteSlices.toFinset
  let selectedBRWPopulationOrderKey := fun k
      (field : RootIndexed.StepField (Root ⊕ Root) α Mark) =>
    RootIndexed.observedPositionAtGeneration initial d φ k
      (field.reindex Sum.inl)
  let nSelectedBRWPopulationOrderKey := fun k
      (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
      (field : RootIndexed.StepField Root α Mark) =>
    RootIndexed.observedPositionAtGeneration initial d φ k field
  let nSelectedBRWPopulation := fun k
      (_ : RootIndexed.StepField (Root ⊕ Root) α Mark)
      (field : RootIndexed.StepField Root α Mark) =>
    RootIndexed.selectedPopulationTotalized N roots initial d φ k field
  let P := RootIndexed.stepFieldLaw (Root := Root ⊕ Root) μ
  let U : RootIndexed.StepField (Root ⊕ Root) α Mark →
      RootIndexed.StepField Root α Mark := RootIndexed.StepField.left
  let V := RootIndexed.rankInstalledField selectedBRWPopulationOrderKey nSelectedBRWPopulationOrderKey selectedBRWPopulationFinset nSelectedBRWPopulation
    RootIndexed.StepField.left RootIndexed.StepField.right n
  have hU : Measurable U := by
    change Measurable (RootIndexed.StepField.reindex Sum.inl)
    apply measurable_pi_iff.mpr
    intro r
    apply measurable_pi_iff.mpr
    intro u
    exact (measurable_pi_apply u).comp (measurable_pi_apply (Sum.inl r))
  have hVlaw := RootIndexed.rankInstalledField_causalPopulation_measurable_law
    μ N roots initial d hd φ hφ selectedBRWPopulation hselectedBRWPopulationFiniteSlices n
  exact ProbabilityTheory.Coupling.ofVariablesOfLaws P U V hU hVlaw.1
    (RootIndexed.stepFieldLaw (Root := Root) μ)
    (RootIndexed.stepFieldLaw (Root := Root) μ)
    (RootIndexed.stepFieldLaw_reindex μ Sum.inl Sum.inl_injective)
    hVlaw.2

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
