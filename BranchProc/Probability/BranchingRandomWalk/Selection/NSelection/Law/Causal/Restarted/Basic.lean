/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Population.Offspring

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Population
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Admissible.Real
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Capacity.Basic
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.RelativePosition.Real
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.GenerationUpdate
import BranchProc.Probability.BranchingRandomWalk.Coupling.Field.Position

namespace BranchProc

/-!
# Restarted real-position selected population and its first-\(N\) coupling

## Public declarations

- `RootIndexed.adaptedTargetField`: Rank installation with any finite adapted target population.

- `RootIndexed.restartedRealPositionSelectedBRWPopulation` is the causal BRW population selected on the left coordinate of a two-copy
  step field by the restarted real-position windows.
- `RootIndexed.restartedRealPositionSelectedBRWPopulation_finiteSlices` proves every slice is
  finite, and `restartedRealPositionSelectedBRWPopulationSlice` represents its slice by a
  `Finset`.
- `RootIndexed.restartedRealPositionNSelectedBRWField` recursively installs the
  selected population's steps at equal-rank particles of the totalized
  first-`N` population; its value at
  stage `n` is a step field on the original root set.
- `RootIndexed.restartedRealPositionNSelectedBRWPopulation` evaluates the
  totalized first-`N` population on that matched field at generation `n`.

Write \(P_n(\omega)\) for the finite restarted selected-population slice,
\(V_n(\omega)\) for the matched field at stage \(n\), and
\(P_n^{(N)}(\omega)\) for the first-\(N\) population.  The definitions give

\[
  P_n(\omega) = \operatorname{FiniteSlices.toFinset}(n,\omega), \qquad
  P_n^{(N)}(\omega) = \operatorname{SelectedPopulationTotalized}(N,V_n(\omega)).
\]
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling

/-- The restarted selected BRW population, realized on the left half of the
common two-copy pre-sampled field used by rank installation. -/
noncomputable def RootIndexed.restartedRealPositionSelectedBRWPopulation
    {Root α Mark : Type*}
    [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (initialPosition : Root → ℝ) (d : Mark → ℝ) (hd : Measurable d)
    (initial : Finset (RootIndexed.TreeNode Root α))
    (hinitialDepth : ∀ p ∈ initial, p.2.length = 0)
    (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (upper : ℕ → ℝ) (hupper : ∀ k, window k ⊆ Set.Iic (upper k)) :
    RootIndexed.CausalPopulation
      (RootIndexed.StepField (Root ⊕ Root) α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark))
      RootIndexed.StepField.left := by
  let selectedBRWPopulation := RootIndexed.CausalPopulation.ofRestartedRealPositionSets
    initialPosition d hd initial hinitialDepth cutoff window hwindow upper hupper
  have hleft : ∀ k, @Measurable
      (RootIndexed.StepField (Root ⊕ Root) α Mark)
      (RootIndexed.StepField Root α Mark)
      (RootIndexed.stepFiltration
        (Root := Root ⊕ Root) (α := α) (X := Mark) k)
      (RootIndexed.stepFiltration
        (Root := Root) (α := α) (X := Mark) k)
      RootIndexed.StepField.left := by
    intro k
    rw [show RootIndexed.StepField.left =
      (RootIndexed.StepField.reindex Sum.inl :
        RootIndexed.StepField (Root ⊕ Root) α Mark →
          RootIndexed.StepField Root α Mark) by rfl]
    exact RootIndexed.StepField.reindex_filtration_measurable
      (X := Mark) Sum.inl k
  exact selectedBRWPopulation.pullback RootIndexed.StepField.left
    hleft
    (by rfl)

theorem RootIndexed.restartedRealPositionSelectedBRWPopulation_finiteSlices
    {Root α Mark : Type*}
    [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (initialPosition : Root → ℝ) (d : Mark → ℝ) (hd : Measurable d)
    (initial : Finset (RootIndexed.TreeNode Root α))
    (hinitialDepth : ∀ p ∈ initial, p.2.length = 0)
    (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (upper : ℕ → ℝ) (hupper : ∀ k, window k ⊆ Set.Iic (upper k)) :
    (RootIndexed.restartedRealPositionSelectedBRWPopulation initialPosition d hd initial
      hinitialDepth cutoff window hwindow upper hupper).FiniteSlices := by
  intro n field
  unfold RootIndexed.restartedRealPositionSelectedBRWPopulation
  rw [RootIndexed.CausalPopulation.pullback_population]
  exact RootIndexed.CausalPopulation.ofRestartedRealPositionSets_finiteSlices
    initialPosition d hd initial hinitialDepth cutoff window hwindow upper hupper
    n (RootIndexed.StepField.left field)

/-- The finite presentation of one restarted selected BRW slice used by the
concrete first-`N` coupling algorithm. Finiteness remains a theorem about the
set-valued BRW population rather than part of the population type. -/
noncomputable def RootIndexed.restartedRealPositionSelectedBRWPopulationSlice
    {Root α Mark : Type*}
    [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (initialPosition : Root → ℝ) (d : Mark → ℝ) (hd : Measurable d)
    (initial : Finset (RootIndexed.TreeNode Root α))
    (hinitialDepth : ∀ p ∈ initial, p.2.length = 0)
    (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ k, MeasurableSet (window k))
    (upper : ℕ → ℝ) (hupper : ∀ k, window k ⊆ Set.Iic (upper k))
    (n : ℕ) (field : RootIndexed.StepField (Root ⊕ Root) α Mark) :
    Finset (RootIndexed.TreeNode Root α) :=
  (RootIndexed.restartedRealPositionSelectedBRWPopulation_finiteSlices initialPosition d hd
    initial hinitialDepth cutoff window hwindow upper hupper).toFinset n field

/-- Rank installation with any finite target population on its own field. -/
noncomputable def RootIndexed.adaptedTargetField
    {Root α Mark : Type*} [LinearOrder (RootIndexed.TreeNode Root α)]
    (target : ℕ → RootIndexed.StepField Root α Mark → Finset (RootIndexed.TreeNode Root α))
    (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (source : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark → Finset (RootIndexed.TreeNode Root α)) :
    ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark → RootIndexed.StepField Root α Mark :=
  RootIndexed.rankInstalledField
    (fun k field p => RootIndexed.observedPositionAtGeneration initialPosition d id k
      (RootIndexed.StepField.left field) p)
    (fun k _ field p => RootIndexed.observedPositionAtGeneration initialPosition d id k field p)
    source (fun k _ β => target k β) RootIndexed.StepField.left RootIndexed.StepField.right

/-- Deterministic-capacity specialization of the generic rank-installed field. -/
noncomputable def RootIndexed.restartedRealPositionSelectedBRWFieldWithCapacity
    {Root α Mark : Type*}
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initialPosition : Root → ℝ)
    (d : Mark → ℝ)
    (selectedBRWPopulation : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α)) :
    ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      RootIndexed.StepField Root α Mark :=
  RootIndexed.adaptedTargetField
    (fun k field => RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initialPosition d id k field)
    initialPosition d selectedBRWPopulation

/-- Fixed-capacity specialization. -/
noncomputable def RootIndexed.restartedRealPositionNSelectedBRWField
    {Root α Mark : Type*}
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initialPosition : Root → ℝ)
    (d : Mark → ℝ)
    (selectedBRWPopulation : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α)) :
    ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      RootIndexed.StepField Root α Mark :=
  RootIndexed.restartedRealPositionSelectedBRWFieldWithCapacity (fun _ => N) roots initialPosition d selectedBRWPopulation

/-- The first-`N` population evaluated on its finite rank-installed field. -/
noncomputable def RootIndexed.restartedRealPositionSelectedBRWPopulationWithCapacity
    {Root α Mark : Type*}
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initialPosition : Root → ℝ)
    (d : Mark → ℝ)
    (selectedBRWPopulation : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (n : ℕ) (field : RootIndexed.StepField (Root ⊕ Root) α Mark) :
    Finset (RootIndexed.TreeNode Root α) :=
  RootIndexed.selectedPopulationTotalizedWithCapacity capacity roots initialPosition d id n
    (RootIndexed.restartedRealPositionSelectedBRWFieldWithCapacity capacity roots initialPosition d
      selectedBRWPopulation n field)

/-- Fixed-capacity specialization. -/
noncomputable def RootIndexed.restartedRealPositionNSelectedBRWPopulation
    {Root α Mark : Type*}
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initialPosition : Root → ℝ)
    (d : Mark → ℝ)
    (selectedBRWPopulation : ℕ → RootIndexed.StepField (Root ⊕ Root) α Mark →
      Finset (RootIndexed.TreeNode Root α))
    (n : ℕ) (field : RootIndexed.StepField (Root ⊕ Root) α Mark) :
    Finset (RootIndexed.TreeNode Root α) :=
  RootIndexed.restartedRealPositionSelectedBRWPopulationWithCapacity (fun _ => N) roots initialPosition d selectedBRWPopulation n field

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection

end
