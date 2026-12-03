/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.Observation.CountingMeasure
public import BranchProc.MeasureTheory.Selection.NSelection.AtRank
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.ParameterizedRootIndexed

namespace BranchProc

/-!
# Ordered positions of the actual selected population

## Public declarations

- `RootIndexed.selectedPopulationEndpointWithParameter_eq_rankZero`: the
  existing endpoint equals rank zero with its existing zero extinction fallback.

- `RootIndexed.selectedPopulationPositionsByRank` observes every ordered
  position of the existing selected population, returning `none` at absent ranks.
- `RootIndexed.selectedPopulationPositionsByRank_zero`: initial ranks equal
  the ordered initial position family, independent of all offspring data.
- `RootIndexed.selectedPopulationPositionsByRank_adapted`: this entire rank
  sequence is measurable at the population's generation, without moment,
  nonempty-offspring or full-capacity assumptions.
- `RootIndexed.selectedPopulationPositionsByRank_measurable`: ambient field
  measurability follows from the same generation-filtration statement.
- `RootIndexed.selectedPopulationPositionsByRank_succ_on_cell`: on a fixed
  current-population cell, the actual successor's complete ordered position
  sequence is the existing full-batch selection observation. Finite left
  sublevels at the active parents suffice, including ties and empty populations.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.Combinatorics.Branching.Population _root_.BranchProc.Combinatorics.Selection.NSelection

/-- Observe all spatial ranks of the actual finite population. This adds no
process recursion and assigns no position to an absent rank. -/
noncomputable def selectedPopulationPositionsByRank
    {Root α : Type*} [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initial : Root → ℝ) (n : ℕ)
    (field : StepField Root α ℝ) : ℕ → Option ℝ :=
  valueAtRankBy? (observedPositionAtGeneration initial id id n field)
    (selectedPopulationTotalized N roots initial id id n field)

/-- Initial ordered values depend only on the finite initial position family;
root/address tie orders need not agree. No offspring randomness is involved. -/
theorem selectedPopulationPositionsByRank_zero
    {Root α : Type*} [LinearOrder Root]
    [DecidableEq (RootIndexed.TreeNode Root α)] [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initial : Root → ℝ) (field : StepField Root α ℝ) :
    selectedPopulationPositionsByRank N roots initial 0 field = valueAtRankBy? initial roots := by
  funext k
  apply valueAtRankBy?_eq_of_countingMeasure
  change (∑ q ∈ initialPopulation (α := α) roots,
    Measure.dirac (observedPositionAtGeneration initial id id 0 field q)) =
      ∑ r ∈ roots, Measure.dirac (initial r)
  rw [initialPopulation, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro r _
  change Measure.dirac (observedPositionAtGeneration initial id id 0 field (r, [])) =
    Measure.dirac (initial r)
  simp [observedPositionAtGeneration, positionAtGeneration, position, displace]

/-- All optional ordered positions are observable in the generation past. -/
theorem selectedPopulationPositionsByRank_adapted
    {Root α : Type*} [Countable Root] [Countable α]
    [DecidableEq (RootIndexed.TreeNode Root α)] [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initial : Root → ℝ) (n : ℕ) :
    Measurable[stepFiltration (Root := Root) (α := α) (X := ℝ) n]
      (selectedPopulationPositionsByRank N roots initial n) := by
  let _ : MeasurableSpace (RootIndexed.TreeNode Root α) := ⊤
  let _ : MeasurableSpace (StepField Root α ℝ) :=
    stepFiltration (Root := Root) (α := α) (X := ℝ) n
  have hp := selectedPopulationTotalized_adapted (α := α)
    N roots initial id measurable_id id measurable_id n
  have hv (q : RootIndexed.TreeNode Root α) :
      Measurable[stepFiltration (Root := Root) (α := α) (X := ℝ) n]
        (fun field => observedPositionAtGeneration initial id id n field q) :=
    positionAtGeneration_measurable initial id measurable_id n q.1 q.2
  apply Measurable.of_eval
  intro k
  exact measurable_valueAtRankBy? _ _ (fun s => hp (measurableSet_singleton s))
    (Set.to_countable _) (measurable_valueKey_lt _ hv) hv k

/-- Ambient measurability follows from adaptation to the generation filtration. -/
theorem selectedPopulationPositionsByRank_measurable
    {Root α : Type*} [Countable Root] [Countable α]
    [DecidableEq (RootIndexed.TreeNode Root α)] [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initial : Root → ℝ) (n : ℕ) :
    Measurable (selectedPopulationPositionsByRank (α := α) N roots initial n) :=
  (selectedPopulationPositionsByRank_adapted N roots initial n).mono
    (stepFiltration (Root := Root) (α := α) (X := ℝ) |>.le n) le_rfl

/-- The actual complete successor observation equals the fresh-batch observation
on every current-population cell, including under-capacity and empty cells. -/
theorem selectedPopulationPositionsByRank_succ_on_cell
    {Root α : Type*} [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initial : Root → ℝ) (n : ℕ)
    (parents : Finset (RootIndexed.TreeNode Root α)) [LinearOrder (parents × α)]
    (field : StepField Root α ℝ)
    (hparents : selectedPopulationTotalized N roots initial id id n field = parents)
    (hfinite : ∀ p ∈ parents, (field p.1 p.2).IsLeftLocallyFinite) :
    selectedPopulationPositionsByRank N roots initial (n + 1) field =
      selectedOffspringPositions N
        (fun (p : parents) x => some (position initial id field p.1.1 p.1.2 + x))
        (fun p : parents => field p.1.1 p.1.2) := by
  funext k
  exact valueAtRankBy?_eq_of_countingMeasure _ _ _ _
    (selectedPopulationTotalized_countingMeasure_succ_on_cell
      N roots initial n parents field hparents hfinite) k

/-- The existing endpoint is rank zero of the actual ordered population,
with exactly its existing zero convention at extinction. -/
theorem selectedPopulationEndpointWithParameter_eq_rankZero
    (m N n : ℕ) [DecidableEq (RootIndexed.TreeNode (Fin m) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (initial : Fin m → ℝ) (field : StepField (Fin m) ℕ ℝ) :
    selectedPopulationEndpointWithParameter m N n (initial, field) =
      (selectedPopulationPositionsByRank N Finset.univ initial n field 0).getD 0 := by
  exact (valueAtRankBy?_getD_zero
    (observedPositionAtGeneration initial id id n field)
    (selectedPopulationTotalized N Finset.univ initial id id n field) 0).symm

end ProbabilityTheory.BranchingRandomWalk.RootIndexed
