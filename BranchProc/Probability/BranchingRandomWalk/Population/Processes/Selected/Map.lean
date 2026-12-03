/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.RootIndexed

namespace BranchProc

/-!
# Changing the representation of offspring marks

## Public declarations

- `RootIndexed.selectedPopulationTotalized_map`: mapping marks by `f` before
  running the selected process is exactly the process with increment map `d ∘ f`.
  All addresses and tie-breaking indices are unchanged. No measurability,
  probability, order preservation of `f`, or nonempty-offspring assumption is
  needed: the observed positions themselves agree, including zero defaults.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.Combinatorics.Selection.NSelection

/-- A coordinatewise mark map commutes with the actual selected-population
recursion when its increment interpretation is composed with the same map. -/
theorem selectedPopulationTotalized_map {Root α Mark Mark' Position Value : Type*}
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [AddCommMonoid Position]
    (N : ℕ) (roots : Finset Root) (initial : Root → Position)
    (d : Mark' → Position) (φ : Position → Value) (f : Mark → Mark')
    (field : RootIndexed.StepField Root α Mark) :
    ∀ n, selectedPopulationTotalized N roots initial d φ n
        (fun r => (field r).map f) =
      selectedPopulationTotalized N roots initial (d ∘ f) φ n field := by
  intro n
  induction n generalizing field with
  | zero => rfl
  | succ n ih =>
    have hchildren (parents : Finset (RootIndexed.TreeNode Root α)) :
        Population.childrenAtGeneration n parents (fun r => (field r).map f) =
          Population.childrenAtGeneration n parents field := by
      ext p
      simp only [Population.childrenAtGeneration, StepField.map_apply,
        survive_map_iff]
    change selectFirstNFromSetTotalized N
        (fun _ : Unit => observedPositionAtGeneration initial d φ (n + 1)
          (fun r => (field r).map f))
        (fun _ => Population.childrenAtGeneration n
          (selectedPopulationTotalized N roots initial d φ n
            (fun r => (field r).map f))
          (fun r => (field r).map f)) () =
      selectFirstNFromSetTotalized N
        (fun _ : Unit => observedPositionAtGeneration initial (d ∘ f) φ (n + 1) field)
        (fun _ => Population.childrenAtGeneration n
          (selectedPopulationTotalized N roots initial (d ∘ f) φ n field) field) ()
    rw [ih]
    simp only [hchildren]
    apply selectFirstNFromSetTotalized_congr_value
    intro p _
    simp [observedPositionAtGeneration, positionAtGeneration, position,
      RootIndexed.displace, displaceWith, StepField.map_map]

end ProbabilityTheory.BranchingRandomWalk.RootIndexed
