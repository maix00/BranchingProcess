/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.RootIndexed
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Field.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BranchProc

/-!
# Affine covariance of the actual selected population

## Public declarations

- `RootIndexed.selectedPopulationTotalized_affine`: multiplying root positions
  by `a > 0` and replacing increments `d e` by `a * d e + b` preserves every
  selected address, at every generation, including the inadmissible fallback.
  Marks, ties and root labels are unchanged. No law or moment assumption is used.

This applies an affine map to marks; it does not reorder offspring slots or
relabel descendant addresses. The depth-n positions change to `a * x + n * b`
only on realized paths. Absent edges keep their zero defaults.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.Combinatorics.Selection.NSelection

/-- Positive affine changes of realized positions preserve the actual selected
addresses, with the same tie-breaking order and the same totalized fallback. -/
theorem selectedPopulationTotalized_affine {Root α Mark : Type*}
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (N : ℕ) (roots : Finset Root) (initial : Root → ℝ) (d : Mark → ℝ)
    (a b : ℝ) (ha : 0 < a) (field : RootIndexed.StepField Root α Mark) :
    ∀ n, selectedPopulationTotalized N roots (fun r => a * initial r)
      (fun e => a * d e + b) id n field =
        selectedPopulationTotalized N roots initial d id n field := by
  intro n
  induction n generalizing field with
  | zero => rfl
  | succ n ih =>
    simp only [selectedPopulationTotalized_succ, ih]
    apply selectFirstNFromSetTotalized_congr_key
    have hposition (p : RootIndexed.TreeNode Root α)
        (hp : p ∈ Population.childrenAtGeneration n
          (selectedPopulationTotalized N roots initial d id n field) field) :
        observedPositionAtGeneration (fun r => a * initial r)
            (fun e => a * d e + b) id (n + 1) field p =
          a * observedPositionAtGeneration initial d id (n + 1) field p +
            ((n + 1 : ℕ) : ℝ) * b := by
      have hdepth := Population.childrenAtGeneration_depth n _ field p hp
      obtain ⟨q, hq, _, i, hi, rfl⟩ :=
        (Population.mem_childrenAtGeneration_iff n _ field p).mp hp
      have hpath := (surviveAlong_append_singleton (field q.1) [] q.2 i).2
        ⟨selectedPopulationTotalized_surviveAlong N roots initial d id n field q hq, hi⟩
      simp only [observedPositionAtGeneration, positionAtGeneration, hdepth, ite_true, id_eq]
      simpa only [hdepth] using position_affine initial d a b field
        (RootIndexed.childAddress q i) hpath
    intro p hp q hq
    simp only [valueKey, Prod.Lex.le_iff, ofLex_toLex]
    rw [hposition p hp, hposition q hq]
    constructor
    · rintro (h | ⟨h, hle⟩)
      · left; nlinarith
      · right; exact ⟨by nlinarith, hle⟩
    · rintro (h | ⟨h, hle⟩)
      · left; nlinarith
      · right; exact ⟨by nlinarith, hle⟩

end ProbabilityTheory.BranchingRandomWalk.RootIndexed
