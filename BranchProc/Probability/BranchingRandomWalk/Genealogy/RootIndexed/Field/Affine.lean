/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Field.Positions
public import BranchProc.Combinatorics.BranchingWalk.Basic.Position.Affine
import Mathlib.Tactic.Ring

namespace BranchProc

/-!
# Affine positions in a root-indexed forest

## Public declarations

- `RootIndexed.position_affine`: scaled roots and affine increments give
  position `a * originalPosition + depth * b` on each surviving path.
  Marks are arbitrary and the displacement space is a commutative ring.
  No probability, positivity or measurability hypothesis is used.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.RootIndexed
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris

/-- The constant increment shift occurs once per edge, and never at the root. -/
theorem position_affine {Root α Mark R : Type*} [CommRing R]
    (initial : Root → R) (d : Mark → R) (a b : R)
    (field : RootIndexed.StepField Root α Mark) (p : RootIndexed.TreeNode Root α)
    (h : surviveAlong (field p.1) [] p.2) :
    position (fun r => a * initial r) (fun e => a * d e + b) field p.1 p.2 =
      a * position initial d field p.1 p.2 + (p.2.length : R) * b := by
  simp only [position, RootIndexed.displace]
  rw [displaceWith_affine d a b (field p.1) [] p.2 h]
  ring

end ProbabilityTheory.BranchingRandomWalk.RootIndexed
