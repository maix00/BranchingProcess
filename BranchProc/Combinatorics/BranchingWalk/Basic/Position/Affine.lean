/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Basic.Position.DisplacementMap
import Mathlib.Tactic.Ring

namespace BranchProc

/-!
# Affine increments on realized paths

## Public declarations

- `BranchProc.Combinatorics.Branching.displaceWith_affine`: on a surviving path of length
  `n`, replacing each increment `d e` by `a * d e + b` changes displacement
  to `a * displacement + n * b`. No probability or order hypothesis is used.
  Survival is essential: absent edges use zero defaults, not the affine image
  of zero. Marks need no algebraic structure; the displacement ring is arbitrary.
-/

@[expose] public section

namespace Combinatorics.Branching

/-- Affine changes accumulate with one constant term for each present edge. -/
theorem displaceWith_affine {α Mark R : Type*} [CommRing R]
    (d : Mark → R) (a b : R) (field : StepField α Mark)
    (v p : Combinatorics.UlamHarris.TreeNode α) (h : surviveAlong field v p) :
    displaceWith (fun e => a * d e + b) field v p =
      a * displaceWith d field v p + (p.length : R) * b := by
  induction p generalizing v with
  | nil => simp
  | cons i p ih =>
    obtain ⟨hi, hp⟩ := (surviveAlong_cons field v i p).mp h
    obtain ⟨e, he⟩ := hi
    rw [displaceWith_cons, displaceWith_cons, ih _ hp]
    simp only [Step.map, he, Option.map_some, value', Option.getD_some,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

end Combinatorics.Branching
