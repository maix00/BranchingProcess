/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Walk.Basic
public import Mathlib.Logic.Equiv.Basic

namespace BranchProc

/-!
# Singleton walks as optional increment sequences

Every singleton-slot walk is determined by its initial position and the
optional mark on each generation edge:

\[
\operatorname{Walk}(Mark,Position)
\simeq Position\times(\mathbb{N}\to\operatorname{Option}(Mark)),
\qquad
\operatorname{TreeNode}(\mathrm{PUnit})\simeq\mathbb{N}.
\]

## Public declarations

* `BranchProc.Combinatorics.Branching.Walk.nodeEquivNat` identifies `TreeNode PUnit` with
  `ℕ` by address length and `lineNode`.
* `BranchProc.Combinatorics.Branching.Walk.equivInitialOptionalIncrements` identifies a
  singleton-slot walk with `Position × (ℕ → Option Mark)`. The option value
  retains every absent edge, including those after extinction.
-/

@[expose] public section

namespace Combinatorics.Branching.Walk

open _root_.BranchProc.Combinatorics.UlamHarris

variable {Mark Position : Type*}

/-- Addresses in a singleton-slot tree are indexed by their generation. -/
def nodeEquivNat : Combinatorics.UlamHarris.TreeNode PUnit ≃ ℕ where
  toFun := List.length
  invFun := lineNode
  left_inv := fun u => (eq_lineNode_length u).symm
  right_inv := lineNode_length

/-- A singleton walk is equivalent to its initial position and its sequence
of possibly absent increments. -/
def equivInitialOptionalIncrements :
    Walk Mark Position ≃ Position × (ℕ → Option Mark) where
  toFun walk := (walk.initial PUnit.unit, increments walk)
  invFun data := ofOptionalIncrements data.1 data.2
  left_inv walk := by
    apply RootIndexed.BranchingWalk.ext
    · funext root
      cases root
      funext u i
      rw [eq_lineNode_length u]
      simp [ofOptionalIncrements, increments]
    · funext root
      cases root
      rfl
  right_inv data := by
    rcases data with ⟨initial, increment⟩
    simp

end Combinatorics.Branching.Walk

end
