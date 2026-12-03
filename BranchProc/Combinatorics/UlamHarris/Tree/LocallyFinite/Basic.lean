/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.UlamHarris.Tree.Defs
public import Mathlib.Data.Set.Finite.Basic

namespace BranchProc

/-!
# Locally finite Ulam--Harris trees

A tree is locally finite if every node has only finitely many children. The
child set at an address `u` is `{i | u ++ [i] ∈ T.carrier}`; for addresses not
in the tree this set is empty, so the definition below does not need to assume
`u ∈ T.carrier`.

The type `LocallyFiniteTree α` is the subtype of `Tree α` consisting of the
locally finite trees. Its topology, measurable structure, and metric are in
`Tree/LocallyFinite/Space.lean`.

## Public declarations

- `Tree.IsLocallyFinite T` means
  `∀ u, {i | u ++ [i] ∈ T.carrier}.Finite`; `Tree.LocallyFiniteTree α` is the
  corresponding subtype.
- `Tree.isLocallyFinite_iff` unfolds the predicate, and
  `Tree.children_finite` gives the finite child-label set at every address.

The local-finiteness condition is
`\(\forall u,\ \{i\mid u++[i]\in T.carrier\}\text{ is finite}\)`;
`\(LocallyFiniteTree(\alpha)=\{T:Tree(\alpha)\mid T.IsLocallyFinite\}\)`.
-/

@[expose] public section

namespace Combinatorics

namespace UlamHarris

namespace Tree

variable {α : Type*} [LT α]

/-- A tree is locally finite when every node has finitely many children. -/
def IsLocallyFinite (T : Tree α) : Prop :=
  ∀ u : TreeNode α, {i : α | u ++ [i] ∈ T.carrier}.Finite

/-- The type of locally finite trees. -/
abbrev LocallyFiniteTree (α : Type*) [LT α] :=
  {T : Tree α // T.IsLocallyFinite}

theorem isLocallyFinite_iff (T : Tree α) :
    T.IsLocallyFinite ↔
      ∀ u : TreeNode α, {i : α | u ++ [i] ∈ T.carrier}.Finite :=
  Iff.rfl

theorem children_finite (T : LocallyFiniteTree α) (u : TreeNode α) :
    {i : α | u ++ [i] ∈ T.1.carrier}.Finite :=
  T.2 u

end Tree

end UlamHarris

end Combinatorics

end
