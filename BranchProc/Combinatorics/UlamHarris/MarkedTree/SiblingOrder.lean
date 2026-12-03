/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.UlamHarris.MarkedTree.Basic

namespace BranchProc

/-!
# Sibling order of the marks of a marked tree

## Public declarations

A marked tree whose tree enumerates the children of every node from the left
has a distinguished property when the marks are read as the increments that
produced each node: the increment of a later sibling is at least that of an
earlier one. `siblingMonotone` records exactly this condition.

It is the marked-tree side of a parent-closed branching walk: reading a
marked tree as a step field lists the children of `u` in slot order, and
`IsMonotone` of that step is `siblingMonotone` at `u`
(`BranchingWalk.monotone_stepOfMarkedTree_iff` in
`BranchingWalk/MarkedTree/SiblingMonotonicity.lean`).
- `MarkedTree.siblingMonotone M` states that for every realized pair of
  siblings at slots `i < j`, the earlier mark is at most the later mark:
  `M.mark (u ++ [i]) hi ≤ M.mark (u ++ [j]) hj`.

Its condition is
`\(u++[i],u++[j]\in T.carrier\land i<j\Rightarrow
T.mark(u++[i])\le T.mark(u++[j])\)`.
-/

@[expose] public section

namespace Combinatorics

namespace UlamHarris

namespace MarkedTree

variable {α X : Type*} [LT α] [LE X]

/-- The marks of the siblings below a fixed node increase with the slot order:
for `i < j`, whenever both children `u ++ [i]` and `u ++ [j]` are realized, the
mark of the earlier one is at most that of the later one. -/
def siblingMonotone (M : MarkedTree α X) : Prop :=
  ∀ (u : List α) (i j : α)
    (hi : u ++ [i] ∈ M.tree.carrier) (hj : u ++ [j] ∈ M.tree.carrier),
    i < j → M.mark (u ++ [i]) hi ≤ M.mark (u ++ [j]) hj

end MarkedTree

end UlamHarris

end Combinatorics

end
