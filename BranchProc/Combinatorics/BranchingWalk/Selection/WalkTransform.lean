/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Selection.Contain

namespace BranchProc

/-!
# Selection transforms on branching walks

A `WalkTransform` is a map `BranchingWalk → BranchingWalk` that always
selects a sub-walk: the image is contained in its input in the `SelectContain`
order. Parent closure follows from the prefix definition of survival and is not
an additional property of the selection mechanism. Containment does not provide
an ordered-step structure after selection; reindexing and ordering are handled
separately.

This whole-walk transform is distinct from the one-generation candidate rule
in `Selection/Basic.lean`. Capacity-bounded transforms are defined alongside
bounded branching walks in `Selection/NSelection/Walk/BranchingWalk.lean`.

## Public declarations

Each transform returns a branching walk contained in its input under the
prefix-based survival order:

\[
\forall \beta,\qquad
\operatorname{SelectContain}\bigl(T(\beta),\beta\bigr).
\]

* `Combinatorics.Branching.RootIndexed.WalkTransform Root α Mark Position`
  is a map on root-indexed branching walks whose output satisfies
  `SelectContain (M β) β` for every input `β`.
* `BranchProc.Combinatorics.Branching.RootIndexed.WalkTransform.ext` gives extensionality
  from pointwise equality of selected walks.
* `Combinatorics.Branching.WalkTransform α Mark Position` is the single-root
  specialization using `PUnit` as the root type.
-/

@[expose] public section

namespace Combinatorics

namespace Branching

open Combinatorics.UlamHarris

/-- A deterministic selection mechanism: a map on branching walks that keeps a
sub-walk of its input, in the `SelectContain` order. -/
structure RootIndexed.WalkTransform
    (Root α Mark Position : Type*) [LT α] where
  /-- The selected sub-walk. -/
  select : RootIndexed.BranchingWalk Root α Mark Position →
    RootIndexed.BranchingWalk Root α Mark Position
  /-- Selection keeps only particles and children that were already survive. -/
  contained : ∀ β, RootIndexed.SelectContain (select β) β

instance (Root α Mark Position : Type*) [LT α] :
    CoeFun (RootIndexed.WalkTransform Root α Mark Position)
      (fun _ => RootIndexed.BranchingWalk Root α Mark Position →
        RootIndexed.BranchingWalk Root α Mark Position) :=
  ⟨RootIndexed.WalkTransform.select⟩

namespace RootIndexed.WalkTransform

variable {Root α Mark Position : Type*} [LT α]

@[ext] theorem ext
    {M M' : RootIndexed.WalkTransform Root α Mark Position}
    (h : ∀ β, M.select β = M'.select β) : M = M' := by
  obtain ⟨sel, con⟩ := M
  obtain ⟨sel', con'⟩ := M'
  have hsel : sel = sel' := funext h
  cases hsel
  rw [Subsingleton.elim con con']

end RootIndexed.WalkTransform

/-- A single-root selection mechanism. -/
abbrev WalkTransform (α Mark Position : Type*) [LT α] :=
  RootIndexed.WalkTransform PUnit.{1} α Mark Position

end Branching

end Combinatorics
