/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Basic.Genealogy.Descendant

namespace BranchProc

/-!
# Ancestor relations

`IsAncestor β p q` is defined by `IsDescendant β q p`, as recorded by
`isAncestor_iff_isDescendant`. `isAncestor_refl` and `isAncestor_trans`
prove reflexivity and transitivity; `fst_eq_of_isAncestor` gives equality of
roots, and `generation_eq_generation_add_of_isAncestor` gives
`generation p.2 = generation q.2 + generationAfter q.2 p.2`.

The set `ancestors β p` consists of the `q` with `IsDescendant β q p`, while
`ancestorsAt β p k` additionally requires `generationAfter q.2 p.2 = k`.
`mem_ancestors_iff` and `mem_ancestorsAt_iff` characterize membership;
`mem_ancestors_of_mem_ancestorsAt` and
`generationAfter_of_mem_ancestorsAt` project the defining conditions.
`disjoint_ancestorsAt` proves distinct distance slices disjoint, and
`mem_ancestors_iff_exists_mem_ancestorsAt` states
`q ∈ ancestors β p ↔ ∃ k, q ∈ ancestorsAt β p k`.

## Public declarations

Ancestorhood reverses the descendant relation; the generation identity is

\[
\operatorname{IsAncestor}_\beta(p,q)
\iff \operatorname{IsDescendant}_\beta(q,p),
\qquad
\operatorname{generation}(p.2)
=\operatorname{generation}(q.2)+\operatorname{generationAfter}(q.2,p.2).
\]

* `IsAncestor β p q` is defined by `IsDescendant β q p`.
* `isAncestor_iff_isDescendant` states
  `IsAncestor β p q ↔ IsDescendant β q p`.
* `isAncestor_refl` and `isAncestor_trans` give reflexivity and transitivity
  of `IsAncestor`.
* `fst_eq_of_isAncestor` gives `q.1 = p.1` when `IsAncestor β p q`.
* `generation_eq_generation_add_of_isAncestor` gives
  `generation p.2 = generation q.2 + generationAfter q.2 p.2`.
* `ancestors β p` is `{q | IsAncestor β p q}`; `ancestorsAt β p k` adds
  `generationAfter q.2 p.2 = k`.
* `mem_ancestors_iff` and `mem_ancestorsAt_iff` characterize membership in
  these two sets.
* `mem_ancestors_of_mem_ancestorsAt` and
  `generationAfter_of_mem_ancestorsAt` project the defining conditions.
* `disjoint_ancestorsAt` states that `ancestorsAt β p k` and
  `ancestorsAt β p l` are disjoint when `k ≠ l`.
* `mem_ancestors_iff_exists_mem_ancestorsAt` states
  `q ∈ ancestors β p ↔ ∃ k, q ∈ ancestorsAt β p k`.
-/

@[expose] public section

namespace Combinatorics.Branching

open _root_.BranchProc.Combinatorics.UlamHarris

variable {Root α Mark Position : Type*}

/-- `q` is an ancestor of `p` when `p` is a descendant of `q`. The relation is the converse of
`IsDescendant`, kept as its own name because the statements about ancestors read the other way. -/
def IsAncestor (β : RootIndexed.BranchingWalk Root α Mark Position) (p q : RootIndexed.TreeNode Root α) : Prop :=
  IsDescendant β q p

theorem isAncestor_iff_isDescendant (β : RootIndexed.BranchingWalk Root α Mark Position)
    (p q : RootIndexed.TreeNode Root α) : IsAncestor β p q ↔ IsDescendant β q p := Iff.rfl

/-- Every particle is an ancestor of itself. -/
theorem isAncestor_refl (β : RootIndexed.BranchingWalk Root α Mark Position) (p : RootIndexed.TreeNode Root α) :
    IsAncestor β p p :=
  isDescendant_refl β p

/-- An ancestor sits at the same root as the particle it is an ancestor of. -/
theorem fst_eq_of_isAncestor (β : RootIndexed.BranchingWalk Root α Mark Position)
    {p q : RootIndexed.TreeNode Root α} (h : IsAncestor β p q) : q.1 = p.1 :=
  (fst_eq_of_isDescendant β h).symm

/-- An ancestor's generation is the generation of the descendant minus the generations between them,
read the other way round from `generation_eq_generation_add_of_isDescendant`. -/
theorem generation_eq_generation_add_of_isAncestor (β : RootIndexed.BranchingWalk Root α Mark Position)
    {p q : RootIndexed.TreeNode Root α} (h : IsAncestor β p q) :
    generation p.2 = generation q.2 + generationAfter q.2 p.2 :=
  generation_eq_generation_add_of_isDescendant β h

/-- Ancestors compose: an ancestor of an ancestor is an ancestor, which is what makes the ancestors
of a particle a chain. -/
theorem isAncestor_trans (β : RootIndexed.BranchingWalk Root α Mark Position)
    {p q r : RootIndexed.TreeNode Root α} (hpq : IsAncestor β p q) (hqr : IsAncestor β q r) :
    IsAncestor β p r :=
  isDescendant_trans β hqr hpq

/-- The ancestors of a particle: the particles of which it is a descendant. -/
def ancestors (β : RootIndexed.BranchingWalk Root α Mark Position) (p : RootIndexed.TreeNode Root α) :
    Set (RootIndexed.TreeNode Root α) :=
  {q | IsAncestor β p q}

@[simp] theorem mem_ancestors_iff (β : RootIndexed.BranchingWalk Root α Mark Position)
    (p q : RootIndexed.TreeNode Root α) : q ∈ ancestors β p ↔ IsDescendant β q p := Iff.rfl

/-- The ancestors of a particle exactly `k` generations above it. -/
def ancestorsAt (β : RootIndexed.BranchingWalk Root α Mark Position) (p : RootIndexed.TreeNode Root α) (k : ℕ) :
    Set (RootIndexed.TreeNode Root α) :=
  {q | IsAncestor β p q ∧ generationAfter q.2 p.2 = k}

@[simp] theorem mem_ancestorsAt_iff (β : RootIndexed.BranchingWalk Root α Mark Position)
    (p : RootIndexed.TreeNode Root α) (k : ℕ) (q : RootIndexed.TreeNode Root α) :
    q ∈ ancestorsAt β p k ↔ IsAncestor β p q ∧ generationAfter q.2 p.2 = k :=
  Iff.rfl

/-- A distance slice consists of ancestors. -/
theorem mem_ancestors_of_mem_ancestorsAt (β : RootIndexed.BranchingWalk Root α Mark Position)
    {p : RootIndexed.TreeNode Root α} {k : ℕ} {q : RootIndexed.TreeNode Root α} (hq : q ∈ ancestorsAt β p k) :
    q ∈ ancestors β p :=
  hq.1

/-- On a distance slice, the number of generations above the particle is the one cutting it. -/
theorem generationAfter_of_mem_ancestorsAt (β : RootIndexed.BranchingWalk Root α Mark Position)
    {p : RootIndexed.TreeNode Root α} {k : ℕ} {q : RootIndexed.TreeNode Root α} (hq : q ∈ ancestorsAt β p k) :
    generationAfter q.2 p.2 = k :=
  hq.2

/-- Different distances above a particle give disjoint sets of ancestors. -/
theorem disjoint_ancestorsAt (β : RootIndexed.BranchingWalk Root α Mark Position) (p : RootIndexed.TreeNode Root α)
    {k l : ℕ} (hkl : k ≠ l) : Disjoint (ancestorsAt β p k) (ancestorsAt β p l) := by
  rw [Set.disjoint_left]
  intro q hq hr
  exact hkl (by rw [← hq.2, hr.2])

/-- An ancestor lies in one of the distance slices, so those slices partition the ancestors. -/
theorem mem_ancestors_iff_exists_mem_ancestorsAt (β : RootIndexed.BranchingWalk Root α Mark Position)
    (p q : RootIndexed.TreeNode Root α) :
    q ∈ ancestors β p ↔ ∃ k : ℕ, q ∈ ancestorsAt β p k :=
  ⟨fun hq => ⟨generationAfter q.2 p.2, hq, rfl⟩, fun ⟨_, hq⟩ => hq.1⟩


end Combinatorics.Branching

end
