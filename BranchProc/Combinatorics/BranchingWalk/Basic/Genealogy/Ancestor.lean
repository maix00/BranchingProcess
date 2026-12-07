/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Basic.Survival.Basic
public import BranchProc.Combinatorics.UlamHarris.Relation

namespace BranchProc

/-!
# Ancestors in a branching walk

## Public declarations

* `IsAncestor β p q` and `isAncestor_iff_isDescendant` read both relations
  in traversal order: `p` is the ancestor and `q` its descendant.
* `isAncestor_refl`, `isAncestor_trans`, `fst_eq_of_isAncestor`, and
  `generation_eq_generation_add_of_isAncestor` give the preorder, equal roots,
  and `generation q.2 = generation p.2 + generationAfter p.2 q.2`.
* `IsAncestor.structural` forgets survival and gives structural ancestry.
* `isAncestor_iff_structural_and_surviveAlong` identifies the additional
  requirement: every edge from `p` to `q` is present.
* `isAncestor_of_structural_of_mem_survivingParticles` and
  `isAncestor_iff_structural_of_mem_survivingParticles` recover realized ancestry
  from structural ancestry when `q` belongs to the root-generated population.
* `ancestors β p` and `ancestorsAt β p k` collect the ancestors of `p`,
  respectively all and those at distance `k`. `mem_ancestors_iff` and
  `mem_ancestorsAt_iff` expose their defining predicates.
* `mem_ancestors_of_mem_ancestorsAt` and `generationAfter_of_mem_ancestorsAt`
  project the two conditions. `disjoint_ancestorsAt` separates distinct
  distances, and `mem_ancestors_iff_exists_mem_ancestorsAt` gives their union.

Realized ancestry tests the suffix starting at the ancestor address. It does
not require the path from the root to that ancestor to be present. Structural
ancestry alone therefore implies realized ancestry only with an additional
survival condition, as specified by the equivalences above.
-/

@[expose] public section

namespace Combinatorics.Branching

open _root_.BranchProc.Combinatorics.UlamHarris

variable {Root α Mark Position : Type*}

/-- `p` is an ancestor of `q` along the present edges of the step field.
Both ancestry predicates use the traversal order `(ancestor, descendant)`. -/
def IsAncestor (β : RootIndexed.BranchingWalk Root α Mark Position) (p q : RootIndexed.TreeNode Root α) : Prop :=
  IsDescendant β p q

theorem isAncestor_iff_isDescendant (β : RootIndexed.BranchingWalk Root α Mark Position)
    (p q : RootIndexed.TreeNode Root α) : IsAncestor β p q ↔ IsDescendant β p q := Iff.rfl

/-- Every particle is an ancestor of itself. -/
theorem isAncestor_refl (β : RootIndexed.BranchingWalk Root α Mark Position) (p : RootIndexed.TreeNode Root α) :
    IsAncestor β p p :=
  isDescendant_refl β p

/-- An ancestor sits at the same root as the particle it is an ancestor of. -/
theorem fst_eq_of_isAncestor (β : RootIndexed.BranchingWalk Root α Mark Position)
    {p q : RootIndexed.TreeNode Root α} (h : IsAncestor β p q) : q.1 = p.1 :=
  fst_eq_of_isDescendant β h

/-- The descendant generation is the ancestor generation plus the suffix length. -/
theorem generation_eq_generation_add_of_isAncestor (β : RootIndexed.BranchingWalk Root α Mark Position)
    {p q : RootIndexed.TreeNode Root α} (h : IsAncestor β p q) :
    generation q.2 = generation p.2 + generationAfter p.2 q.2 :=
  generation_eq_generation_add_of_isDescendant β h

/-- Ancestors compose: an ancestor of an ancestor is an ancestor, which is what makes the ancestors
of a particle a chain. -/
theorem isAncestor_trans (β : RootIndexed.BranchingWalk Root α Mark Position)
    {p q r : RootIndexed.TreeNode Root α} (hpq : IsAncestor β p q) (hqr : IsAncestor β q r) :
    IsAncestor β p r :=
  isDescendant_trans β hpq hqr

/-- Realized ancestry always gives structural ancestry. -/
theorem IsAncestor.structural (β : RootIndexed.BranchingWalk Root α Mark Position)
    {p q : RootIndexed.TreeNode Root α} (h : IsAncestor β p q) :
    RootIndexed.IsAncestor p q := by
  obtain ⟨t, rfl, _⟩ := h
  exact ⟨rfl, ⟨t, rfl⟩⟩

/-- The structural suffix must consist entirely of present edges. -/
theorem isAncestor_iff_structural_and_surviveAlong
    (β : RootIndexed.BranchingWalk Root α Mark Position) (p q : RootIndexed.TreeNode Root α) :
    IsAncestor β p q ↔ RootIndexed.IsAncestor p q ∧
      surviveAlong (β.step p.1) p.2 (q.2.drop p.2.length) := by
  constructor
  · intro h
    refine ⟨h.structural β, ?_⟩
    obtain ⟨t, rfl, hs⟩ := h
    simpa using hs
  · rintro ⟨⟨hr, t, ht⟩, hs⟩
    have hq : q = (p.1, p.2 ++ t) := Prod.ext hr.symm ht.symm
    subst q
    exact ⟨t, rfl, by simpa using hs⟩

/-- A surviving descendant makes every structural suffix a realized path. -/
theorem isAncestor_of_structural_of_mem_survivingParticles
    (β : RootIndexed.BranchingWalk Root α Mark Position)
    {p q : RootIndexed.TreeNode Root α} (h : RootIndexed.IsAncestor p q)
    (hq : q ∈ survivingParticles β) : IsAncestor β p q := by
  obtain ⟨hr, t, ht⟩ := h
  have heq : q = (p.1, p.2 ++ t) := Prod.ext hr.symm ht.symm
  subst q
  have hs := (mem_survivingParticles_iff_surviveAlong β p.1 (p.2 ++ t)).mp hq
  exact ⟨t, rfl, by simpa using ((surviveAlong_append (β.step p.1) [] p.2 t).mp hs).2⟩

/-- On a surviving descendant, realized and structural ancestry coincide. -/
theorem isAncestor_iff_structural_of_mem_survivingParticles
    (β : RootIndexed.BranchingWalk Root α Mark Position)
    {p q : RootIndexed.TreeNode Root α} (hq : q ∈ survivingParticles β) :
    IsAncestor β p q ↔ RootIndexed.IsAncestor p q :=
  ⟨fun h => h.structural β, fun h => isAncestor_of_structural_of_mem_survivingParticles β h hq⟩

/-- The ancestors of a particle: the particles of which it is a descendant. -/
def ancestors (β : RootIndexed.BranchingWalk Root α Mark Position) (p : RootIndexed.TreeNode Root α) :
    Set (RootIndexed.TreeNode Root α) :=
  {q | IsAncestor β q p}

@[simp] theorem mem_ancestors_iff (β : RootIndexed.BranchingWalk Root α Mark Position)
    (p q : RootIndexed.TreeNode Root α) : q ∈ ancestors β p ↔ IsDescendant β q p := Iff.rfl

/-- The ancestors of a particle exactly `k` generations above it. -/
def ancestorsAt (β : RootIndexed.BranchingWalk Root α Mark Position) (p : RootIndexed.TreeNode Root α) (k : ℕ) :
    Set (RootIndexed.TreeNode Root α) :=
  {q | IsAncestor β q p ∧ generationAfter q.2 p.2 = k}

@[simp] theorem mem_ancestorsAt_iff (β : RootIndexed.BranchingWalk Root α Mark Position)
    (p : RootIndexed.TreeNode Root α) (k : ℕ) (q : RootIndexed.TreeNode Root α) :
    q ∈ ancestorsAt β p k ↔ IsAncestor β q p ∧ generationAfter q.2 p.2 = k :=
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
