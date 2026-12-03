/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.UlamHarris.Tree.Topology.Basic
public import BranchProc.Combinatorics.UlamHarris.Tree.Topology.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
public import Mathlib.Topology.Separation.Basic

namespace BranchProc

/-!
# Borel structure on Ulam--Harris trees

The σ-algebra `instMeasurableSpaceTree` on `Tree α` is the cylinder σ-algebra:
the smallest σ-algebra making every membership evaluation
`T ↦ (u ∈ T.carrier)` measurable. This file compares it with the Borel
σ-algebras of the two topologies of `Tree/Topology/Basic.lean`, for a
countable label type `α`.

* `borel_treePointwiseTopology_eq_cylinder`: the Borel σ-algebra of the
  pointwise topology is exactly the cylinder σ-algebra.
* `cylinder_le_borel_truncation`: the cylinder σ-algebra is contained in the
  Borel σ-algebra of the truncation topology, which is finer. Every truncation
  ball is a countable Boolean combination of cylinder sets.
* `borel_treeTruncationTopology_eq_cylinder_of_countable_balls`: the converse
  holds as soon as the truncation balls form a countable family, because then
  every open set is a countable union of balls. For finitely many labels this
  is verified in `Tree/Topology/FiniteLabels.lean`, giving equality of the three
  σ-algebras. For an infinite label type the balls need not be countable, so
  this criterion does not apply; the general comparison established here is
  only the inclusion `instMeasurableSpaceTree ≤ borel treeTruncationTopology`.

The two local instances on `Prop` fill small gaps in the current mathlib: the
Sierpinski topology on `Prop` is T0, and `MeasurableSpace Prop` is `⊤`, hence
Borel. They are `local`, so importing this file does not alter the instance
graph seen by other files.

## Public declarations

- For countable `α`, `borel_treePointwiseTopology_eq_cylinder` identifies the
  pointwise Borel σ-algebra with `instMeasurableSpaceTree`, and
  `instBorelSpaceTree` registers the resulting Borel-space structure.
- `cylinder_le_borel_of_le h` gives
  `instMeasurableSpaceTree ≤ borel t` whenever `t ≤ treePointwiseTopology`;
  `cylinder_le_borel_truncation` is its truncation-topology specialization.
  `cylinder_lt_borel_truncation_iff_exists_borel_not_cylinder` characterizes
  strictness by the existence of a truncation-Borel set outside the cylinder
  σ-algebra.
- `borel_treeTruncationTopology_eq_cylinder_of_countable_basis` proves
  equality when the truncation topology has a countable basis of cylinder-
  measurable sets. `truncationBall_measurable T n` proves
  `Tree.truncationBall T n` cylinder-measurable.
- `borel_treeTruncationTopology_le_cylinder hball` proves the reverse
  inclusion when the family of truncation balls is countable;
  `borel_treeTruncationTopology_eq_cylinder_of_countable_balls hball` then
  gives equality. `cylinder_lt_borel_truncation_of_not_measurable_ball T n`
  derives strictness from one nonmeasurable ball, and
  `cylinder_lt_borel_truncation_of_exists_not_measurable_ball h` is its
  existential form. Conversely,
  `not_countable_truncationBalls_of_cylinder_lt_borel_truncation h` proves
  that strictness forces the family of truncation balls to be uncountable.
- For countable `Root` and `α`, `borel_pointwiseTopology_eq_cylinder` and
  `instBorelSpace` identify the root-indexed default Borel structure with its
  coordinate cylinder σ-algebra. `cylinder_le_borel_productTruncation` and
  `cylinder_le_borel_uniformTopology` give the two inclusions; the
  `borel_productTruncationTopology_eq_cylinder_of_countable_basis` and
  `borel_uniformTopology_eq_cylinder_of_countable_basis` theorems give
  equality when the corresponding topology has a countable measurable basis.

For countable labels, the principal identity is
`\(\mathcal B(treePointwiseTopology)=instMeasurableSpaceTree\)`. The
truncation topology always satisfies
`\(instMeasurableSpaceTree\le\mathcal B(treeTruncationTopology)\)`;
countability of its truncation-ball basis gives equality.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.Topology

set_option linter.style.haveILetI false

namespace Combinatorics

namespace UlamHarris

local instance instT0SpaceProp : T0Space Prop := by
  rw [t0Space_iff_exists_isOpen_xor_mem]
  intro x y _hxy
  refine ⟨{True}, ?_, ?_⟩
  · exact TopologicalSpace.isOpen_generateFrom_of_mem (by simp)
  · by_cases hx : x <;> by_cases hy : y <;> simp_all [Xor]

local instance instBorelSpaceProp : BorelSpace Prop where
  measurable_eq := by
    rw [borel_eq_top_of_countable]
    rfl

namespace Tree

variable {α : Type*} [LT α]

variable [Countable α]

/-- For the pointwise topology, the Borel σ-algebra on trees is exactly the
cylinder σ-algebra already carried by `Tree α`. -/
theorem borel_treePointwiseTopology_eq_cylinder :
    @borel (Tree α) treePointwiseTopology = instMeasurableSpaceTree := by
  unfold treePointwiseTopology instMeasurableSpaceTree
  rw [borel_comap, ← BorelSpace.measurable_eq (α := List α → Prop)]
  exact MeasurableSpace.comap_comp.symm

/-- For a countable label type, the default topology makes `Tree α` a Borel
space with the cylinder σ-algebra. -/
instance instBorelSpaceTree : BorelSpace (Tree α) :=
  ⟨borel_treePointwiseTopology_eq_cylinder.symm⟩

/-- Every topology finer than the pointwise one (below it in mathlib's lattice
order) has a Borel σ-algebra containing the cylinder σ-algebra. -/
theorem cylinder_le_borel_of_le {t : TopologicalSpace (Tree α)}
    (h : t ≤ treePointwiseTopology) :
    instMeasurableSpaceTree ≤ @borel (Tree α) t := by
  rw [← borel_treePointwiseTopology_eq_cylinder]
  exact borel_anti h

/-- The cylinder σ-algebra is contained in the Borel σ-algebra of the
truncation topology. -/
theorem cylinder_le_borel_truncation :
    instMeasurableSpaceTree ≤ @borel (Tree α) treeTruncationTopology :=
  cylinder_le_borel_of_le treeTruncationTopology_le_pointwise

/-- Strictness of the cylinder/Borel inclusion is exactly the existence of a
set measurable for the truncation Borel σ-algebra but not for the cylinder
σ-algebra. -/
theorem cylinder_lt_borel_truncation_iff_exists_borel_not_cylinder :
    instMeasurableSpaceTree < @borel (Tree α) treeTruncationTopology ↔
      ∃ s, MeasurableSet[@borel (Tree α) treeTruncationTopology] s ∧
        ¬ MeasurableSet s := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h.ne (le_antisymm h.le h')
  · rintro ⟨s, hs, hns⟩
    refine lt_of_le_of_ne cylinder_le_borel_truncation ?_
    intro heq
    exact hns (heq.symm ▸ hs)

/-- The truncation Borel σ-algebra equals the cylinder σ-algebra as soon as
the truncation topology has a countable basis of cylinder-measurable sets. -/
theorem borel_treeTruncationTopology_eq_cylinder_of_countable_basis
    {B : Set (Set (Tree α))}
    (hB : TopologicalSpace.IsTopologicalBasis (t := treeTruncationTopology) B)
    (hcount : B.Countable) (hmeas : ∀ s ∈ B, MeasurableSet s) :
    @borel (Tree α) treeTruncationTopology = instMeasurableSpaceTree :=
  le_antisymm (by
    letI : TopologicalSpace (Tree α) := treeTruncationTopology
    letI : SecondCountableTopology (Tree α) := hB.secondCountableTopology hcount
    rw [hB.borel_eq_generateFrom]
    exact _root_.MeasurableSpace.generateFrom_le hmeas)
    cylinder_le_borel_truncation

/-- A truncation ball is a countable Boolean combination of cylinder sets. -/
theorem truncationBall_measurable (T : Tree α) (n : ℕ) :
    MeasurableSet (Tree.truncationBall T n) := by
  have hset : Tree.truncationBall T n =
      ⋂ u : {u : List α // u.length ≤ n},
        {S : Tree α | u.1 ∈ S.carrier ↔ u.1 ∈ T.carrier} := by
    ext S
    rw [Set.mem_iInter]
    constructor
    · intro h u
      rw [Tree.mem_truncationBall] at h
      have hS : u.1 ∈ S.carrier ↔ u.1 ∈ (S.truncate n).carrier := by
        simp [Tree.mem_truncate, u.2]
      have hT : u.1 ∈ T.carrier ↔ u.1 ∈ (T.truncate n).carrier := by
        simp [Tree.mem_truncate, u.2]
      change u.1 ∈ S.carrier ↔ u.1 ∈ T.carrier
      rw [hS, hT, h]
    · intro h
      rw [Tree.mem_truncationBall]
      ext u
      rw [Tree.mem_truncate, Tree.mem_truncate]
      constructor
      · rintro ⟨hlen, huS⟩
        exact ⟨hlen, (h ⟨u, hlen⟩).1 huS⟩
      · rintro ⟨hlen, huT⟩
        exact ⟨hlen, (h ⟨u, hlen⟩).2 huT⟩
  rw [hset]
  apply MeasurableSet.iInter
  intro u
  by_cases hu : u.1 ∈ T.carrier
  · have hset : {S : Tree α | u.1 ∈ S.carrier ↔ u.1 ∈ T.carrier} =
        {S : Tree α | u.1 ∈ S.carrier} := by
      ext S
      simp [hu]
    rw [hset]
    exact measurableSet_carrier u.1
  · have hset : {S : Tree α | u.1 ∈ S.carrier ↔ u.1 ∈ T.carrier} =
        {S : Tree α | u.1 ∈ S.carrier}ᶜ := by
      ext S
      simp [hu]
    rw [hset]
    exact (measurableSet_carrier u.1).compl

/-- If the truncation balls form a countable family, then every open set of the
truncation topology is a countable union of balls, hence belongs to the
cylinder σ-algebra. This is the only place where the comparison of σ-algebras
needs a countability hypothesis. The criterion is sufficient; no strictness
assertion is made here for infinite label types. -/
theorem borel_treeTruncationTopology_le_cylinder
    (hball : Countable {b : Set (Tree α) // ∃ T n, b = Tree.truncationBall T n}) :
    @borel (Tree α) treeTruncationTopology ≤ instMeasurableSpaceTree := by
  letI : Countable {b : Set (Tree α) // ∃ T n, b = Tree.truncationBall T n} := hball
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  have hsub : ∀ T ∈ s, ∃ n, Tree.truncationBall T n ⊆ s :=
    (isOpen_truncation_iff_ball s).1 hs
  have hset : s = Set.iUnion (fun b : {b : {b : Set (Tree α) //
      ∃ T n, b = Tree.truncationBall T n} // b.1 ⊆ s} => b.1.1) := by
    ext T
    constructor
    · intro hT
      obtain ⟨n, hn⟩ := hsub T hT
      exact Set.mem_iUnion.2
        ⟨⟨⟨Tree.truncationBall T n, ⟨T, n, rfl⟩⟩, hn⟩, Tree.mem_truncationBall.2 rfl⟩
    · intro hT
      rcases Set.mem_iUnion.1 hT with ⟨b, hb⟩
      exact b.2 hb
  rw [hset]
  refine MeasurableSet.iUnion fun b => ?_
  obtain ⟨T, n, hb⟩ := b.1.2
  rw [hb]
  exact truncationBall_measurable T n

/-- The Borel σ-algebra of the truncation topology is the cylinder σ-algebra as
soon as the truncation balls are countable. -/
theorem borel_treeTruncationTopology_eq_cylinder_of_countable_balls
    (hball : Countable {b : Set (Tree α) // ∃ T n, b = Tree.truncationBall T n}) :
    @borel (Tree α) treeTruncationTopology = instMeasurableSpaceTree :=
  le_antisymm (borel_treeTruncationTopology_le_cylinder hball) cylinder_le_borel_truncation

/-- A sufficient condition for strictness of the cylinder/Borel inclusion: some
truncation ball is not measurable for the cylinder σ-algebra. Such a ball is
open in the truncation topology, hence Borel, so strictness follows. -/
theorem cylinder_lt_borel_truncation_of_not_measurable_ball
    (T : Tree α) (n : ℕ) (hT : ¬ MeasurableSet (Tree.truncationBall T n)) :
    instMeasurableSpaceTree < @borel (Tree α) treeTruncationTopology := by
  refine lt_of_le_of_ne cylinder_le_borel_truncation ?_
  intro heq
  have hball : MeasurableSet[@borel (Tree α) treeTruncationTopology]
      (Tree.truncationBall T n) :=
    MeasurableSpace.measurableSet_generateFrom (isOpen_truncationBall (α := α) T n)
  exact hT (heq.symm ▸ hball)

/-- Existential form of `cylinder_lt_borel_truncation_of_not_measurable_ball`. -/
theorem cylinder_lt_borel_truncation_of_exists_not_measurable_ball
    (h : ∃ (T : Tree α) (n : ℕ), ¬ MeasurableSet (Tree.truncationBall T n)) :
    instMeasurableSpaceTree < @borel (Tree α) treeTruncationTopology := by
  obtain ⟨T, n, hT⟩ := h
  exact cylinder_lt_borel_truncation_of_not_measurable_ball (α := α) T n hT

/-- A necessary condition for strictness of the cylinder/Borel inclusion: the
truncation balls must be uncountable. If they were countable, the two
σ-algebras would coincide by the countable-ball criterion. -/
theorem not_countable_truncationBalls_of_cylinder_lt_borel_truncation
    (h : instMeasurableSpaceTree < @borel (Tree α) treeTruncationTopology) :
    ¬ Countable {b : Set (Tree α) // ∃ T n, b = Tree.truncationBall T n} := by
  intro hball
  exact h.ne' (borel_treeTruncationTopology_eq_cylinder_of_countable_balls hball)

end Tree

namespace RootIndexed.Tree

variable {Root α : Type*} [LT α]

/-- Under countably many roots and labels, the Borel σ-algebra of the default
product topology is the product cylinder σ-algebra. -/
theorem borel_pointwiseTopology_eq_cylinder [Countable Root] [Countable α] :
    @borel (RootIndexed.Tree Root α)
      (inferInstance : TopologicalSpace (RootIndexed.Tree Root α)) =
      (inferInstance : MeasurableSpace (RootIndexed.Tree Root α)) :=
  (BorelSpace.measurable_eq (α := RootIndexed.Tree Root α)).symm

instance instBorelSpace [Countable Root] [Countable α] :
    BorelSpace (RootIndexed.Tree Root α) :=
  ⟨borel_pointwiseTopology_eq_cylinder.symm⟩

theorem cylinder_le_borel_productTruncation [Countable Root] [Countable α] :
    (inferInstance : MeasurableSpace (RootIndexed.Tree Root α)) ≤
      @borel (RootIndexed.Tree Root α)
        (productTruncationTopology (Root := Root) (α := α)) := by
  rw [← borel_pointwiseTopology_eq_cylinder]
  exact borel_anti
    (productTruncationTopology_le_pointwise (Root := Root) (α := α))

theorem cylinder_le_borel_uniformTopology [Countable Root] [Countable α] :
    (inferInstance : MeasurableSpace (RootIndexed.Tree Root α)) ≤
      @borel (RootIndexed.Tree Root α)
        (uniformTopology (Root := Root) (α := α)) := by
  rw [← borel_pointwiseTopology_eq_cylinder]
  exact borel_anti
    ((uniformTopology_le_productTruncation (Root := Root) (α := α)).trans
      (productTruncationTopology_le_pointwise (Root := Root) (α := α)))

theorem borel_productTruncationTopology_eq_cylinder_of_countable_basis
    [Countable Root] [Countable α]
    {B : Set (Set (RootIndexed.Tree Root α))}
    (hB : TopologicalSpace.IsTopologicalBasis
      (t := productTruncationTopology (Root := Root) (α := α)) B)
    (hcount : B.Countable) (hmeas : ∀ s ∈ B, MeasurableSet s) :
    @borel (RootIndexed.Tree Root α)
        (productTruncationTopology (Root := Root) (α := α)) =
      (inferInstance : MeasurableSpace (RootIndexed.Tree Root α)) :=
  le_antisymm (by
    letI : TopologicalSpace (RootIndexed.Tree Root α) :=
      productTruncationTopology (Root := Root) (α := α)
    letI : SecondCountableTopology (RootIndexed.Tree Root α) :=
      hB.secondCountableTopology hcount
    rw [hB.borel_eq_generateFrom]
    exact _root_.MeasurableSpace.generateFrom_le hmeas)
    cylinder_le_borel_productTruncation

theorem borel_uniformTopology_eq_cylinder_of_countable_basis
    [Countable Root] [Countable α]
    {B : Set (Set (RootIndexed.Tree Root α))}
    (hB : TopologicalSpace.IsTopologicalBasis
      (t := uniformTopology (Root := Root) (α := α)) B)
    (hcount : B.Countable) (hmeas : ∀ s ∈ B, MeasurableSet s) :
    @borel (RootIndexed.Tree Root α)
        (uniformTopology (Root := Root) (α := α)) =
      (inferInstance : MeasurableSpace (RootIndexed.Tree Root α)) :=
  le_antisymm (by
    letI : TopologicalSpace (RootIndexed.Tree Root α) :=
      uniformTopology (Root := Root) (α := α)
    letI : SecondCountableTopology (RootIndexed.Tree Root α) :=
      hB.secondCountableTopology hcount
    rw [hB.borel_eq_generateFrom]
    exact _root_.MeasurableSpace.generateFrom_le hmeas)
    cylinder_le_borel_uniformTopology

end RootIndexed.Tree

end UlamHarris

end Combinatorics

end
