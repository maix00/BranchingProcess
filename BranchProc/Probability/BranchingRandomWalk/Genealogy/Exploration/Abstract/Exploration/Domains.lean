/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.Abstract.Exploration.Space

namespace BranchProc

/-!
# Exploration domains and fresh subtrees

Writing \(D_j\) for the inspected coordinates and \(\mathcal G_j\) for their
domain flow, the assumptions and fresh-subtree conclusion are

\[D_j\subseteq D_{j+1},\qquad
  \mathcal G_j\le\sigma(\omega_u:u\in D_j),\qquad
  D_j\cap\{u\mathbin{+\!\!+}v:v\in\mathbb V\}=\varnothing
  \Longrightarrow
  \mathcal G_j\perp\sigma(\omega_{u\mathbin{+\!\!+}v}:v\in\mathbb V).\]

## Public declarations

An exploration domain is a monotone inspected set together with a filtration
bounded by the coordinates on it. Descendant subtrees rooted in fresh addresses
are independent of it.

- `BranchingExplorationDomains α X` packages inspected sets `D_j` and domain
  sigma-algebras `𝓖_j` satisfying `𝓖_j ≤ stepsOnSpace(D_j)` and
  `D_j ⊆ D_{j+1}`.
- `BranchingExplorationDomains.fresh_descendant_independent` states that
  disjointness of `D_j` from the descendants of `u` implies independence of
  `𝓖_j` and the descendant-coordinate sigma-algebra.
- `BranchingExplorationDomains.fresh_subtree_independent` gives the same
  conclusion for the random subtree field `ω ↦ (v ↦ ω (u ++ v))`.
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw offspringFieldLaw_coordinate offspringFieldLaw_independent offspringFieldLaw_mapMarks)

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching _root_.MeasureTheory


structure BranchingExplorationDomains
    (α X : Type*) [MeasurableSpace X] where
  inspected : ℕ → Set (TreeNode α)
  domain : ℕ → MeasurableSpace (TreeNode α → Step α X)
  domain_le : ∀ j, domain j ≤ stepsOnSpace (inspected j)
  inspected_mono : Monotone inspected

theorem BranchingExplorationDomains.fresh_descendant_independent
    {α X : Type*} [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (H : BranchingExplorationDomains α X) (j : ℕ) (root : TreeNode α)
    (hfresh : Disjoint (H.inspected j)
      (branchingDescendantAddresses root)) :
    Indep (H.domain j) (stepDescendantSpace root)
      (offspringFieldLaw μ) := by
  apply indep_of_indep_of_le_left
    (stepsOnSpace_descendant_independent μ
      (H.inspected j) root hfresh)
  exact H.domain_le j

theorem BranchingExplorationDomains.fresh_subtree_independent
    {α X : Type*} [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (H : BranchingExplorationDomains α X) (j : ℕ) (root : TreeNode α)
    (hfresh : Disjoint (H.inspected j)
      (branchingDescendantAddresses root)) :
    Indep (H.domain j)
      (MeasurableSpace.comap (subtreeStepField root) inferInstance)
      (offspringFieldLaw μ) :=
  indep_of_indep_of_le_right
    (H.fresh_descendant_independent μ j root hfresh)
    (subtreeStepField_descendant_measurable root).comap_le

end ProbabilityTheory.BranchingRandomWalk

end
