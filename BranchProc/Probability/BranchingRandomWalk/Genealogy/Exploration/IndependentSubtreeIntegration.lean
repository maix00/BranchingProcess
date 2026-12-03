/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Independence.Integration.Basic
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.Abstract.Exploration.SelectedSubtree
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.SelectedFamily
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.AddressFiltration.RootSubset

namespace BranchProc

/-!
# First-moment estimates from a fresh selected subtree

This file connects the coordinate-domain exploration interface to the
first-moment exceptional-event estimate. Once a root is measurably chosen from
the inspected information and its descendant coordinates are fresh, every
measurable real observable of that subtree is independent of the exploration
domain. Consequently its contribution on any event in that domain gains the
probability of the event exactly.

## Public declarations

For a subtree measurably selected from an exploration domain and an event
\(E\) measurable in that domain, the absolute first moment factors as

\[\int |g(F(\omega))|\,\mathbf 1_E(\omega)\,d\nu(\omega)
  =\left(\int |g(F(\omega))|\,d\nu(\omega)\right)\nu(E),\]

where \(F(\omega)\) is the selected fresh subtree field.

- `BranchingExplorationDomains.selected_fresh_subtree_observable_independent`:
  a measurable observable of a selected fresh subtree is independent of the
  explored domain.
- `BranchingExplorationDomains.integral_selectedSubtree_observable_abs_on_event`,
  `RootIndexed.selectedSubtree_observable_independent`, and
  `RootIndexed.integral_selectedSubtree_observable_abs_on_event`: give the
  corresponding independence and exact first-moment factorization for
  measurably selected fresh subtrees. The separate
  `RootIndexed.integral_disjointRootFamily_abs_on_event` is specialized to a fixed
  disjoint family of additional roots.
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw offspringFieldLaw_coordinate offspringFieldLaw_independent offspringFieldLaw_mapMarks)

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching _root_.MeasureTheory

/-- A measurable observable of a fresh, measurably selected subtree is
independent of the information used to select that subtree. -/
theorem BranchingExplorationDomains.selected_fresh_subtree_observable_independent
    {α X : Type*} [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (H : BranchingExplorationDomains α X) (j : ℕ)
    (chosen : (TreeNode α → Step α X) → TreeNode α)
    (hchosen : Measurable[H.domain j] chosen)
    (hcount : (Set.range chosen).Countable)
    (hfresh : ∀ ω, Disjoint (H.inspected j)
      (branchingDescendantAddresses (chosen ω)))
    (g : (TreeNode α → Step α X) → ℝ) (hg : Measurable g) :
    Indep (H.domain j)
      (MeasurableSpace.comap
        (fun ω => g (selectedSubtreeStepField chosen ω)) inferInstance)
      (offspringFieldLaw μ) := by
  have hind := H.selected_fresh_subtree_independent μ j chosen hchosen
    hcount hfresh
  apply indep_of_indep_of_le_right hind
  have hs : Measurable[
      MeasurableSpace.comap (selectedSubtreeStepField chosen) inferInstance]
      (fun ω => g (selectedSubtreeStepField chosen ω)) :=
    hg.comp (Measurable.of_comap_le le_rfl)
  exact hs.comap_le

/-- Exact `L¹` factorization for an observable of a measurably selected fresh
subtree on an event determined by the inspected exploration domain. -/
theorem BranchingExplorationDomains.integral_selectedSubtree_observable_abs_on_event
    {α X : Type*} [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (H : BranchingExplorationDomains α X) (j : ℕ)
    (chosen : (TreeNode α → Step α X) → TreeNode α)
    (hchosen : Measurable[H.domain j] chosen)
    (hcount : (Set.range chosen).Countable)
    (hfresh : ∀ ω, Disjoint (H.inspected j)
      (branchingDescendantAddresses (chosen ω)))
    (g : (TreeNode α → Step α X) → ℝ) (hg : Measurable g)
    (E : Set (TreeNode α → Step α X))
    (hE : MeasurableSet[H.domain j] E)
    (hint : Integrable
      (fun ω => g (selectedSubtreeStepField chosen ω)) (offspringFieldLaw μ)) :
    (∫ ω, |g (selectedSubtreeStepField chosen ω)| *
        E.indicator (fun _ => (1 : ℝ)) ω ∂offspringFieldLaw μ) =
      (∫ ω, |g (selectedSubtreeStepField chosen ω)| ∂offspringFieldLaw μ) *
        (offspringFieldLaw μ).real E := by
  have hEfull : MeasurableSet E :=
    ((H.domain_le j).trans (stepsOnSpace_le _)) E hE
  exact integral_abs_mul_indicator_eq_of_indep
    (offspringFieldLaw μ) (H.domain j)
    (fun ω => g (selectedSubtreeStepField chosen ω)) E hint hE hEfull
    (BranchingExplorationDomains.selected_fresh_subtree_observable_independent
      μ H j chosen hchosen hcount hfresh g hg)

/-- An observable of any measurably selected family of fresh subtrees in an
arbitrary root-indexed field is independent of the generation domain flow.
The selected family itself may have an arbitrary index type. -/
theorem RootIndexed.selectedSubtree_observable_independent
    {Root κ α X : Type*} [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    {n : ℕ}
    (chosen : RootIndexed.StepField Root α X → κ → Root × TreeNode α)
    (hcount : (Set.range chosen).Countable)
    (hfiber : ∀ roots, MeasurableSet[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n] {ω | chosen ω = roots})
    (hdepth : ∀ ω i, (chosen ω i).2.length = n)
    (hinj : ∀ ω, Function.Injective (chosen ω))
    (g : (κ → TreeNode α → Step α X) → ℝ) (hg : Measurable g) :
    Indep (RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n)
      (MeasurableSpace.comap
        (fun ω => g (RootIndexed.selectedSubtreeStepFieldVector chosen ω))
        inferInstance)
      (RootIndexed.stepFieldLaw (Root := Root) μ) := by
  have hind := RootIndexed.selectedSubtreeStepFieldVector_independent μ
    chosen hcount hfiber hdepth hinj
  apply indep_of_indep_of_le_right hind
  have hs : Measurable[MeasurableSpace.comap
      (RootIndexed.selectedSubtreeStepFieldVector chosen) inferInstance]
      (fun ω => g (RootIndexed.selectedSubtreeStepFieldVector chosen ω)) :=
    hg.comp (Measurable.of_comap_le le_rfl)
  exact hs.comap_le

/-- Exact first-moment factorization for an observable of an arbitrary
root-indexed family of fresh subtrees on an event visible in the generation
domain flow. -/
theorem RootIndexed.integral_selectedSubtree_observable_abs_on_event
    {Root κ α X : Type*} [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    {n : ℕ}
    (chosen : RootIndexed.StepField Root α X → κ → Root × TreeNode α)
    (hcount : (Set.range chosen).Countable)
    (hfiber : ∀ roots, MeasurableSet[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n] {ω | chosen ω = roots})
    (hdepth : ∀ ω i, (chosen ω i).2.length = n)
    (hinj : ∀ ω, Function.Injective (chosen ω))
    (g : (κ → TreeNode α → Step α X) → ℝ) (hg : Measurable g)
    (E : Set (RootIndexed.StepField Root α X))
    (hE : MeasurableSet[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n] E)
    (hint : Integrable
      (fun ω => g (RootIndexed.selectedSubtreeStepFieldVector chosen ω))
      (RootIndexed.stepFieldLaw (Root := Root) μ)) :
    (∫ ω, |g (RootIndexed.selectedSubtreeStepFieldVector chosen ω)| *
        E.indicator (fun _ => (1 : ℝ)) ω
      ∂RootIndexed.stepFieldLaw (Root := Root) μ) =
      (∫ ω, |g (RootIndexed.selectedSubtreeStepFieldVector chosen ω)|
        ∂RootIndexed.stepFieldLaw (Root := Root) μ) *
        (RootIndexed.stepFieldLaw (Root := Root) μ).real E := by
  have hEfull : MeasurableSet E :=
    (RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) |>.le n) E hE
  exact integral_abs_mul_indicator_eq_of_indep
    (RootIndexed.stepFieldLaw (Root := Root) μ)
    (RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n)
    (fun ω => g (RootIndexed.selectedSubtreeStepFieldVector chosen ω)) E
    hint hE hEfull
    (RootIndexed.selectedSubtree_observable_independent μ chosen hcount
      hfiber hdepth hinj g hg)

/-- Exact first-moment factorization when all trials are confined to one set
of initial roots and the continuation reads a fixed disjoint additional-root
family.  This is the canonical concurrent pre-sampling interface: trial and
additional trees coexist in one root-indexed field, but their coordinates are
disjoint. -/
theorem RootIndexed.integral_disjointRootFamily_abs_on_event
    {Root κ α X : Type*} [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (trials : Set Root) (additionalRoots : κ → Root)
    (hdisjoint : Disjoint trials (Set.range additionalRoots)) (n : ℕ)
    (g : (κ → TreeNode α → Step α X) → ℝ) (hg : Measurable g)
    (E : Set (RootIndexed.StepField Root α X))
    (hE : MeasurableSet[RootIndexed.rootFiltration
      (α := α) (X := X) trials n] E)
    (hint : Integrable
      (fun ω => g (fun i => ω (additionalRoots i)))
      (RootIndexed.stepFieldLaw (Root := Root) μ)) :
    (∫ ω, |g (fun i => ω (additionalRoots i))| *
        E.indicator (fun _ => (1 : ℝ)) ω
      ∂RootIndexed.stepFieldLaw (Root := Root) μ) =
      (∫ ω, |g (fun i => ω (additionalRoots i))|
        ∂RootIndexed.stepFieldLaw (Root := Root) μ) *
        (RootIndexed.stepFieldLaw (Root := Root) μ).real E := by
  have hEfull : MeasurableSet E :=
    (RootIndexed.rootFiltration
      (α := α) (X := X) trials |>.le n) E hE
  have hind := RootIndexed.rootFamilyField_independent_of_disjoint μ trials additionalRoots
    hdisjoint n
  apply integral_abs_mul_indicator_eq_of_indep
    (RootIndexed.stepFieldLaw (Root := Root) μ)
    (RootIndexed.rootFiltration (α := α) (X := X) trials n)
    (fun ω => g (fun i => ω (additionalRoots i))) E hint hE hEfull
  apply indep_of_indep_of_le_right hind
  have hm : Measurable[MeasurableSpace.comap
      (fun ω : RootIndexed.StepField Root α X => fun i => ω (additionalRoots i))
      inferInstance]
      (fun ω => g (fun i => ω (additionalRoots i))) :=
    hg.comp (Measurable.of_comap_le le_rfl)
  exact hm.comap_le

end ProbabilityTheory.BranchingRandomWalk

end
