/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Step.Field.Basic
public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Law
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.Basic
public import BranchProc.Probability.BranchingRandomWalk.Tree.Filtration

namespace BranchProc

/-!
# Measurable ordered observations at every tree node

A step field contains a fresh random branching step at every Ulam--Harris
address.  Orderability is therefore a nodewise property.  This file defines
the optional first displacement `(Ξ_u)₁` at each fixed node and proves both
its coordinate measurability and joint measurability as an `Option X`-valued
field.  The optional codomain records the legitimate zero-child case.

This does not relabel descendant addresses.  Transporting whole descendant
subtrees under the nodewise slot permutations is a separate tree-level
construction.

## Public declarations

* `StepLaw.field_ae_domain` lifts the legal domain to all countably many roots
  and addresses. `StepLaw.field_map_ordering` identifies the coordinatewise
  ordered product-field law using Mathlib infinite-product pushforwards.
  This law identity does not relabel genealogical addresses.

* `StepField.IsMeasurablyOrderable` requires every node's random step to admit
  a measurable ordered realization with the same slot type and potential.
* `StepField.firstDisplacement?` and
  `StepField.firstDisplacementField?` select the optional least-slot mark at
  one node and at all nodes. Their measurability results are
  `StepField.firstDisplacement?_measurable` and
  `StepField.firstDisplacementField?_measurable`.
  `StepField.firstDisplacement?_eq_some_le` says that when a node has a child,
  the selected mark is present and its potential is no larger than the
  potential of any realized child.
* `MeasurableStepOrdering.firstAtNode` reads that optional mark from a fixed
  node. `firstAtNode_measurable_next` makes a depth-$d$ observation measurable
  at generation $d+1$, and `firstAtNode_measurable_of_depth_lt` extends this
  to every generation $n$ with `u.length < n`.
  `firstAtSelectedNode_measurable` allows a generation-$n$ measurable choice
  of a node, provided its depth is below $n$.
* `MeasurableStepOrdering.firstFrontier` records the optional first marks at
  depth $n$ and assigns `none` elsewhere;
  `firstFrontier_measurable` proves this whole frontier is measurable at
  generation $n+1$.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory

/-- Every random step at a tree node admits a measurable ordered realization
with common ordered slot type `κ`. -/
def StepField.IsMeasurablyOrderable
    {Ω α X : Type*} (κ : Type*) [MeasurableSpace Ω] [MeasurableSpace X]
    [LT κ] (φ : Combinatorics.Branching.Potential X)
    (S : StepField Ω α X) : Prop :=
  ∀ u, (S u).IsMeasurablyOrderable κ φ

/-- The optional first displacement `(Ξ_u)₁` at a fixed reproduction node.
It is `none` exactly when the ordered realization has no child. -/
noncomputable def StepField.firstDisplacement?
    {Ω α κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Combinatorics.Branching.Potential X}
    (S : StepField Ω α X) (h : S.IsMeasurablyOrderable κ φ)
    (u : TreeNode α) : Ω → Option X :=
  (S u).leftmostDisplacement? (h u)

theorem StepField.firstDisplacement?_measurable
    {Ω α κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Combinatorics.Branching.Potential X}
    (S : StepField Ω α X) (h : S.IsMeasurablyOrderable κ φ)
    (u : TreeNode α) :
    Measurable (S.firstDisplacement? h u) :=
  (S u).leftmostDisplacement?_measurable (h u)

/-- The complete field of optional first displacements, indexed by the raw
tree nodes. -/
noncomputable def StepField.firstDisplacementField?
    {Ω α κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Combinatorics.Branching.Potential X}
    (S : StepField Ω α X) (h : S.IsMeasurablyOrderable κ φ) :
    Ω → TreeNode α → Option X :=
  fun ω u => S.firstDisplacement? h u ω

/-- All nodewise first displacements are jointly measurable in the product
measurable space. -/
theorem StepField.firstDisplacementField?_measurable
    {Ω α κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Combinatorics.Branching.Potential X}
    (S : StepField Ω α X) (h : S.IsMeasurablyOrderable κ φ) :
    Measurable (S.firstDisplacementField? h) := by
  rw [measurable_pi_iff]
  intro u
  exact S.firstDisplacement?_measurable h u

/-- At any node with a child, `(Ξ_u)₁` is present and no larger than every
raw child displacement at that node. -/
theorem StepField.firstDisplacement?_eq_some_le
    {Ω α κ X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Combinatorics.Branching.Potential X}
    (S : StepField Ω α X) (h : S.IsMeasurablyOrderable κ φ)
    (ω : Ω) (u : TreeNode α)
    (hne : ∃ i, Combinatorics.Branching.survive (S u ω) i) :
    ∃ x, S.firstDisplacement? h u ω = some x ∧
      ∀ i y, S u ω i = some y → φ x ≤ φ y :=
  (S u).leftmostDisplacement?_eq_some_le (h u) ω hne

/-! ## Generation-domain measurability

The next definitions apply one deterministic measurable ordering rule to the
canonical pre-sampled step field.  Unlike an arbitrary random ordering
witness, this observation reads only the step stored at the indicated node,
so its exact generation of observability can be proved.
-/

/-- The optional first displacement read from node `u` of a pre-sampled
deterministic step field. -/
def MeasurableStepOrdering.firstAtNode
    {α κ X : Type*} [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Combinatorics.Branching.Potential X}
    (R : MeasurableStepOrdering α κ X φ) (u : TreeNode α) :
    Combinatorics.Branching.StepField α X → Option X :=
  fun field => R.first? (field u)

/-- A depth-`d` node's first displacement is observable from generation
`d + 1`, when that node's reproduction step is revealed. -/
theorem MeasurableStepOrdering.firstAtNode_measurable_next
    {α κ X : Type*} [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Combinatorics.Branching.Potential X}
    (R : MeasurableStepOrdering α κ X φ) (u : TreeNode α) :
    @Measurable (Combinatorics.Branching.StepField α X) (Option X)
      (generationFiltration (M := Combinatorics.Branching.Step α X)
        (u.length + 1))
      optionMeasurableSpace (R.firstAtNode u) :=
  R.first?_measurable.comp
    (mark_measurable_next (M := Combinatorics.Branching.Step α X) u)

/-- More generally, the node observation belongs to every later generation
domain. -/
theorem MeasurableStepOrdering.firstAtNode_measurable_of_depth_lt
    {α κ X : Type*} [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Combinatorics.Branching.Potential X}
    (R : MeasurableStepOrdering α κ X φ) (u : TreeNode α) (n : ℕ)
    (hu : u.length < n) :
    @Measurable (Combinatorics.Branching.StepField α X) (Option X)
      (generationFiltration (M := Combinatorics.Branching.Step α X) n)
      optionMeasurableSpace (R.firstAtNode u) :=
  R.first?_measurable.comp
    (mark_measurable_of_depth_lt
      (M := Combinatorics.Branching.Step α X) u n hu)

/-- The first displacement remains generation-measurable when the node is
itself selected using current information, provided its reproduction mark has
already been revealed. -/
theorem MeasurableStepOrdering.firstAtSelectedNode_measurable
    {α κ X : Type*} [MeasurableSpace X] [Countable α]
    [PartialOrder κ] [OrderBot κ] {φ : Combinatorics.Branching.Potential X}
    (R : MeasurableStepOrdering α κ X φ) (n : ℕ)
    (chosen : Combinatorics.Branching.StepField α X → TreeNode α)
    (hchosen : @Measurable (Combinatorics.Branching.StepField α X)
      (TreeNode α)
      (generationFiltration (M := Combinatorics.Branching.Step α X) n)
      inferInstance chosen)
    (hdepth : ∀ field, (chosen field).length < n) :
    @Measurable (Combinatorics.Branching.StepField α X) (Option X)
      (generationFiltration (M := Combinatorics.Branching.Step α X) n)
      optionMeasurableSpace
      (fun field => R.first? (field (chosen field))) :=
  R.first?_measurable.comp
    (selected_mark_measurable n chosen hchosen hdepth)

/-- The generation-`n` frontier of optional first displacements, zeroed out
away from depth `n`. -/
def MeasurableStepOrdering.firstFrontier
    {α κ X : Type*} [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Combinatorics.Branching.Potential X}
    (R : MeasurableStepOrdering α κ X φ) (n : ℕ)
    (field : Combinatorics.Branching.StepField α X) :
    TreeNode α → Option X :=
  fun u => if u.length = n then R.first? (field u) else none

/-- The first-displacement frontier at depth `n` is observable at generation
`n + 1`. -/
theorem MeasurableStepOrdering.firstFrontier_measurable
    {α κ X : Type*} [MeasurableSpace X]
    [PartialOrder κ] [OrderBot κ] {φ : Combinatorics.Branching.Potential X}
    (R : MeasurableStepOrdering α κ X φ) (n : ℕ) :
    @Measurable (Combinatorics.Branching.StepField α X)
      (TreeNode α → Option X)
      (generationFiltration (M := Combinatorics.Branching.Step α X) (n + 1))
      (@MeasurableSpace.pi (TreeNode α) (fun _ => Option X)
        (fun _ => optionMeasurableSpace))
      (R.firstFrontier n) := by
  apply (@measurable_pi_iff
    (Combinatorics.Branching.StepField α X) (TreeNode α)
    (fun _ => Option X)
    (generationFiltration (M := Combinatorics.Branching.Step α X) (n + 1))
    (fun _ => optionMeasurableSpace)
    (R.firstFrontier n)).2
  intro u
  by_cases hu : u.length = n
  · change @Measurable (Combinatorics.Branching.StepField α X) (Option X)
      (generationFiltration (M := Combinatorics.Branching.Step α X) (n + 1))
      optionMeasurableSpace
      (fun field => if u.length = n then R.first? (field u) else none)
    have h := R.firstAtNode_measurable_of_depth_lt u (n + 1)
      (by rw [hu]; exact Nat.lt_succ_self n)
    change @Measurable (Combinatorics.Branching.StepField α X) (Option X)
      (generationFiltration (M := Combinatorics.Branching.Step α X) (n + 1))
      optionMeasurableSpace
      (fun field => R.first? (field u)) at h
    simpa [hu] using h
  · simp [MeasurableStepOrdering.firstFrontier, hu]

/-- The legal ordering domain holds at every raw forest address almost surely. -/
theorem StepLaw.field_ae_domain
    {Root ι κ X : Type*} [Countable Root] [Countable ι]
    [MeasurableSpace X] [LT κ] (L : StepLaw ι κ X) [IsProbabilityMeasure L.raw] :
    ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root) L.raw,
      ∀ r u, field r u ∈ L.ordering.domain := by
  apply RootIndexed.stepFieldLaw_ae_all_of_measure_one L.ordering.measurableSet_domain
  simpa using (ae_mem_iff_measure_eq
    L.ordering.measurableSet_domain.nullMeasurableSet).mp L.ae_domain

/-- Applying the local ordering at each fixed address pushes the independent
raw field law to the ordered field law. This is a coordinatewise law identity,
not a relabeling of descendant addresses. -/
theorem StepLaw.field_map_ordering
    {Root α X : Type*} [MeasurableSpace X] [LT α]
    (L : StepLaw α α X) [IsProbabilityMeasure L.raw] :
    (RootIndexed.stepFieldLaw (Root := Root) L.raw).map
        (fun field r u => L.ordering (field r u)) =
      RootIndexed.stepFieldLaw (Root := Root) L.sorted := by
  unfold RootIndexed.stepFieldLaw ProbabilityTheory.BranchingProcess.offspringFieldLaw
    StepLaw.sorted
  rw [Measure.infinitePi_map_pi
    (μ := fun _ : Root => Measure.infinitePi
      (fun _ : TreeNode α => L.raw))
    (f := fun (_ : Root) (field : Combinatorics.Branching.StepField α X) u =>
      L.ordering (field u))
    (hf := fun _ => Measurable.of_eval fun u =>
      L.ordering.measurable_ordered.comp (measurable_pi_apply u))]
  congr 1
  funext r
  exact Measure.infinitePi_map_pi
    (μ := fun _ : TreeNode α => L.raw)
    (f := fun _ : TreeNode α => L.ordering.ordered)
    (hf := fun _ => L.ordering.measurable_ordered)

end ProbabilityTheory.BranchingRandomWalk
