/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Population.Offspring

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Basic
public import BranchProc.Combinatorics.BranchingWalk.Population.Candidates.Generation
public import BranchProc.Probability.BranchingRandomWalk.Population.Candidates.RootIndexed.Measurability

namespace BranchProc

/-!
# Causal populations selected by an observable predicate

## Public declarations

- `selectedBy_card_adapted`: the realized size of an adapted predicate selection is adapted.

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.selectedBy`:
  recursively retain exactly those children satisfying a generation-dependent
  predicate, assuming each retained child set is finite.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.selectedBy_zero`,
  `.mem_selectedBy_succ`, and `.keep_of_mem_selectedBy_succ`: identify the
  initial slice, one-step membership rule, and predicate condition.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.selectedBy_adapted`:
  observable keep decisions produce an adapted finite-set process.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.ofPredicate`:
  constructs the causal branching population selected by such a predicate.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.ofPredicate_finiteSlices`:
  proves each constructed generation slice finite.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.ofPositionSets`:
  specializes the construction to generation-dependent measurable position
  sets \(W_n\), retaining a child exactly when its position belongs to \(W_n\).

This file constructs a selected branching population by retaining precisely
the genuine children that satisfy a generation-dependent observable predicate.
The predicate may inspect the entire generation domain, so it can express
absolute barriers, ancestral tube conditions, and scheduled terminal cuts.
-/

@[expose] public section

open _root_.MeasureTheory

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory
namespace RootIndexed.CausalPopulation
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Recursively retain the genuine children satisfying `keep`.  Finiteness of
the retained set is an explicit premise; it is typically discharged from
local finiteness of the offspring point measure in the permitted window. -/
noncomputable def selectedBy
    {Root α X : Type*} [MeasurableSpace X]
    (initial : Finset (RootIndexed.TreeNode Root α))
    (keep : ℕ → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Prop)
    (hfinite : ∀ (n : ℕ)
        (parents : Finset (RootIndexed.TreeNode Root α))
        (field : RootIndexed.StepField Root α X),
      {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
        keep (n + 1) field q}.Finite) :
    ℕ → RootIndexed.StepField Root α X →
      Finset (RootIndexed.TreeNode Root α)
  | 0, _ => initial
  | n + 1, field =>
      (hfinite n (selectedBy initial keep hfinite n field) field).toFinset

@[simp] theorem selectedBy_zero
    {Root α X : Type*} [MeasurableSpace X]
    (initial : Finset (RootIndexed.TreeNode Root α))
    (keep : ℕ → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Prop)
    (hfinite : ∀ (n : ℕ)
        (parents : Finset (RootIndexed.TreeNode Root α))
        (field : RootIndexed.StepField Root α X),
      {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
        keep (n + 1) field q}.Finite)
    (field : RootIndexed.StepField Root α X) :
    selectedBy initial keep hfinite 0 field = initial :=
  rfl

@[simp] theorem mem_selectedBy_succ
    {Root α X : Type*} [MeasurableSpace X]
    (initial : Finset (RootIndexed.TreeNode Root α))
    (keep : ℕ → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Prop)
    (hfinite : ∀ n parents field,
      {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
        keep (n + 1) field q}.Finite)
    (n : ℕ) (field : RootIndexed.StepField Root α X)
    (q : RootIndexed.TreeNode Root α) :
    q ∈ selectedBy initial keep hfinite (n + 1) field ↔
      q ∈ Combinatorics.Branching.Population.childrenAtGeneration n
        (selectedBy initial keep hfinite n field) field ∧
      keep (n + 1) field q := by
  exact Set.Finite.mem_toFinset _

theorem keep_of_mem_selectedBy_succ
    {Root α X : Type*} [MeasurableSpace X]
    (initial : Finset (RootIndexed.TreeNode Root α))
    (keep : ℕ → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Prop)
    (hfinite : ∀ n parents field,
      {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
        keep (n + 1) field q}.Finite)
    {n : ℕ} {field : RootIndexed.StepField Root α X}
    {q : RootIndexed.TreeNode Root α}
    (hq : q ∈ selectedBy initial keep hfinite (n + 1) field) :
    keep (n + 1) field q :=
  (mem_selectedBy_succ initial keep hfinite n field q).mp hq |>.2

/-- The recursively filtered population is adapted to the generation domain
when every keep decision is observable at the generation where it is made. -/
theorem selectedBy_adapted
    {Root α X : Type*} [MeasurableSpace X]
    (initial : Finset (RootIndexed.TreeNode Root α))
    (keep : ℕ → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Prop)
    (hfinite : ∀ n parents field,
      {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
        keep (n + 1) field q}.Finite)
    (hkeep : ∀ n q, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n]
      (fun field => keep n field q)) :
    ∀ n, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n]
      (selectedBy initial keep hfinite n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      let _ : MeasurableSpace (RootIndexed.StepField Root α X) :=
        RootIndexed.stepFiltration
          (Root := Root) (α := α) (X := X) (n + 1)
      rw [measurable_finset_iff]
      intro q
      simp_rw [mem_selectedBy_succ]
      exact ((measurable_set_mem q).comp
        (RootIndexed.childrenAtGeneration_measurable n
          (selectedBy initial keep hfinite n) ih)).and (hkeep (n + 1) q)

/-- The actual cardinality of any adapted finite predicate selection is adapted. -/
theorem selectedBy_card_adapted
    {Root α X : Type*} [MeasurableSpace X]
    [DecidableEq (RootIndexed.TreeNode Root α)] [Countable (RootIndexed.TreeNode Root α)]
    (initial : Finset (RootIndexed.TreeNode Root α))
    (keep : ℕ → StepField Root α X → RootIndexed.TreeNode Root α → Prop)
    (hfinite : ∀ n parents field,
      {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
        keep (n+1) field q}.Finite)
    (hkeep : ∀ n q, Measurable[stepFiltration (Root := Root) (α := α) (X := X) n]
      (fun field => keep n field q)) :
    ∀ n, Measurable[stepFiltration (Root := Root) (α := α) (X := X) n]
      (fun field => (CausalPopulation.selectedBy initial keep hfinite n field).card) := by
  intro n
  exact (measurable_of_countable (fun s : Finset (RootIndexed.TreeNode Root α) => s.card)).comp
    (CausalPopulation.selectedBy_adapted initial keep hfinite hkeep n)

/-- Observable predicate selection produces a causal branching population. -/
noncomputable def ofPredicate
    {Root α X : Type*} [MeasurableSpace X]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (initial : Finset (RootIndexed.TreeNode Root α))
    (hinitialDepth : ∀ p ∈ initial, p.2.length = 0)
    (keep : ℕ → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Prop)
    (hfinite : ∀ n parents field,
      {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
        keep (n + 1) field q}.Finite)
    (hkeep : ∀ n q, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n]
      (fun field => keep n field q)) :
    RootIndexed.CausalPopulation
      (RootIndexed.StepField Root α X) Root α X
      (RootIndexed.stepFiltration
        (Root := Root) (α := α) (X := X)) id where
  toPopulation field :=
    { particles := fun n => ↑(selectedBy initial keep hfinite n field)
      depth := by
        intro n p hp
        cases n with
        | zero => exact hinitialDepth p hp
        | succ n =>
            exact Combinatorics.Branching.Population.childrenAtGeneration_depth n _ field p
              ((mem_selectedBy_succ initial keep hfinite n field p).mp hp).1
      successor := by
        intro n q hq
        have hchild :=
          ((mem_selectedBy_succ initial keep hfinite n field q).mp hq).1
        have hdepth : ∀ p ∈ selectedBy initial keep hfinite n field,
            p.2.length = n := by
          intro p hp
          cases n with
          | zero => exact hinitialDepth p hp
          | succ n =>
              exact Combinatorics.Branching.Population.childrenAtGeneration_depth n _ field p
                ((mem_selectedBy_succ initial keep hfinite n field p).mp hp).1
        rw [Combinatorics.Branching.Population.childrenAtGeneration_eq_offspringAddressSet n
          (selectedBy initial keep hfinite n field) field hdepth] at hchild
        obtain ⟨parent, hparent, i, hi, rfl⟩ :=
          Combinatorics.Branching.Population.mem_offspringAddressSet.mp
            hchild
        apply Combinatorics.Branching.Population.mem_offspringAddressSet.mpr
        exact ⟨parent, hparent, i, hi, rfl⟩ }
  adapted p n := (measurable_finset_mem p).comp
    (selectedBy_adapted initial keep hfinite hkeep n)

/-- The finite recursive representation proves layerwise finiteness, but the
constructed process itself remains set-valued. -/
theorem ofPredicate_finiteSlices
    {Root α X : Type*} [MeasurableSpace X]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (initial : Finset (RootIndexed.TreeNode Root α))
    (hinitialDepth : ∀ p ∈ initial, p.2.length = 0)
    (keep : ℕ → RootIndexed.StepField Root α X →
      RootIndexed.TreeNode Root α → Prop)
    (hfinite : ∀ n parents field,
      {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
        keep (n + 1) field q}.Finite)
    (hkeep : ∀ n q, Measurable[RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) n]
      (fun field => keep n field q)) :
    (ofPredicate initial hinitialDepth keep hfinite hkeep).FiniteSlices :=
  fun n field => by
    change (↑(selectedBy initial keep hfinite n field) :
      Set (RootIndexed.TreeNode Root α)).Finite
    exact (selectedBy initial keep hfinite n field).finite_toSet

/-- Select the children whose absolute positions belong to the prescribed
measurable set for their generation.  The position space and the windows remain
abstract; real intervals are an application. -/
noncomputable def ofPositionSets
    {Root α Mark Position : Type*}
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [AddCommMonoid Position] [MeasurableAdd₂ Position]
    (initialPosition : Root → Position) (d : Mark → Position)
    (hd : Measurable d) (initial : Finset (RootIndexed.TreeNode Root α))
    (hinitialDepth : ∀ p ∈ initial, p.2.length = 0)
    (window : ℕ → Set Position) (hwindow : ∀ n, MeasurableSet (window n))
    (hfinite : ∀ (n : ℕ)
        (parents : Finset (RootIndexed.TreeNode Root α))
        (field : RootIndexed.StepField Root α Mark),
      {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
        RootIndexed.positionAtGeneration initialPosition d (n + 1)
          q.1 q.2 field ∈ window (n + 1)}.Finite) :
    RootIndexed.CausalPopulation
      (RootIndexed.StepField Root α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root) (α := α) (X := Mark)) id := by
  apply ofPredicate (Root := Root) (α := α) (X := Mark)
    initial hinitialDepth
    (fun n field q => RootIndexed.positionAtGeneration initialPosition d n
      q.1 q.2 field ∈ window n) hfinite
  intro n q
  let _ : MeasurableSpace (RootIndexed.StepField Root α Mark) :=
    RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := Mark) n
  apply measurableSet_setOfPred.mp
  exact (RootIndexed.positionAtGeneration_measurable
    initialPosition d hd n q.1 q.2) (hwindow n)

end RootIndexed.CausalPopulation
end ProbabilityTheory.BranchingRandomWalk
