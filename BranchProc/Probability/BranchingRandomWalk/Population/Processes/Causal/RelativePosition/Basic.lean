/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Predicate
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Genealogy
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Field.RelativePosition
public import BranchProc.Probability.Process.Path.Restart.Basic

namespace BranchProc

/-!
# Basic causal relative-position constructions

## Public declarations

- `RootIndexed.CausalPopulation.ofRelativePositionSets`: recursively retain
  children whose displacement from the ancestor at `anchor n` lies in
  `window n`; it applies to an additive measurable position space and assumes
  the resulting child slice is finite at every step.
- `RootIndexed.CausalPopulation.ofRestartedPositionSets`: the specialization
  with `anchor n = 0` when `n ≤ cutoff` and `anchor n = cutoff` otherwise, so
  positions are measured from the initial root through the cutoff and from the
  cutoff ancestor thereafter.

This file defines the general set-valued populations selected by ancestral
relative-position windows.  Finiteness and real-valued weights are
separate layers.

For a label `q` at generation `n` and an anchor `a≤n`, the relative position
is its position minus that of its length-`a` prefix. The restarted construction
uses the anchor

\[\begin{aligned}
\operatorname{relPos}_{a,n}(q,\omega)
&=\operatorname{positionAtGeneration}(q,\omega)
 -\operatorname{positionAtGeneration}(q_{\le a},\omega),\\
a_c(n)&=\begin{cases}0,&n\le c,\\c,&c<n.\end{cases}
\end{aligned}\]
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory
namespace RootIndexed.CausalPopulation
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.Process.Path

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Select each child whose displacement from its `anchor n` ancestor lies
inside `window n`.  No order or real-valued structure is imposed on the
position space. -/
noncomputable def ofRelativePositionSets
    {Root α Mark Position : Type*}
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [AddCommGroup Position] [MeasurableAdd₂ Position]
    [MeasurableSub₂ Position]
    (initialPosition : Root → Position) (d : Mark → Position)
    (hd : Measurable d) (initial : Finset (RootIndexed.TreeNode Root α))
    (hinitialDepth : ∀ p ∈ initial, p.2.length = 0)
    (anchor : ℕ → ℕ) (hanchor : ∀ n, anchor n ≤ n)
    (window : ℕ → Set Position) (hwindow : ∀ n, MeasurableSet (window n))
    (hfinite : ∀ (n : ℕ)
        (parents : Finset (RootIndexed.TreeNode Root α))
        (field : RootIndexed.StepField Root α Mark),
      {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
        RootIndexed.relativePositionAtGeneration initialPosition d
          (anchor (n + 1)) (n + 1) q field ∈ window (n + 1)}.Finite) :
    RootIndexed.CausalPopulation
      (RootIndexed.StepField Root α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root) (α := α) (X := Mark)) id := by
  apply ofPredicate (Root := Root) (α := α) (X := Mark)
    initial hinitialDepth
    (fun n field q =>
      RootIndexed.relativePositionAtGeneration initialPosition d
        (anchor n) n q field ∈ window n) hfinite
  intro n q
  let _ : MeasurableSpace (RootIndexed.StepField Root α Mark) :=
    RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := Mark) n
  apply measurableSet_setOfPred.mp
  exact (RootIndexed.relativePositionAtGeneration_measurable
    initialPosition d hd (hanchor n) q) (hwindow n)

/-- Two-stage selected population: positions are viewed from the initial root
through `cutoff`, and from the generation-`cutoff` ancestor afterwards.  The
window function may impose narrower cuts exactly at `cutoff` and at a terminal
generation. -/
noncomputable def ofRestartedPositionSets
    {Root α Mark Position : Type*}
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [AddCommGroup Position] [MeasurableAdd₂ Position]
    [MeasurableSub₂ Position]
    (initialPosition : Root → Position) (d : Mark → Position)
    (hd : Measurable d) (initial : Finset (RootIndexed.TreeNode Root α))
    (hinitialDepth : ∀ p ∈ initial, p.2.length = 0)
    (cutoff : ℕ)
    (window : ℕ → Set Position) (hwindow : ∀ n, MeasurableSet (window n))
    (hfinite : ∀ (n : ℕ)
        (parents : Finset (RootIndexed.TreeNode Root α))
        (field : RootIndexed.StepField Root α Mark),
      {q | q ∈ Combinatorics.Branching.Population.childrenAtGeneration n parents field ∧
        RootIndexed.relativePositionAtGeneration initialPosition d
          (restartAnchor cutoff (n + 1)) (n + 1) q field ∈
            window (n + 1)}.Finite) :
    RootIndexed.CausalPopulation
      (RootIndexed.StepField Root α Mark) Root α Mark
      (RootIndexed.stepFiltration
        (Root := Root) (α := α) (X := Mark)) id :=
  ofRelativePositionSets initialPosition d hd initial hinitialDepth
    (restartAnchor cutoff) (restartAnchor_le cutoff)
    window hwindow hfinite

end RootIndexed.CausalPopulation
end ProbabilityTheory.BranchingRandomWalk
