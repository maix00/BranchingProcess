/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Basic
public import BranchProc.Combinatorics.BranchingWalk.Population.Genealogy
public import BranchProc.Combinatorics.UlamHarris.Relation

namespace BranchProc

/-!
# Samplewise genealogy of causal populations

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.initial_mem_and_surviveAlong`:
  every particle in generation \(n\) descends along a surviving address path
  from a particle in generation zero.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.initial_mem_of_mem`
  and `.surviveAlong_of_mem`: the initial-particle and surviving-address
  conclusions separately.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.parent_mem_of_mem_succ`:
  membership in generation \(n+1\) implies that the parent lies in generation
  \(n\).
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.prefix_mem_of_mem`:
  every address prefix of a retained particle is retained at its corresponding
  generation.

The genealogical theorems are proved in the deterministic combinatorial
layer.  This file only evaluates an adapted random population at a sample and
reexports the resulting consequences.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching

namespace RootIndexed.CausalPopulation
open _root_.ProbabilityTheory

variable {Ω Root α X : Type*} [MeasurableSpace Ω]
    {ℱ : MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace Ω)}
    {stepField : Ω → RootIndexed.StepField Root α X}

 theorem initial_mem_and_surviveAlong
    (P : RootIndexed.CausalPopulation Ω Root α X ℱ stepField)
    {n : ℕ} {ω : Ω} {p : RootIndexed.TreeNode Root α} (hp : p ∈ P n ω) :
    (p.1, []) ∈ P 0 ω ∧ surviveAlong (stepField ω p.1) [] p.2 :=
  (P.toPopulation ω).initial_mem_and_surviveAlong hp

theorem initial_mem_of_mem
    (P : RootIndexed.CausalPopulation Ω Root α X ℱ stepField)
    {n : ℕ} {ω : Ω} {p : RootIndexed.TreeNode Root α} (hp : p ∈ P n ω) :
    (p.1, []) ∈ P 0 ω :=
  (P.initial_mem_and_surviveAlong hp).1

theorem surviveAlong_of_mem
    (P : RootIndexed.CausalPopulation Ω Root α X ℱ stepField)
    {n : ℕ} {ω : Ω} {p : RootIndexed.TreeNode Root α} (hp : p ∈ P n ω) :
    surviveAlong (stepField ω p.1) [] p.2 :=
  (P.initial_mem_and_surviveAlong hp).2

theorem parent_mem_of_mem_succ
    (P : RootIndexed.CausalPopulation Ω Root α X ℱ stepField)
    {n : ℕ} {ω : Ω} {q : RootIndexed.TreeNode Root α}
    (hq : q ∈ P (n + 1) ω) :
    Combinatorics.UlamHarris.RootIndexed.parent q ∈ P n ω :=
  (P.toPopulation ω).parent_mem_of_mem_succ hq

theorem prefix_mem_of_mem
    (P : RootIndexed.CausalPopulation Ω Root α X ℱ stepField)
    {n : ℕ} {ω : Ω} {p : RootIndexed.TreeNode Root α}
    (hp : p ∈ P n ω) {k : ℕ} (hk : k ≤ n) :
    (p.1, p.2.take k) ∈ P k ω :=
  (P.toPopulation ω).prefix_mem_of_mem hp k hk

end RootIndexed.CausalPopulation

end ProbabilityTheory.BranchingRandomWalk
