/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.SelectedFamily
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.RootIndexed

public import Mathlib.Order.Defs.LinearOrder

namespace BranchProc

/-!
# The selected population from a finite set of roots

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.smallInitialPopulation`:
  the first $N$ particles selected from the $m$ roots at positions $x_i$ at generation $n$,
  namely `selectedPopulationTotalized N Finset.univ initialPosition id id n field`.
  Thus
  \[
    P_n=\operatorname{selectedPopulationTotalized}
      (N,\mathrm{univ},0,\mathrm{id},\mathrm{id},n,\mathrm{field}).
  \]

-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.Filter
open scoped _root_.ENNReal

@[expose] public section
namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.ProbabilityTheory

open Combinatorics.Branching
open _root_.BranchProc.Combinatorics.UlamHarris

attribute [local instance] Classical.propDecidable Classical.decEq

noncomputable def smallInitialPopulation (m N n : ℕ) (initialPosition : Fin m → ℝ)
    [LinearOrder (RootIndexed.TreeNode (Fin m) ℕ)]
    (field : FiniteRootStepField m ℕ ℝ) :
    Finset (RootIndexed.TreeNode (Fin m) ℕ) :=
  RootIndexed.selectedPopulationTotalized N
    (Finset.univ : Finset (Fin m)) initialPosition id id n field

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed

end
