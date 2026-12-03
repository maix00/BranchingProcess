/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Step.Ordering.Monotone
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.Basic
public import BranchProc.Probability.BranchingRandomWalk.Population.Candidates.FullChildren
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.Basic
import all BranchProc.Probability.BranchingRandomWalk.Population.Candidates.Lemmas.FullSelection

namespace BranchProc

/-!
# Full selection versus finite truncation

On a fully ordered multi-root marked tree, the finite first-`N`-slot
selection equals the global top-`N` selection from all realized children,
and the equality holds at each step of the adapted recursion.

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.selectedPopulation_fullSelection_step`
  states, with $C_n$ the full child set of the generation-$n$ population and
  $r\prec q$ the position/address order, that
  $S_{n+1}=\{q\in C_n:\neg\exists t\subseteq C_n,\ |t|=N,
  \forall r\in t,\ r\prec q\}$.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.selectedPopulation_fullSelection_step_ae`
  proves this identity for every $n$ almost surely when the one-step law is
  supported on `orderedSteps`.
-/

open _root_.MeasureTheory

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching _root_.MeasureTheory



/-- On a fully ordered multi-root marked tree, every step of the adapted
finite recursion equals the global top-`N` selection from all countably
many children of its current labelled population. -/
theorem selectedPopulation_fullSelection_step {m : ℕ}
    (N : ℕ) (x : Fin m → ℝ)
    (n : ℕ) (ω : FiniteRootStepField m ℕ ℝ)
    (hω : ∀ i : Fin m, ∀ u : 𝕍,
      ω i u ∈ orderedSteps) :
    (↑(selectedPopulation N x (n + 1) ω) : Set (RootAddress m ℕ)) =
      {q | q ∈ allMultiRootChildren
          (selectedPopulation N x n ω) ω ∧
        fullRankBelow N x ω
          (allMultiRootChildren (selectedPopulation N x n ω) ω) q} := by
  classical
  let s := selectedPopulation N x n ω
  have hsdepth : ∀ p ∈ s, p.2.length = n := by
    intro p hp
    exact selectedPopulation_depth N x n ω p hp
  have hsfilter : s.filter (fun p => p.2.length = n) = s :=
    Finset.filter_true_of_mem hsdepth
  have hcdepth : ∀ q ∈ multiRootCandidates N s ω,
      q.2.length = n + 1 := by
    intro q hq
    exact multiRootCandidates_depth N s ω hsdepth q hq
  have hcfilter :
      (multiRootCandidates N s ω).filter
        (fun q => q.2.length = n + 1) =
      multiRootCandidates N s ω :=
    Finset.filter_true_of_mem hcdepth
  change (↑(finiteLeftmostAtGeneration N (n + 1) x ω
    (multiRootCandidatesAtGeneration N n s ω)) :
      Set (RootAddress m ℕ)) = _
  simp only [multiRootCandidatesAtGeneration,
    finiteLeftmostAtGeneration, hsfilter, hcfilter]
  exact finiteLeftmost_eq_fullSelection N x s ω
    (fun p _ => hω p.1 p.2)

theorem selectedPopulation_fullSelection_step_ae
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ orderedSteps = 1)
    {m : ℕ} (N : ℕ) (x : Fin m → ℝ) :
    ∀ᵐ ω ∂finiteRootStepFieldLaw μ m, ∀ n : ℕ,
      (↑(selectedPopulation N x (n + 1) ω) : Set (RootAddress m ℕ)) =
        {q | q ∈ allMultiRootChildren
            (selectedPopulation N x n ω) ω ∧
          fullRankBelow N x ω
            (allMultiRootChildren
              (selectedPopulation N x n ω) ω) q} := by
  filter_upwards [finiteRootStepFieldLaw_ae_all_of_measure_one
    orderedSteps_measurable μ hμ m] with ω hω
  exact fun n => selectedPopulation_fullSelection_step N x n ω hω

end ProbabilityTheory.BranchingRandomWalk
