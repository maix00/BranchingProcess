/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Capacity.Basic
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Path.Bound
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.FiniteExpectations
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.Identity
public import BranchProc.Probability.Process.RandomWalk.Path.Restart.FirstMoment

namespace BranchProc

/-!
# First moments of causally selected populations

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.lintegral_size_le_sum_pathGeneration_restartedWindow`:
  `E size(P_R,n) ≤ ∑_(r∈R) E pathGeneration(φ,n,Ψ,xᵣ)` for the actual
  offspring law, without boundary normalization or moment assumptions.

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.lintegral_size_le_spine_restartedWindow` bounds the expected size of the
  one-root selected generation by the tilted-spine integral
  `∫⁻ increment, exp(displacement n increment) * restartedWindowTest ...`.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.lintegral_size_le_sum_spine_restartedWindow` gives the corresponding
  finite-root bound, summing that integral over the initial roots.

The pathwise bounds are integrated under the root-indexed field law and then
reduced to one-dimensional spine expectations.

Write `\Psi_{c,W}` for `restartedWindowTest`, `H_n(x,\xi)` for the increment
history starting at `x`, and `S_n(\xi)` for its displacement. For the selected
population `P` from one root `r`, and `P_R` from a finite root set `R`, the
first-moment bounds are

\[\begin{aligned}
\int^-\operatorname{size}(P,n,\omega)\,d\nu_{\mathrm{field}}(\omega)
&\le\int^- e^{S_n(\xi)}\Psi_{c,W}\bigl(H_n(x_r,\xi)\bigr)
  \,d\nu_{\mathrm{tilt}}(\xi),\\
\int^-\operatorname{size}(P_R,n,\omega)\,d\nu_{\mathrm{field}}(\omega)
&\le\sum_{r\in R}\int^- e^{S_n(\xi)}
  \Psi_{c,W}\bigl(H_n(x_r,\xi)\bigr)\,d\nu_{\mathrm{tilt}}(\xi).
\end{aligned}\]
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal _root_.BigOperators

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open Combinatorics.Branching.Walk
open _root_.BranchProc.ProbabilityTheory.RandomWalk
namespace RootIndexed.CausalPopulation
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Finite-root population size is controlled by the actual single-root
path counts under the same offspring law. No boundary normalization or moment
assumption is required; root marginal integration is the only law transfer. -/
theorem lintegral_size_le_sum_pathGeneration_restartedWindow
    {Root α Mark : Type*} [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (roots : Finset Root) (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (hd : Measurable d)
    (μ : Measure (Combinatorics.Branching.Step α Mark))
    [IsProbabilityMeasure μ]
    (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ n, MeasurableSet (window n))
    (hzero : 0 ∈ window 0)
    (upper : ℕ → ℝ) (hupper : ∀ n, window n ⊆ Set.Iic (upper n))
    (n : ℕ) :
    let P := ofRestartedRealPositionSets initialPosition d hd
      (RootIndexed.initialPopulation (α := α) roots)
      (by simp [RootIndexed.mem_initialPopulation_iff])
      cutoff window hwindow upper hupper
    (∫⁻ field, P.size n field
        ∂RootIndexed.stepFieldLaw (Root := Root) μ) ≤
      ∑ r ∈ roots, ∫⁻ tree,
        pathGeneration (⟨d, hd⟩ : Potential Mark) n
          (restartedWindowTest cutoff window) (initialPosition r) tree
        ∂ProbabilityTheory.BranchingProcess.offspringFieldLaw μ := by
  dsimp only
  let test : (Fin (n + 1) → ℝ) → ENNReal := restartedWindowTest cutoff window
  have htest : Measurable test := restartedWindowTest_measurable cutoff window hwindow
  refine (lintegral_mono fun field =>
    size_le_sum_pathGeneration_restartedWindow roots initialPosition d hd
      cutoff window hwindow hzero upper hupper n field).trans_eq ?_
  exact RootIndexed.lintegral_finset_root_observables μ roots
    (fun r tree => pathGeneration (⟨d, hd⟩ : Potential Mark) n test (initialPosition r) tree)
    (fun r _ => pathGeneration_measurable (⟨d, hd⟩ : Potential Mark) n htest
      (initialPosition r))

/-- The first moment of a one-root restarted selected generation is bounded by
the corresponding spine path expectation.  This theorem contains no second
moment or pair estimate. -/
theorem lintegral_size_le_spine_restartedWindow
    {Root α Mark : Type*} [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (r : Root) (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (hd : Measurable d)
    (μ : Measure (Combinatorics.Branching.Step α Mark))
    [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization (⟨d, hd⟩ : Potential Mark) μ)
    (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ n, MeasurableSet (window n))
    (hzero : 0 ∈ window 0)
    (upper : ℕ → ℝ) (hupper : ∀ n, window n ⊆ Set.Iic (upper n))
    (n : ℕ) :
    let P := ofRestartedRealPositionSets initialPosition d hd
      ({(r, ([] : TreeNode α))} : Finset (RootIndexed.TreeNode Root α))
      (by simp) cutoff window hwindow upper hupper
    (∫⁻ field, P.size n field
        ∂RootIndexed.stepFieldLaw (Root := Root) μ) ≤
      ∫⁻ increment,
        ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) *
          restartedWindowTest cutoff window
            (history n (initialPosition r) increment)
        ∂tiltedIncrementFieldLaw (⟨d, hd⟩ : Potential Mark) μ := by
  dsimp only
  have h := lintegral_size_le_sum_pathGeneration_restartedWindow ({r} : Finset Root)
    initialPosition d hd μ cutoff window hwindow hzero upper hupper n
  simp only [RootIndexed.initialPopulation, Finset.map_singleton, Finset.sum_singleton,
    Function.Embedding.coeFn_mk] at h
  exact h.trans_eq (pathManyToOneCore (⟨d, hd⟩ : Potential Mark) μ hboundary n
    (restartedWindowTest_measurable cutoff window hwindow) (initialPosition r))

/-- The finite-root selected population needs only the sum of the corresponding
one-dimensional spine expectations.  No independence between the summands
is used in this first-moment estimate. -/
theorem lintegral_size_le_sum_spine_restartedWindow
    {Root α Mark : Type*} [Countable α] [MeasurableSpace Mark]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    (roots : Finset Root) (initialPosition : Root → ℝ) (d : Mark → ℝ)
    (hd : Measurable d)
    (μ : Measure (Combinatorics.Branching.Step α Mark))
    [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization (⟨d, hd⟩ : Potential Mark) μ)
    (cutoff : ℕ)
    (window : ℕ → Set ℝ) (hwindow : ∀ n, MeasurableSet (window n))
    (hzero : 0 ∈ window 0)
    (upper : ℕ → ℝ) (hupper : ∀ n, window n ⊆ Set.Iic (upper n))
    (n : ℕ) :
    let P := ofRestartedRealPositionSets initialPosition d hd
      (RootIndexed.initialPopulation (α := α) roots)
      (by simp [RootIndexed.mem_initialPopulation_iff])
      cutoff window hwindow upper hupper
    (∫⁻ field, P.size n field
        ∂RootIndexed.stepFieldLaw (Root := Root) μ) ≤
      ∑ r ∈ roots, ∫⁻ increment,
        ENNReal.ofReal (Real.exp (AdditivePath.displacement n increment)) *
          restartedWindowTest cutoff window
            (history n (initialPosition r) increment)
        ∂tiltedIncrementFieldLaw (⟨d, hd⟩ : Potential Mark) μ := by
  dsimp only
  refine (lintegral_size_le_sum_pathGeneration_restartedWindow roots initialPosition d hd μ
    cutoff window hwindow hzero upper hupper n).trans_eq ?_
  apply Finset.sum_congr rfl
  intro r _
  exact pathManyToOneCore (⟨d, hd⟩ : Potential Mark) μ hboundary n
    (restartedWindowTest_measurable cutoff window hwindow) (initialPosition r)

end RootIndexed.CausalPopulation
end ProbabilityTheory.BranchingRandomWalk

end
