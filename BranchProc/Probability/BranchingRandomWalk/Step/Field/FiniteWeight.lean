/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Domain
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.Basic

namespace BranchProc

/-!
# Almost-sure finite exponential weights in pre-sampled fields

Finite expected exponential weight gives one-step almost-sure finiteness.  For
countable root and address labels, the same property holds simultaneously at
every coordinate of the root-indexed product field.

For the root-indexed field law, the simultaneous conclusion is

\[\mathbb P\!\left(\forall r\in\mathrm{Root},\ \forall u\in\mathbb V,\;
  \operatorname{totalPotentialWeight}_{\phi,θ}(\omega(r,u))\ne\infty\right)=1.\]

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.stepFieldLaw_all_finitePotentialWeight`:
  for countable roots and slots, the exponential weight is finite at
  every field coordinate almost surely.

-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching

/-- Under finite expected exponential weight, the child weight is
finite at every address in a countably indexed pre-sampled forest, almost surely. -/
theorem RootIndexed.stepFieldLaw_all_finitePotentialWeight
    {Root α X : Type*} [Countable Root] [Countable α] [MeasurableSpace X]
    (φ : Potential X)
    (μ : Measure (Combinatorics.Branching.Step α X)) [IsProbabilityMeasure μ]
    (θ : ℝ) (h : (∫⁻ ξ, totalPotentialWeight φ θ ξ ∂μ) ≠ ∞) :
    ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root) μ,
      ∀ r : Root, ∀ u : TreeNode α,
        totalPotentialWeight φ θ (field r u) ≠ ∞ := by
  let A : Set (Combinatorics.Branching.Step α X) :=
    {ξ | totalPotentialWeight φ θ ξ ≠ ∞}
  have hA : MeasurableSet A := by
    exact (totalPotentialWeight_measurable φ θ
      (measurableSet_singleton (∞ : ENNReal))).compl
  have hμA : μ A = 1 := by
    calc
      μ A = μ Set.univ :=
        (ae_mem_iff_measure_eq hA.nullMeasurableSet).mp (by
          change ∀ᵐ ξ ∂μ, totalPotentialWeight φ θ ξ ≠ ∞
          exact ae_totalPotentialWeight_ne_top φ μ θ h)
      _ = 1 := measure_univ
  simpa only [A, Set.mem_ofPred_eq] using
    (RootIndexed.stepFieldLaw_ae_all_of_measure_one hA μ hμA)

end ProbabilityTheory.BranchingRandomWalk
