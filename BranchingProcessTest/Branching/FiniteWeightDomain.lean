import Probability.BranchingRandomWalk.Step.Field.FiniteWeight
import Combinatorics.BranchingWalk.Step.Ordering.Ranked
import Mathlib.Tactic.Linarith

open MeasureTheory Combinatorics.Branching ProbabilityTheory.BranchingRandomWalk
open scoped ENNReal

namespace BranchingProcessTest.FiniteWeightDomain

-- Neither a probability measure nor a normalization equation is an input.
-- The sorted counting measure preserves multiplicities, on the actual law.
example {X : Type*} [MeasurableSpace X] (φ : Potential X)
    (μ : Measure (Step ℕ X)) (β : ℝ) (hβ : 0 < β)
    (h : (∫⁻ ξ, totalPotentialWeight φ (-β) ξ ∂μ) ≠ ∞) :
    ∀ᵐ ξ ∂μ, stepPointMeasure (ξ.ranked φ) = stepPointMeasure ξ := by
  filter_upwards [ae_lowerFinite_of_finite_exponentialWeight φ μ (neg_neg_of_pos hβ) h]
    with ξ hξ
  exact Step.ranked_pointMeasure φ ξ hξ

-- All addresses of a countably rooted forest satisfy the finite-weight bound.
example {Root X : Type*} [Countable Root] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (β : ℝ) (h : (∫⁻ ξ, totalPotentialWeight φ (-β) ξ ∂μ) ≠ ∞) :
    ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root) μ,
      ∀ r u, totalPotentialWeight φ (-β) (field r u) ≠ ∞ :=
  RootIndexed.stepFieldLaw_all_finitePotentialWeight φ μ (-β) h

#print axioms ProbabilityTheory.BranchingRandomWalk.ae_totalPotentialWeight_ne_top
#print axioms ProbabilityTheory.BranchingRandomWalk.ae_lowerFinite_of_finite_exponentialWeight
#print axioms ProbabilityTheory.BranchingRandomWalk.RootIndexed.stepFieldLaw_all_finitePotentialWeight
#print axioms Combinatorics.Branching.finite_realized_children_potential_below

end BranchingProcessTest.FiniteWeightDomain
