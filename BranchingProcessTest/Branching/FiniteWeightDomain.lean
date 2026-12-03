module

public import BranchProc.Probability.BranchingRandomWalk.Step.Field.FiniteWeight
public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Field
public import Mathlib.Tactic.Linarith

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open scoped _root_.ENNReal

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

-- Actual single StepLaw construction from finite Laplace expectation, and
-- simultaneous lawfulness at every root/address of its raw forest.
example {Root X : Type*} [Countable Root] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (β : ℝ) (hβ : 0 < β)
    (h : (∫⁻ ξ, totalPotentialWeight φ (-β) ξ ∂μ) ≠ ∞) :
    let L := StepLaw.ranked φ μ
      (ae_lowerFinite_of_finite_exponentialWeight φ μ (by linarith) h)
    ∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Root) μ,
      ∀ r u, field r u ∈ L.ordering.domain := by
  let L := StepLaw.ranked φ μ
    (ae_lowerFinite_of_finite_exponentialWeight φ μ (by linarith) h)
  haveI : IsProbabilityMeasure L.raw := ‹IsProbabilityMeasure μ›
  exact L.field_ae_domain

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.ae_totalPotentialWeight_ne_top
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.ae_lowerFinite_of_finite_exponentialWeight
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.stepFieldLaw_all_finitePotentialWeight
#print axioms BranchProc.Combinatorics.Branching.finite_realized_children_potential_below

end BranchingProcessTest.FiniteWeightDomain

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.field_ae_domain
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.field_map_ordering
