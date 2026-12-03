/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.ExponentialWeight
public import BranchProc.Combinatorics.Selection.NSelection.Mechanism.Infinite.Basic

namespace BranchProc

/-!
# Almost-sure lower-finite ordering domains

Finite expected exponential weight at any negative parameter gives finite
potential sublevels almost surely. No boundary normalization, nonempty offspring,
or probability-measure assumption is needed. For positions and a parameter
`β > 0`, use `θ = -β`; finiteness of the exponential expectation, rather than
its logarithm after `ENNReal.toReal`, avoids losing an infinite value.

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.ae_totalPotentialWeight_ne_top`:
  finite expected total exponential weight implies almost-sure finiteness.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.ae_lowerFinite_of_finite_exponentialWeight`:
  a negative parameter supplies the lower-finite potential/old-slot key domain.
-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.Selection.NSelection

open scoped _root_.ENNReal

namespace ProbabilityTheory.BranchingRandomWalk

/-- Finite exponential expectation forces finite weight almost everywhere. -/
theorem ae_totalPotentialWeight_ne_top
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) (θ : ℝ)
    (h : (∫⁻ ξ, totalPotentialWeight φ θ ξ ∂μ) ≠ ∞) :
    ∀ᵐ ξ ∂μ, totalPotentialWeight φ θ ξ ≠ ∞ := by
  filter_upwards [ae_lt_top (totalPotentialWeight_measurable φ θ) h] with ξ hξ
  exact hξ.ne

/-- Finite expected negative exponential weight gives the lawful sorting
domain almost everywhere, with old slots resolving equal potentials. -/
theorem ae_lowerFinite_of_finite_exponentialWeight
    {ι X : Type*} [Countable ι] [LinearOrder ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) {θ : ℝ} (hθ : θ < 0)
    (h : (∫⁻ ξ, totalPotentialWeight φ θ ξ ∂μ) ≠ ∞) :
    ∀ᵐ ξ ∂μ, IsLowerFiniteBy (ξ.potentialValue' φ) (support ξ) := by
  filter_upwards [ae_totalPotentialWeight_ne_top φ μ θ h] with ξ hξ
  exact isLowerFiniteBy_of_level_finite _
    (finite_realized_children_potential_below φ ξ hθ hξ)

end ProbabilityTheory.BranchingRandomWalk
