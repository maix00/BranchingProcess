/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Assumptions.Structural
public import BranchProc.Combinatorics.BranchingWalk.Step.Potential.Affine

namespace BranchProc

/-!
# Normalization from a finite positive Laplace quantity

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.hasBoundaryNormalization_affine_logLaplace`:
  if `Φ = E[∑ exp(-β φ(child))]` is finite and positive, then the increment
  observation `β * φ + log Φ` has expected total negative exponential weight one.
  This requires no neighborhood exponential moment, derivative, or pre-existing
  normalization. The outer measure need not be a probability measure.

The affine change is the one in B. Jaffuel, “The critical barrier for the survival
of branching random walk with absorption,” *Ann. Inst. H. Poincaré Probab.
Statist.* 48 (2012), 989–1009, §1, p. 990, DOI 10.1214/11-AIHP453. The algebraic
normalization alone does not assert existence of a critical parameter or
centering of its tilted intensity.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.Combinatorics.Branching

/-- A finite positive one-parameter Laplace quantity suffices for normalization. -/
theorem hasBoundaryNormalization_affine_logLaplace
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) (beta : ℝ)
    (hpos : 0 < ∫⁻ ξ, totalPotentialWeight φ (-beta) ξ ∂μ)
    (hfinite : (∫⁻ ξ, totalPotentialWeight φ (-beta) ξ ∂μ) ≠ ∞) :
    HasBoundaryNormalization
      (φ.affine beta (Real.log (∫⁻ ξ, totalPotentialWeight φ (-beta) ξ ∂μ).toReal)) μ := by
  let Φ := ∫⁻ ξ, totalPotentialWeight φ (-beta) ξ ∂μ
  have hreal : 0 < Φ.toReal := ENNReal.toReal_pos hpos.ne' hfinite
  change (∫⁻ ξ, totalPotentialWeight (φ.affine beta (Real.log Φ.toReal)) (-1) ξ ∂μ) = 1
  simp only [totalPotentialWeight_affine, neg_mul, one_mul]
  rw [lintegral_const_mul _ (totalPotentialWeight_measurable φ (-beta))]
  change ENNReal.ofReal (Real.exp (-Real.log Φ.toReal)) * Φ = 1
  rw [Real.exp_neg, Real.exp_log hreal]
  rw [ENNReal.ofReal_inv_of_pos hreal, ENNReal.ofReal_toReal hfinite]
  exact ENNReal.inv_mul_cancel hpos.ne' hfinite

end ProbabilityTheory.BranchingRandomWalk

end
