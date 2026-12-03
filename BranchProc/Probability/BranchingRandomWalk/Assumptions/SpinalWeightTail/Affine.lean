/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Assumptions.SpinalWeightTail
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.Affine

namespace BranchProc

/-!
# Weak reproductive tails before affine normalization

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.relativeSpinalWeight_affine`:
  for a present child of a finite-weight family,
  `log W_(aφ+b) + (aφ(child)+b) = log W_φ(-a) + aφ(child)`.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.hasSpinalWeightTail_affine_iff`:
  the weak reproductive tail for `aφ+b` is exactly the tail of
  `log W_φ(-a)+aφ(child)` under the original joint tilt at `-a`, when its
  family weight is finite almost everywhere. Its expectation may be infinite.
  No centering, variance, nonempty raw
  offspring, normalization or logarithmic moment is required.

This identifies B. Mallein, “N-branching random walk with α-stable spine,”
arXiv:1503.03762v2, Theorem 1.1 condition (1.9), in the reflected finite-variance
case, before the affine normalization of B. Jaffuel, “The critical barrier for
the survival of branching random walk with absorption,” *AIHP Probab. Statist.*
48 (2012), §1 p. 990, DOI 10.1214/11-AIHP453. The change of variables does
not establish any new tail or moment from the finite Laplace quantity alone.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open scoped _root_.ENNReal

/-- The affine shift cancels in the relative family/child observation. -/
theorem relativeSpinalWeight_affine {ι X : Type*} [MeasurableSpace X]
    (φ : Potential X) (a b : ℝ) (p : Step ι X × ι)
    (hfinite : totalPotentialWeight φ (-a) p.1 ≠ ∞) (hs : survive p.1 p.2) :
    relativeSpinalWeight (φ.affine a b) p =
      Real.log (totalPotentialWeight φ (-a) p.1).toReal +
        a * p.1.potentialValue' φ p.2 := by
  have hzero : totalPotentialWeight φ (-a) p.1 ≠ 0 :=
    totalPotentialWeight_ne_zero_of_nonempty φ (-a) p.1 ⟨p.2, hs⟩
  have hr : 0 < (totalPotentialWeight φ (-a) p.1).toReal :=
    ENNReal.toReal_pos hzero hfinite
  obtain ⟨x, hx⟩ := hs
  simp only [relativeSpinalWeight, logTotalPotentialWeight, totalPotentialWeight_affine,
    neg_one_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    Real.log_mul (Real.exp_ne_zero _) hr.ne', Real.log_exp,
    Step.potentialValue', Step.potentialAt?, hx, Option.map_some, Option.getD_some,
    Potential.affine_apply]
  ring

/-- The original joint tilt suffices for the reproductive condition; its finite
positive scalar normalization leaves the vanishing quadratic tail unchanged. -/
theorem hasSpinalWeightTail_affine_iff {ι X : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) (a b : ℝ)
    (hfinite : ∀ᵐ ξ ∂μ, totalPotentialWeight φ (-a) ξ ≠ ∞) :
    HasSpinalWeightTail (φ.affine a b) μ ↔
      HasVanishingQuadraticTail (tiltedFamilyChildLaw φ (-a) μ)
        (fun p => Real.log (totalPotentialWeight φ (-a) p.1).toReal +
          a * p.1.potentialValue' φ p.2) := by
  have hweighted : ∀ᵐ ξ ∂μ.withDensity (totalPotentialWeight φ (-a)),
      totalPotentialWeight φ (-a) ξ ≠ ∞ :=
    hfinite.filter_mono
      (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous μ _))
  have hmap : ∀ᵐ ξ ∂(tiltedFamilyChildLaw φ (-a) μ).map Prod.fst,
      totalPotentialWeight φ (-a) ξ ≠ ∞ := by
    rw [tiltedFamilyChildLaw_fst]
    exact hweighted
  have hpair : ∀ᵐ p ∂tiltedFamilyChildLaw φ (-a) μ,
      totalPotentialWeight φ (-a) p.1 ≠ ∞ :=
    ae_of_ae_map measurable_fst.aemeasurable hmap
  have he : relativeSpinalWeight (φ.affine a b) =ᵐ[tiltedFamilyChildLaw φ (-a) μ]
      fun p => Real.log (totalPotentialWeight φ (-a) p.1).toReal +
        a * p.1.potentialValue' φ p.2 := by
    filter_upwards [hpair, ae_tiltedFamilyChildLaw_survive φ (-a) μ] with p hp hs
    exact relativeSpinalWeight_affine φ a b p hp hs
  unfold HasSpinalWeightTail
  rw [tiltedFamilyChildLaw_affine]
  simp only [neg_one_mul]
  rw [hasVanishingQuadraticTail_smul_iff _
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
  exact hasVanishingQuadraticTail_congr_ae he

end ProbabilityTheory.BranchingRandomWalk

end
