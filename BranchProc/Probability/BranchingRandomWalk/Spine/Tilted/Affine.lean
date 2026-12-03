/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.Law
public import BranchProc.Combinatorics.BranchingWalk.Step.Potential.Affine

namespace BranchProc

/-!
# Affine covariance of the one-generation spinal laws

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedFamilyChildLaw_affine`
  gives `Q_(aφ+b,θ) = exp(θb) • Q_(φ,θa)` on the original family/child space.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.normalized_tiltedPotentialLaw_isProbability`
  identifies the original normalized tilted intensity as a probability measure
  from a finite positive one-parameter Laplace quantity.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedPotentialLaw_affine_logLaplace`
  identifies the normalized spinal law exactly as the affine pushforward of
  that original probability measure, without centering or derivative assumptions.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedPotentialLaw_affine`
  gives `ν_(aφ+b,θ) = exp(θb) • (ν_(φ,θa).map (a·+b))`.

Both identities allow infinite measures, arbitrary real slopes, and countably
infinite offspring. No probability normalization, moment, ordering or centering
is assumed. The selected child is present almost surely under the existing
family/child measure; absent slots do not acquire an affine shift.
These are the exact intensity-law identities underlying the normalization in
B. Jaffuel, “The critical barrier for the survival of branching random walk with
absorption,” *Ann. Inst. H. Poincaré Probab. Statist.* 48 (2012), §1 p. 990,
DOI 10.1214/11-AIHP453. There is no additional spinal construction.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal

/-- Affine observation multiplies the existing joint bias by one constant. -/
theorem tiltedFamilyChildLaw_affine {ι X : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSpace X]
    (φ : Potential X) (a b θ : ℝ) (μ : Measure (Step ι X)) :
    tiltedFamilyChildLaw (φ.affine a b) θ μ =
      ENNReal.ofReal (Real.exp (θ * b)) • tiltedFamilyChildLaw φ (θ * a) μ := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_smul_measure, lintegral_tiltedFamilyChildLaw _ _ _ hf,
    lintegral_tiltedFamilyChildLaw _ _ _ hf]
  simp_rw [realizedPotentialWeight_affine, mul_assoc, ENNReal.tsum_mul_left]
  exact lintegral_const_mul _ (Measurable.tsum fun i =>
    (realizedPotentialWeight_measurable φ (θ * a) i).mul
      (hf.comp (measurable_id.prodMk measurable_const)))

/-- The scalar increment law is the affine pushforward of the original tilt. -/
theorem tiltedPotentialLaw_affine {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (a b θ : ℝ) (μ : Measure (Step ι X)) :
    tiltedPotentialLaw (φ.affine a b) θ μ =
      ENNReal.ofReal (Real.exp (θ * b)) •
        (tiltedPotentialLaw φ (θ * a) μ).map (fun x => a * x + b) := by
  let _ : MeasurableSpace ι := ⊤
  let _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hm (ψ : Potential X) : Measurable (fun p : Step ι X × ι =>
      p.1.potentialValue' ψ p.2) :=
    measurable_from_prod_countable_left (fun i => Step.potentialValue'_measurable ψ i)
  have he : (fun p : Step ι X × ι => p.1.potentialValue' (φ.affine a b) p.2) =ᵐ[
      tiltedFamilyChildLaw φ (θ * a) μ] fun p => a * p.1.potentialValue' φ p.2 + b := by
    filter_upwards [ae_tiltedFamilyChildLaw_survive φ (θ * a) μ] with p hp
    obtain ⟨x, hx⟩ := hp
    simp [Step.potentialValue', Step.potentialAt?, hx]
  change (tiltedFamilyChildLaw (φ.affine a b) θ μ).map _ = _
  rw [tiltedFamilyChildLaw_affine, Measure.map_smul _ (hm _).aemeasurable,
    Measure.map_congr he]
  apply congrArg (fun ν : Measure ℝ => ENNReal.ofReal (Real.exp (θ * b)) • ν)
  simpa only [tiltedPotentialLaw, Function.comp_def] using
    (Measure.map_map (show Measurable (fun x : ℝ => a * x + b) from by fun_prop)
      (hm φ) (μ := tiltedFamilyChildLaw φ (θ * a) μ)).symm

/-- The normalized original tilted intensity is a probability measure. -/
theorem normalized_tiltedPotentialLaw_isProbability
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) (theta : ℝ)
    (hpos : 0 < ∫⁻ ξ, totalPotentialWeight φ theta ξ ∂μ)
    (hfinite : (∫⁻ ξ, totalPotentialWeight φ theta ξ ∂μ) ≠ ∞) :
    IsProbabilityMeasure
      ((∫⁻ ξ, totalPotentialWeight φ theta ξ ∂μ)⁻¹ • tiltedPotentialLaw φ theta μ) := by
  constructor
  rw [smul_apply, smul_eq_mul, tiltedPotentialLaw_apply_univ]
  exact ENNReal.inv_mul_cancel hpos.ne' hfinite

/-- The centered-coordinate spine is the pushforward of the original normalized
intensity `Q_beta`, not a new probability measure assumed independently. -/
theorem tiltedPotentialLaw_affine_logLaplace
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) (beta : ℝ)
    (hpos : 0 < ∫⁻ ξ, totalPotentialWeight φ (-beta) ξ ∂μ)
    (hfinite : (∫⁻ ξ, totalPotentialWeight φ (-beta) ξ ∂μ) ≠ ∞) :
    tiltedPotentialLaw (φ.affine beta
        (Real.log (∫⁻ ξ, totalPotentialWeight φ (-beta) ξ ∂μ).toReal)) (-1) μ =
      ((∫⁻ ξ, totalPotentialWeight φ (-beta) ξ ∂μ)⁻¹ •
        tiltedPotentialLaw φ (-beta) μ).map
          (fun x => beta * x +
            Real.log (∫⁻ ξ, totalPotentialWeight φ (-beta) ξ ∂μ).toReal) := by
  let Φ := ∫⁻ ξ, totalPotentialWeight φ (-beta) ξ ∂μ
  have hr : 0 < Φ.toReal := ENNReal.toReal_pos hpos.ne' hfinite
  have hc : ENNReal.ofReal (Real.exp (-Real.log Φ.toReal)) = Φ⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hr, ENNReal.ofReal_inv_of_pos hr,
      ENNReal.ofReal_toReal hfinite]
  rw [tiltedPotentialLaw_affine]
  simp only [neg_one_mul]
  rw [Measure.map_smul _ (show Measurable (fun x : ℝ => beta * x + Real.log Φ.toReal)
    from by fun_prop).aemeasurable]
  rw [hc]

end ProbabilityTheory.BranchingRandomWalk.Spine

end
