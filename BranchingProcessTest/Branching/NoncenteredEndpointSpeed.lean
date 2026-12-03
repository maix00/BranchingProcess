module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.FirstMoment.Noncentered
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.Noncentered

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.Filter
open scoped _root_.Topology _root_.ENNReal

namespace BranchingProcessTest.NoncenteredEndpointSpeed

noncomputable local instance (m : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin m) ℕ) :=
  RootIndexed.addressLinearOrder (Fin m) ℕ

-- The family/child law stays on the original space, even with negative slope
-- and without finite total mass. It is not an independently defined new bias.
example (μ : Measure (Step ℕ ℝ)) :
    tiltedFamilyChildLaw (realPotential.affine (-2) 3) (-1) μ =
      ENNReal.ofReal (Real.exp (-3)) • tiltedFamilyChildLaw realPotential 2 μ := by
  simpa using tiltedFamilyChildLaw_affine realPotential (-2) 3 (-1) μ

-- The tail identity does not require finite expected family weight.
example (μ : Measure (Step ℕ ℝ)) (a b : ℝ)
    (hfinite : ∀ᵐ ξ ∂μ, totalPotentialWeight realPotential (-a) ξ ≠ ∞) :
    HasSpinalWeightTail (realPotential.affine a b) μ ↔
      BranchProc.MeasureTheory.HasVanishingQuadraticTail
        (tiltedFamilyChildLaw realPotential (-a) μ)
        (fun p => Real.log (totalPotentialWeight realPotential (-a) p.1).toReal +
          a * p.1.potentialValue' realPotential p.2) :=
  hasSpinalWeightTail_affine_iff realPotential μ a b hfinite

-- Empty raw laws are allowed in the tail identity: finite positive Laplace
-- mass, raw nonextinction and spinal variance are not needed for that identity.
example (a b : ℝ) :
    HasSpinalWeightTail (realPotential.affine a b) (0 : Measure (Step ℕ ℝ)) ↔
      BranchProc.MeasureTheory.HasVanishingQuadraticTail
        (tiltedFamilyChildLaw realPotential (-a) (0 : Measure (Step ℕ ℝ)))
        (fun p => Real.log (totalPotentialWeight realPotential (-a) p.1).toReal +
          a * p.1.potentialValue' realPotential p.2) :=
  hasSpinalWeightTail_affine_iff realPotential 0 a b (by simp)

-- The distinguished slot is present even if the original first slot is absent.
-- The relative logarithmic weight cancels the affine shift exactly.
private def onlySecond : Step ℕ ℝ := fun i => if i = 1 then some 2 else none

example : relativeSpinalWeight (realPotential.affine 3 7) (onlySecond, 1) =
    Real.log (totalPotentialWeight realPotential (-3) onlySecond).toReal + 6 := by
  have hfinite : totalPotentialWeight realPotential (-3) onlySecond ≠ ∞ := by
    have he : totalPotentialWeight realPotential (-3) onlySecond =
        ENNReal.ofReal (Real.exp (-6)) := by
      rw [totalPotentialWeight, tsum_eq_single (1 : ℕ)]
      · norm_num [realizedPotentialWeight, onlySecond, survive,
          Step.potentialValue', Step.potentialAt?, realPotential]
      · intro i hi
        simp [realizedPotentialWeight, onlySecond, hi, survive]
    rw [he]
    exact ENNReal.ofReal_ne_top
  simpa [onlySecond, Step.potentialValue', Step.potentialAt?, realPotential,
      show (3 : ℝ) * 2 = 6 by norm_num] using
    relativeSpinalWeight_affine realPotential 3 7 (onlySecond, 1) hfinite
      (by simp [onlySecond, survive])

section ActualRawLaw

variable (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
variable {beta drift sigma : ℝ} (hbeta : 0 < beta)
variable (hnonempty : μ nonemptySupport = 1)
variable (hweight : (∫⁻ ξ, totalPotentialWeight realPotential (-beta) ξ ∂μ) =
  ENNReal.ofReal (Real.exp (-beta * drift)))
variable (htail : BranchProc.MeasureTheory.HasVanishingQuadraticTail
  (tiltedFamilyChildLaw realPotential (-beta) μ)
  (fun p => Real.log (totalPotentialWeight realPotential (-beta) p.1).toReal +
    beta * p.1.potentialValue' realPotential p.2))
variable (hfirst : Integrable (fun ξ : Step ℕ ℝ => max ((ξ.ranked realPotential 0).getD 0) 0) μ)
variable (hsigma : 0 < sigma)
variable (hspine : IsCenteredSecondMoment
  ((ENNReal.ofReal (Real.exp (beta * drift)) • tiltedPotentialLaw realPotential (-beta) μ).map
    (fun x => beta * (x - drift))) (sigma ^ 2))

-- No ordering datum, psi(beta)=0, cross-family second moment, or neighboring
-- exponential moment is supplied by the caller of either original-model entry.
example : ∃ speed : ℕ → ℝ,
    (∀ N m : ℕ, 0 < m → m ≤ N → ∀ initial : Fin m → ℝ,
      let P := finiteRootStepFieldLaw μ m
      let endpoint := fun field n => RootIndexed.selectedPopulationEndpointWithParameter m N n (initial, field)
      (∀ᵐ field ∂P, BranchProc.Asymptotics.HasAsymptoticSpeed (𝕜 := ℝ)
        (endpoint field) (speed N)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun field =>
        (n : ℝ)⁻¹ * endpoint field n - speed N) 1 P) atTop (𝓝 0)) ∧
    Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 2 * (speed N - drift)) atTop
      (𝓝 (((Real.pi ^ 2 / 2) * sigma ^ 2) / beta)) :=
  Selection.NSelection.Frontier.AsymptoticSpeed.exists_speed_with_drift_logSq_limit μ
    hbeta hnonempty hweight htail hfirst hsigma hspine

example {a t : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 < t)
    {N H : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t)) :
    Tendsto (fun n => eLpNorm (fun field =>
      (Selection.NSelection.EndpointDeviation.countableRootEndpointMinimum
        ⌊(N n : ℝ) ^ a⌋₊ (N n) (H n) field -
          drift * (H n : ℝ)) / Real.log (N n : ℝ) -
            (-a + (Real.pi ^ 2 / 2) * sigma ^ 2 * t) / beta)
      1 (RootIndexed.stepFieldLaw (Root := ℕ) μ)) atTop (𝓝 0) :=
  Selection.NSelection.EndpointDeviation.tendsto_eLpNorm_one_countableRootEndpointMinimum_sub_linear_drift
    μ hbeta hnonempty hweight htail hfirst hsigma hspine ha ha1 ht hN hH

end ActualRawLaw

#print axioms BranchProc.MeasureTheory.hasVanishingQuadraticTail_congr_ae
#print axioms BranchProc.MeasureTheory.hasVanishingQuadraticTail_smul_iff
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedFamilyChildLaw_affine
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedPotentialLaw_affine
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.normalized_tiltedPotentialLaw_isProbability
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.tiltedPotentialLaw_affine_logLaplace
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.relativeSpinalWeight_affine
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.hasSpinalWeightTail_affine_iff
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.tendsto_eLpNorm_one_countableRootEndpointMinimum_sub_linear_drift
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.exists_speed_with_drift_logSq_limit

end BranchingProcessTest.NoncenteredEndpointSpeed
