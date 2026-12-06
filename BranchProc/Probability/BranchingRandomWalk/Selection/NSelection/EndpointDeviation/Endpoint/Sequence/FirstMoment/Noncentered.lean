/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.FirstMoment.Basic
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Affine
public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Affine
public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Domain
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.Normalization
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.SpinalWeightTail.Affine
public import Mathlib.Probability.IdentDistrib

namespace BranchProc

/-!
# First-moment endpoints in the original coordinates

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.tendsto_eLpNorm_one_countableRootEndpointMinimum_sub_linear_drift`:
  for the actual original raw offspring law and `m=floor(N^a)` zero roots,
  `0≤a≤1`, `H/log³N→t>0`, the corrected endpoint satisfies
  `(M_H-v H)/log N → (-a+π²σ_Y²t/2)/β` in `L¹`.
  Here `β>0`, `Φ(β)=exp(-βv)` is finite positive, the normalized original tilt
  has centered increment `Y=β(X-v)` of positive finite variance `σ_Y²`, the
  original joint reproductive mark has Mallein's weak tail and the physical
  leftmost displacement has an integrable positive part. No supplied sorting
  rule, neighborhood exponential moment or derivative is required.

The original-coordinate endpoint theorem is assembled from the actual raw-law
transport and the centered endpoint theorem. No samplewise permutation of the
same old descendant addresses is assumed. The scalar affine change is that of
B. Jaffuel, *The critical barrier for the survival of branching random walk
with absorption*, AIHP 48 (2012), §1 p. 990, DOI 10.1214/11-AIHP453.
The centered first-moment restart is a subsequent AI-developed extension of the original
results of WANG Yiyang, *Asymptotic Speed of the
N-Branching Random Walk with Infinite Offspring* (unpublished Fudan University
dissertation, 2026), March 24, 2026 version, Theorems 1.1 and 1.2, with the weak reproductive
condition of B. Mallein, arXiv:1503.03762v2, Theorem 1.1 (1.9).
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.Filter
open scoped _root_.Topology _root_.ENNReal

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine

noncomputable local instance (m : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin m) ℕ) :=
  RootIndexed.addressLinearOrder (Fin m) ℕ

set_option backward.isDefEq.respectTransparency false

private theorem identDistrib_countableEndpoint_affine_sorted
    (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hfinite : ∀ᵐ ξ ∂L.raw, ξ.IsLeftLocallyFinite)
    (hnonempty : L.raw nonemptySupport = 1)
    (m N H : ℕ) (hm : 0 < m) (hmN : m ≤ N) (beta b : ℝ) (hbeta : 0 < beta) :
    IdentDistrib (countableRootEndpointMinimum m N H)
      (fun field => beta * countableRootEndpointMinimum m N H field + (H : ℝ) * b)
      (RootIndexed.stepFieldLaw (Root := ℕ)
        (L.sorted.map (Step.map (fun x => beta * x + b))))
      (RootIndexed.stepFieldLaw (Root := ℕ) L.raw) := by
  let _ : MeasurableSpace (RootIndexed.TreeNode (Fin m) ℕ) := ⊤
  let μY := L.sorted.map (Step.map (fun x => beta * x + b))
  have hmeas : Measurable (countableRootEndpointMinimum m N H) :=
    measurable_countableRootEndpointMinimum m N H
  have hfin : Measurable (firstNSelectedEndpointMinimum m N H) :=
    measurable_firstNSelectedEndpointMinimum m N H
  have hrestrict (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ] :
      IdentDistrib (countableRootEndpointMinimum m N H)
        (firstNSelectedEndpointMinimum m N H)
        (RootIndexed.stepFieldLaw (Root := ℕ) μ) (finiteRootStepFieldLaw μ m) :=
    ⟨hmeas.aemeasurable, hfin.aemeasurable, countableRootEndpointMinimum_map_eq μ m N H⟩
  have hpathMeas : Measurable (fun field n =>
      RootIndexed.selectedPopulationEndpointWithParameter m N n ((fun _ => 0), field)) :=
    Measurable.of_eval fun n => (RootIndexed.measurable_selectedPopulationEndpointWithParameter
      m N n).comp (measurable_const.prodMk measurable_id)
  have hpath : IdentDistrib
      (fun field n => RootIndexed.selectedPopulationEndpointWithParameter m N n ((fun _ => 0), field))
      (fun field n => beta * RootIndexed.selectedPopulationEndpointWithParameter m N n
        ((fun _ => 0), field) + (n : ℝ) * b)
      (finiteRootStepFieldLaw μY m) (finiteRootStepFieldLaw L.raw m) := by
    refine ⟨hpathMeas.aemeasurable, ?_, ?_⟩
    · exact (Measurable.of_eval fun n =>
        (measurable_const.mul ((measurable_pi_apply n).comp hpathMeas)).add
          measurable_const).aemeasurable
    · simpa only [mul_zero] using
        RootIndexed.endpointTrajectoryLaw_affine_sorted m N hm hmN L hfinite hnonempty
          (fun _ => 0) beta b hbeta
  have hpoint : IdentDistrib (firstNSelectedEndpointMinimum m N H)
      (fun field => beta * firstNSelectedEndpointMinimum m N H field + (H : ℝ) * b)
      (finiteRootStepFieldLaw μY m) (finiteRootStepFieldLaw L.raw m) := by
    have heq : firstNSelectedEndpointMinimum m N H = fun field =>
        RootIndexed.selectedPopulationEndpointWithParameter m N H ((fun _ => 0), field) :=
      funext (firstNSelectedEndpointMinimum_eq_endpointWithParameter_zero m N H)
    rw [heq]
    exact hpath.comp (measurable_pi_apply H)
  exact (hrestrict μY).trans (hpoint.trans
    ((hrestrict L.raw).comp (show Measurable (fun x : ℝ => beta * x + (H : ℝ) * b)
      from by fun_prop)).symm)

/-- The original-law, noncentered first-moment endpoint limit, by affine
transport of the centered restart theorem. `hweight` is equivalent to
`v=-log Φ(beta)/beta`; it does not require `Φ(beta)=1`. -/
theorem tendsto_eLpNorm_one_countableRootEndpointMinimum_sub_linear_drift
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    {beta drift sigma a t : ℝ} (hbeta : 0 < beta)
    (hnonempty : μ nonemptySupport = 1)
    (hweight : (∫⁻ ξ, totalPotentialWeight realPotential (-beta) ξ ∂μ) =
      ENNReal.ofReal (Real.exp (-beta * drift)))
    (htail : BranchProc.MeasureTheory.HasVanishingQuadraticTail
      (tiltedFamilyChildLaw realPotential (-beta) μ)
      (fun p => Real.log (totalPotentialWeight realPotential (-beta) p.1).toReal +
        beta * p.1.potentialValue' realPotential p.2))
    (hfirst : Integrable (fun ξ : Step ℕ ℝ => max ((ξ.ranked realPotential 0).getD 0) 0) μ)
    (hsigma : 0 < sigma)
    (hspine : IsCenteredSecondMoment
      ((ENNReal.ofReal (Real.exp (beta * drift)) • tiltedPotentialLaw realPotential (-beta) μ).map
        (fun x => beta * (x - drift))) (sigma ^ 2))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 < t)
    {N H : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t)) :
    Tendsto (fun n => eLpNorm (fun field =>
      (countableRootEndpointMinimum ⌊(N n : ℝ) ^ a⌋₊ (N n) (H n) field -
        drift * (H n : ℝ)) / Real.log (N n : ℝ) -
          (-a + (Real.pi ^ 2 / 2) * sigma ^ 2 * t) / beta)
      1 (RootIndexed.stepFieldLaw (Root := ℕ) μ)) atTop (𝓝 0) := by
  have hfinite : (∫⁻ ξ, totalPotentialWeight realPotential (-beta) ξ ∂μ) ≠ ∞ := by
    rw [hweight]
    exact ENNReal.ofReal_ne_top
  let L := StepLaw.ranked realPotential μ
    (ae_lowerFinite_of_finite_exponentialWeight realPotential μ (neg_neg_of_pos hbeta) hfinite)
  let LY := L.affine beta (-beta * drift) hbeta.le
  let _ : IsProbabilityMeasure L.raw := by change IsProbabilityMeasure μ; infer_instance
  let _ : IsProbabilityMeasure LY.raw := by change IsProbabilityMeasure μ; infer_instance
  have hboundary : HasBoundaryNormalization LY.potential LY.raw := by
    change HasBoundaryNormalization (realPotential.affine beta (-beta * drift)) μ
    simpa only [hweight, ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp] using
      hasBoundaryNormalization_affine_logLaplace realPotential μ beta
        (by rw [hweight]; exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hfinite
  have htailY : HasSpinalWeightTail LY.potential LY.raw :=
    (hasSpinalWeightTail_affine_iff realPotential μ beta (-beta * drift)
      (ae_totalPotentialWeight_ne_top realPotential μ (-beta) hfinite)).2 htail
  have hfirstL : HasLeftmostFirstMoment L := by
    change Integrable (fun ξ : Step ℕ ℝ =>
      max ((ξ.ranked realPotential).potentialValue' realPotential 0) 0) μ
    simpa [Step.potentialValue', Step.potentialAt?, realPotential] using hfirst
  have hfirstY : HasLeftmostFirstMoment LY := L.affine_hasLeftmostFirstMoment
    hfirstL beta (-beta * drift) hbeta.le
  have hspineY : IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) LY.sortedPotentialImage) (sigma ^ 2) := by
    rw [LY.tiltedPotentialLaw_sortedPotentialImage]
    change IsCenteredSecondMoment
      (tiltedPotentialLaw (realPotential.affine beta (-beta * drift)) (-1) μ) _
    rw [tiltedPotentialLaw_affine]
    have hs := hspine
    rw [Measure.map_smul _ (show Measurable (fun x : ℝ => beta * (x - drift))
      from by fun_prop).aemeasurable] at hs
    simpa only [neg_one_mul, neg_mul, one_mul, neg_neg, sub_eq_add_neg, mul_add, mul_neg] using hs
  have hnormLaw : LY.sortedPotentialImage =
      L.sorted.map (Step.map (fun x => beta * x + -beta * drift)) := rfl
  have hlimit := tendsto_eLpNorm_one_countableRootEndpointMinimum_div_sub_of_spinalWeightTail
    LY hnonempty hboundary htailY hfirstY hsigma hspineY ha ha1 ht hN hH
  let m (n : ℕ) := ⌊(N n : ℝ) ^ a⌋₊
  let c := -a + (Real.pi ^ 2 / 2) * sigma ^ 2 * t
  have hvalid : ∀ᶠ n in atTop, 0 < m n ∧ m n ≤ N n := by
    filter_upwards [hN.eventually_ge_atTop 1] with n hn
    have hone : 1 ≤ (N n : ℝ) := by exact_mod_cast hn
    exact ⟨Nat.floor_pos.mpr (Real.one_le_rpow hone ha),
      Nat.floor_le_of_le (by simpa using Real.rpow_le_rpow_of_exponent_le hone ha1)⟩
  have hnorms : ∀ᶠ n in atTop,
      eLpNorm (fun field => countableRootEndpointMinimum (m n) (N n) (H n) field /
        Real.log (N n : ℝ) - c) 1
          (RootIndexed.stepFieldLaw (Root := ℕ) LY.sortedPotentialImage) =
      eLpNorm (fun field =>
        (beta * countableRootEndpointMinimum (m n) (N n) (H n) field +
          (H n : ℝ) * (-beta * drift)) / Real.log (N n : ℝ) - c) 1
          (RootIndexed.stepFieldLaw (Root := ℕ) μ) := by
    filter_upwards [hvalid] with n hn
    have hid := identDistrib_countableEndpoint_affine_sorted L
      (ae_isLeftLocallyFinite_of_exponentialMoment μ hbeta hfinite)
      hnonempty (m n) (N n) (H n) hn.1 hn.2 beta (-beta * drift) hbeta
    rw [hnormLaw]
    exact (hid.comp (show Measurable (fun x : ℝ => x / Real.log (N n : ℝ) - c)
      from by fun_prop)).eLpNorm_eq 1
  have hscaled : Tendsto (fun n => eLpNorm (fun field =>
      (beta * countableRootEndpointMinimum (m n) (N n) (H n) field +
        (H n : ℝ) * (-beta * drift)) / Real.log (N n : ℝ) - c) 1
        (RootIndexed.stepFieldLaw (Root := ℕ) μ)) atTop (𝓝 0) :=
    (tendsto_congr' hnorms).1 hlimit
  have hres := ENNReal.Tendsto.const_mul hscaled (Or.inr (by simp : ‖beta⁻¹‖ₑ ≠ ∞))
  simp only [mul_zero] at hres
  convert hres using 1
  funext n
  rw [← eLpNorm_const_smul]
  congr 1
  funext field
  simp only [Pi.smul_apply, smul_eq_mul]
  dsimp [m, c]
  simp only [div_eq_mul_inv, mul_sub, mul_add, ← mul_assoc, inv_mul_cancel₀ hbeta.ne',
    one_mul]
  ring_nf
  simp only [mul_inv_cancel_right₀ hbeta.ne']

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation

end
