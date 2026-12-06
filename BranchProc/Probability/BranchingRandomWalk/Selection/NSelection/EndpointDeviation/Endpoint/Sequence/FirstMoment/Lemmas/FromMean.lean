/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.FiniteVariance
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.PositiveMoment.FirstMoment
import BranchProc.Probability.MeasureTheory.Convergence.FirstMoment.FromTails
import BranchProc.MeasureTheory.Integral.MeasurePreserving

namespace BranchProc

/-!
# Endpoint first-moment closure from its upper mean

## Internal proof declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.tendsto_endpoint_L1_of_upper_mean`:
  the common lower polynomial tail and exponential negative endpoint bound
  close the endpoint `L¹` proof once its upper mean is established, for
  `0≤a≤1`. This contains the shared field-law transport and integrability
  steps for positive-root and single-root starts, without a second tail proof.

This is the first-moment closure of Wang Yiyang, *Asymptotic Speed of the
N-Branching Random Walk with Infinite Offspring* (Fudan University, 2026),
March 24, 2026 version, Theorem 1.1 (subsequent AI-developed first-moment extension). The
generic convergence criterion is owned by
`Probability.MeasureTheory.Convergence.FirstMoment.FromTails`.
-/

open _root_.MeasureTheory _root_.Filter _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.ENNReal _root_.Topology
namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
open _root_.ProbabilityTheory
open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine

noncomputable local instance (m : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin m) ℕ) :=
  RootIndexed.addressLinearOrder (Fin m) ℕ
set_option backward.isDefEq.respectTransparency false

lemma tendsto_endpoint_L1_of_upper_mean
    (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hnonempty : L.raw nonemptySupport = 1)
    (hboundary : HasBoundaryNormalization L.potential L.raw)
    (hfirst : HasLeftmostFirstMoment L)
    {sigma a t : ℝ} (hsigma : 0 < sigma)
    (hspine : IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) L.sortedPotentialImage) (sigma ^ 2))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 < t)
    {N H : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t))
    (hmean : ∀ ε > 0, ∀ᶠ n in atTop,
      (∫ field, @countableRootEndpointMinimum ⌊(N n : ℝ) ^ a⌋₊ (N n) (H n)
        (RootIndexed.addressLinearOrder (Fin ⌊(N n : ℝ) ^ a⌋₊) ℕ) field /
          Real.log (N n : ℝ)
        ∂RootIndexed.stepFieldLaw (Root := ℕ) L.sortedPotentialImage) ≤
        -a + (Real.pi ^ 2 / 2) * sigma ^ 2 * t + ε) :
    let P := RootIndexed.stepFieldLaw (Root := ℕ) L.sortedPotentialImage
    let m n := ⌊(N n : ℝ) ^ a⌋₊
    let endpoint n := @countableRootEndpointMinimum (m n) (N n) (H n)
      (RootIndexed.addressLinearOrder (Fin (m n)) ℕ)
    let c := -a + (Real.pi ^ 2 / 2) * sigma ^ 2 * t
    Tendsto (fun n => eLpNorm (fun field => endpoint n field / Real.log (N n : ℝ) - c)
      1 P) atTop (𝓝 0) := by
  intro P m F c
  let μ := L.sortedPotentialImage
  let ℓ n := Real.log (N n : ℝ)
  have hb := L.sortedPotentialImage_hasBoundaryNormalization hboundary
  have hne : μ nonemptySupport = 1 := by
    rw [L.sortedPotentialImage_nonemptySupport, L.sorted_nonemptySupport, hnonempty]
  have hℓ : Tendsto ℓ atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp hN)
  have hsize : ∀ᶠ n in atTop, 0 < m n ∧ 0 < N n ∧ m n ≤ N n := by
    filter_upwards [hN.eventually_ge_atTop 1] with n hn
    have hNr : (1 : ℝ) ≤ N n := by exact_mod_cast hn
    have hmr : (m n : ℝ) ≤ (N n : ℝ) ^ a := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    refine ⟨Nat.floor_pos.mpr (Real.one_le_rpow hNr ha), by omega, ?_⟩
    have hle := Real.rpow_le_rpow_of_exponent_le hNr ha1
    rw [Real.rpow_one] at hle
    exact_mod_cast hmr.trans hle
  have hInt : ∀ᶠ n in atTop, Integrable (F n) P := by
    filter_upwards [hsize] with n hn
    let := RootIndexed.addressLinearOrder (Fin (m n)) ℕ
    exact (RootIndexed.StepField.measurePreserving_first μ (m n)).integrable_comp_of_integrable
      (finiteRootStepFieldLaw_integrable_firstNSelectedEndpointMinimum (m n) (N n) (H n)
        hn.1 hn.2.1 L hboundary hnonempty hfirst)
  have hExp : ∀ᶠ n in atTop, Integrable (fun field => Real.exp (-F n field)) P := by
    filter_upwards [hsize] with n hn
    let := RootIndexed.addressLinearOrder (Fin (m n)) ℕ
    exact (RootIndexed.StepField.measurePreserving_first μ (m n)).integrable_comp_of_integrable
      (finiteRootStepFieldLaw_integrable_exp_neg_firstNSelectedEndpointMinimum
        (m n) (N n) (H n) hn.1 hn.2.1 μ hb hne)
  have hExpBound : ∀ᶠ n in atTop, (∫ field, Real.exp (-F n field) ∂P) ≤ Real.exp (1 * ℓ n) := by
    filter_upwards [hsize, hExp] with n hn he
    let := RootIndexed.addressLinearOrder (Fin (m n)) ℕ
    have hbound := finiteRootStepFieldLaw_lintegral_exp_neg_firstNSelectedEndpointMinimum_le
      (m n) (N n) (H n) hn.1 hn.2.1 μ hb hne
    have hmap := (RootIndexed.StepField.measurePreserving_first μ (m n)).lintegral_comp
      (f := fun field => ENNReal.ofReal (Real.exp
        (-firstNSelectedEndpointMinimum (m n) (N n) (H n) field)))
      (by exact ((measurable_firstNSelectedEndpointMinimum (m n) (N n) (H n)).neg.exp).ennreal_ofReal)
    have hb' : (∫⁻ field, ENNReal.ofReal (Real.exp (-F n field)) ∂P) ≤ (m n : ℝ≥0∞) := by
      change (∫⁻ field, ENNReal.ofReal (Real.exp
        (-firstNSelectedEndpointMinimum (m n) (N n) (H n)
          (RootIndexed.StepField.first (m n) field))) ∂P) ≤ _
      change (∫⁻ field, ENNReal.ofReal (Real.exp
        (-firstNSelectedEndpointMinimum (m n) (N n) (H n)
          (RootIndexed.StepField.first (m n) field))) ∂RootIndexed.stepFieldLaw μ) ≤ _
      rw [hmap]
      simpa only [ENNReal.ofReal_natCast] using hbound
    rw [← ofReal_integral_eq_lintegral_ofReal he
      (Eventually.of_forall fun _ => Real.exp_nonneg _)] at hb'
    have hr := ENNReal.toReal_mono (ENNReal.natCast_ne_top (m n)) hb'
    simp only [ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.exp_nonneg _),
      ENNReal.toReal_natCast] at hr
    have hNr : (0 : ℝ) < N n := by exact_mod_cast hn.2.1
    rw [one_mul, Real.exp_log hNr]
    exact hr.trans (by exact_mod_cast hn.2.2)
  let : IsProbabilityMeasure (tiltedPotentialLaw realPotential (-1) μ) :=
    tiltedPotentialLaw_isProbability realPotential μ hb
  apply tendsto_eLpNorm_one_div_sub_of_lower_tails_and_upper_mean
    (fun _ => P) (fun _ => inferInstance) F hℓ
    (fun n => measurable_countableRootEndpointMinimum (m n) (N n) (H n)) hInt hExp hExpBound
  · intro z hz
    have hscale : Tendsto (fun n => z * ℓ n / ℓ n) atTop (𝓝 z) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hℓ.eventually_gt_atTop 0] with n hn
      exact (mul_div_cancel_right₀ _ hn.ne').symm
    obtain ⟨p, hp, hprob⟩ :=
      eventually_countableRootEndpointMinimum_le_polynomial_of_centeredFiniteVariance μ hb hne
        _ rfl hsigma hspine (fun n => RootIndexed.addressLinearOrder (Fin (m n)) ℕ)
        hN hH hscale ht ha (hsize.mono fun _ h => h.2.2) (hsize.mono fun _ h => h.1)
        (Eventually.of_forall fun n => Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hz
    refine ⟨p, hp, ?_⟩
    filter_upwards [hprob] with n hn
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) hn
  · exact hmean

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
