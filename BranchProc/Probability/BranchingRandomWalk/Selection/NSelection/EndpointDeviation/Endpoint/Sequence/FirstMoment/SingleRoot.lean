/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.FirstMoment.HorizonWindow
public import BranchProc.Probability.BranchingRandomWalk.Spine.Variance
import Mathlib.MeasureTheory.Function.L2Space
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.FirstMoment.Lemmas.SingleRootMean
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.FirstMoment.Lemmas.FromMean

namespace BranchProc

/-!
# Single-root endpoint convergence under the weak reproductive tail

## Public declarations

In `ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation`:

* `tendsto_eLpNorm_one_singleRootEndpointMinimum_div_sub_of_spinalWeightTail`:
  for one particle at zero, `H_n/log³N_n→t>0`, boundary-normalized nonempty
  offspring, centered spinal variance `σ²>0`, Mallein's weak
  reproductive tail and `E[(Ξ₁)⁺]<∞`,
  `‖M_(H_n)/logN_n−π²σ²t/2‖₁→0` on the actual countable-root field law.
* `tendsto_integral_singleRootEndpointMinimum_div_of_spinalWeightTail`:
  the corresponding expectation converges to `π²σ²t/2`.

No finite cross-child weight, positive exponential leftmost moment, fourth
leftmost moment or uniform-in-time endpoint limit is assumed or concluded.
The pre-sampled restart and stopping-time continuation build on Wang Yiyang, *Asymptotic Speed of the
N-Branching Random Walk with Infinite Offspring* (Fudan University, 2026),
March 24, 2026 version, Theorems 1.1–1.2. The first-moment failure truncation is a
subsequent AI-developed refinement. The growth exponent and split budget are chosen
for each positive error tolerance. The continuation uses the positive-start
weak-tail `L¹` theorem uniformly over the deterministic remaining-time window.
The tail condition is B. Mallein, *N-branching random walk with α-stable spine*,
Theorem 1.1 (1.9), arXiv:1503.03762v2; published in Theory Probab. Appl.
62 (2018), 295–318, DOI 10.1137/S0040585X97T988611.
-/

@[expose] public section
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Filter
open scoped _root_.ENNReal _root_.Topology
namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
open _root_.ProbabilityTheory
open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine

noncomputable local instance (m : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin m) ℕ) :=
  RootIndexed.addressLinearOrder (Fin m) ℕ
set_option backward.isDefEq.respectTransparency false

private lemma supercritical_of_spinal_variance
    (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hb : HasBoundaryNormalization L.potential L.raw) {sigma : ℝ} (hsigma : 0 < sigma)
    (hspine : IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) L.sortedPotentialImage) (sigma ^ 2)) :
    BranchingProcess.OffspringConfigurationLaw.IsSupercritical
      (⟨L.raw, inferInstance⟩ : BranchingProcess.OffspringConfigurationLaw ℕ ℝ) := by
  rw [L.tiltedPotentialLaw_sortedPotentialImage] at hspine
  exact isSupercritical_of_centered_positive_spineSecondMoment ⟨L.raw, inferInstance⟩
    L.potential hb (sq_pos_of_pos hsigma) hspine

private lemma eventually_singleRootMean_div_log_le
    (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hsuper : BranchingProcess.OffspringConfigurationLaw.IsSupercritical
      (⟨L.raw, inferInstance⟩ : BranchingProcess.OffspringConfigurationLaw ℕ ℝ))
    (hne : L.raw nonemptySupport = 1)
    (hb : HasBoundaryNormalization L.potential L.raw)
    (htail : HasSpinalWeightTail L.potential L.raw) (hfirst : HasLeftmostFirstMoment L)
    {sigma t ε : ℝ} (hsigma : 0 < sigma)
    (hspine : IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) L.sortedPotentialImage) (sigma ^ 2))
    (ht : 0 < t) (hε : 0 < ε)
    {N H : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t)) :
    ∀ᶠ n in atTop,
      (∫ field, @countableRootEndpointMinimum 1 (N n) (H n)
        (RootIndexed.addressLinearOrder (Fin 1) ℕ) field / Real.log (N n : ℝ)
        ∂RootIndexed.stepFieldLaw (Root := ℕ) L.sortedPotentialImage) ≤
        (Real.pi ^ 2 / 2) * sigma ^ 2 * t + ε := by
  let c := (Real.pi ^ 2 / 2) * sigma ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hrem (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (T : ℕ → ℕ)
      (hT : Tendsto (fun n => (T n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 0)) :
      ∀ᶠ n in atTop, ∀ i ≤ T n,
        (∫ field, firstNSelectedEndpointMinimum ⌊(N n : ℝ) ^ a⌋₊ (N n) (H n - i) field
          ∂finiteRootStepFieldLaw L.sortedPotentialImage ⌊(N n : ℝ) ^ a⌋₊) ≤
          (c * t + ε / 6) * Real.log (N n : ℝ) := by
    have hm := eventually_countableRootEndpointMean_sub_horizon_le_of_spinalWeightTail L
      hne hb htail hfirst hsigma hspine ha ha1.le ht (by positivity : 0 < ε / 6) hN hH hT
    have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
    filter_upwards [hm, hN.eventually_ge_atTop 1, hlog.eventually_gt_atTop 0]
      with n hn hNn hl i hi
    let m := ⌊(N n : ℝ) ^ a⌋₊
    have hmp : 0 < m := Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hNn) ha.le)
    have hI := finiteRootStepFieldLaw_integrable_firstNSelectedEndpointMinimum m (N n) (H n - i)
      hmp (by omega) L hb hne hfirst
    have htransport := BranchProc.MeasureTheory.MeasurePreserving.integral_comp_of_integrable (hφ := (RootIndexed.StepField.measurePreserving_first L.sortedPotentialImage m)) hI
    have h := hn i hi
    change (∫ field, firstNSelectedEndpointMinimum m (N n) (H n - i)
      (RootIndexed.StepField.first m field) / Real.log (N n : ℝ)
      ∂RootIndexed.stepFieldLaw (Root := ℕ) L.sortedPotentialImage) ≤ -a + c * t + ε / 6 at h
    rw [integral_div, htransport] at h
    exact (div_le_iff₀ hl).mp (h.trans (by linarith))
  have hm := eventually_singleRootEndpointMean_div_log_le_of_remainingMean L hsuper hne hb hfirst
    hc ht hN hH hε hrem
  filter_upwards [hm, hN.eventually_ge_atTop 1] with n hn hNn
  have hI := finiteRootStepFieldLaw_integrable_firstNSelectedEndpointMinimum 1 (N n) (H n)
    (by norm_num) (by omega) L hb hne hfirst
  have hi := BranchProc.MeasureTheory.MeasurePreserving.integral_comp_of_integrable (hφ := (RootIndexed.StepField.measurePreserving_first L.sortedPotentialImage 1)) hI
  rw [integral_div]
  change (∫ field, firstNSelectedEndpointMinimum 1 (N n) (H n)
    (RootIndexed.StepField.first 1 field) ∂RootIndexed.stepFieldLaw L.sortedPotentialImage) /
    Real.log (N n : ℝ) ≤ _
  rw [hi]
  exact hn

/-- Single-root `L¹` endpoint limit at logarithmic-cube time, using Mallein's
weak tail and the original leftmost positive first moment. This is the
`a=0` strengthening of Wang Yiyang, March 24, 2026 version, Theorem 1.1. -/
theorem tendsto_eLpNorm_one_singleRootEndpointMinimum_div_sub_of_spinalWeightTail
    (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hnonempty : L.raw nonemptySupport = 1)
    (hboundary : HasBoundaryNormalization L.potential L.raw)
    (htail : HasSpinalWeightTail L.potential L.raw)
    (hfirst : HasLeftmostFirstMoment L)
    {sigma t : ℝ} (hsigma : 0 < sigma)
    (hspine : IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) L.sortedPotentialImage) (sigma ^ 2))
    (ht : 0 < t) {N H : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t)) :
    let P := RootIndexed.stepFieldLaw (Root := ℕ) L.sortedPotentialImage
    Tendsto (fun n => eLpNorm (fun field =>
      @countableRootEndpointMinimum 1 (N n) (H n)
        (RootIndexed.addressLinearOrder (Fin 1) ℕ) field / Real.log (N n : ℝ) -
          (Real.pi ^ 2 / 2) * sigma ^ 2 * t) 1 P) atTop (𝓝 0) := by
  have hsuper := supercritical_of_spinal_variance L hboundary hsigma hspine
  have heq (n : ℕ) :
      @countableRootEndpointMinimum ⌊(N n : ℝ) ^ (0 : ℝ)⌋₊ (N n) (H n)
        (RootIndexed.addressLinearOrder (Fin ⌊(N n : ℝ) ^ (0 : ℝ)⌋₊) ℕ) =
      @countableRootEndpointMinimum 1 (N n) (H n)
        (RootIndexed.addressLinearOrder (Fin 1) ℕ) :=
    congrArg (fun m : ℕ => @countableRootEndpointMinimum m (N n) (H n)
      (RootIndexed.addressLinearOrder (Fin m) ℕ)) (by simp)
  have hmean (ε : ℝ) (hε : 0 < ε) := eventually_singleRootMean_div_log_le L hsuper
    hnonempty hboundary htail hfirst hsigma hspine ht hε hN hH
  have hi := tendsto_endpoint_L1_of_upper_mean L hnonempty hboundary hfirst hsigma hspine
    (a := 0) le_rfl (by norm_num) ht hN hH (by
      simpa only [heq, neg_zero, zero_add] using hmean)
  simpa only [heq, neg_zero, zero_add] using hi

/-- Expectation convergence follows from the same single-root `L¹` theorem by
native continuity of the Bochner integral; no separate integrability assumption
on a high moment or endpoint maximum is introduced. -/
theorem tendsto_integral_singleRootEndpointMinimum_div_of_spinalWeightTail
    (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hnonempty : L.raw nonemptySupport = 1)
    (hboundary : HasBoundaryNormalization L.potential L.raw)
    (htail : HasSpinalWeightTail L.potential L.raw)
    (hfirst : HasLeftmostFirstMoment L)
    {sigma t : ℝ} (hsigma : 0 < sigma)
    (hspine : IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) L.sortedPotentialImage) (sigma ^ 2))
    (ht : 0 < t) {N H : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t)) :
    Tendsto (fun n => ∫ field, @countableRootEndpointMinimum 1 (N n) (H n)
      (RootIndexed.addressLinearOrder (Fin 1) ℕ) field / Real.log (N n : ℝ)
      ∂RootIndexed.stepFieldLaw (Root := ℕ) L.sortedPotentialImage) atTop
        (𝓝 ((Real.pi ^ 2 / 2) * sigma ^ 2 * t)) := by
  let P := RootIndexed.stepFieldLaw (Root := ℕ) L.sortedPotentialImage
  let F n := @countableRootEndpointMinimum 1 (N n) (H n)
    (RootIndexed.addressLinearOrder (Fin 1) ℕ)
  let c := (Real.pi ^ 2 / 2) * sigma ^ 2 * t
  have hL1 := tendsto_eLpNorm_one_singleRootEndpointMinimum_div_sub_of_spinalWeightTail
    L hnonempty hboundary htail hfirst hsigma hspine ht hN hH
  have hInt : ∀ᶠ n in atTop, Integrable (fun field => F n field / Real.log (N n : ℝ)) P := by
    filter_upwards [hN.eventually_ge_atTop 1] with n hn
    have hi := finiteRootStepFieldLaw_integrable_firstNSelectedEndpointMinimum 1 (N n) (H n)
      (by norm_num) (by omega) L hboundary hnonempty hfirst
    exact ((RootIndexed.StepField.measurePreserving_first L.sortedPotentialImage 1).integrable_comp_of_integrable hi).div_const _
  simpa using tendsto_integral_of_L1' (fun _ => c) hInt hL1

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
