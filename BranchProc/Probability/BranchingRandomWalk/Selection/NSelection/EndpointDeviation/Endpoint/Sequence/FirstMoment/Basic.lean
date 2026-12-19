/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.FirstMoment.SingleRoot
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.FiniteVariance
public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Spine
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.Moments
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.FirstMoment.Lemmas.PositiveMean
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.FirstMoment.Lemmas.FromMean
import BranchProc.MeasureTheory.Integral.Convergence.ExceptionalEvent
import BranchProc.MeasureTheory.Integral.MeasurePreserving

namespace BranchProc

/-!
# Endpoint first-moment limits under the weak reproductive tail

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.tendsto_eLpNorm_one_countableRootEndpointMinimum_div_sub_of_spinalWeightTail`:
  for `0≤a≤1`, `H_n/log³N_n→t>0`, boundary normalization, nonempty
  offspring, weak spinal reproductive tails, centered variance `σ²>0`
  and `E[Y⁺]<∞` for the leftmost child, the actual endpoint from
  `⌊N_n^a⌋` zero-position roots satisfies
  `‖M_n/log N_n-(-a+π²σ²t/2)‖₁→0`.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.tendsto_integral_countableRootEndpointMinimum_div_of_spinalWeightTail`:
  under the same assumptions, `E[M_n/log N_n]→-a+π²σ²t/2`.

For positive initial exponents, the positive-tail expectation is bounded by
two independent lineages, using only the leftmost first moment. For `a=0`,
the same pre-sampled restart uses an arbitrarily small entrance budget and
the positive-start mean bound uniformly in its remaining-horizon window. Negative tails use the original
exponential weight bound. The generic first-moment convergence criterion
then completes the limit without finite cross weight or a fourth moment.
This is a subsequent AI-developed weak-tail L¹ extension of the original centered L²
result of Wang Yiyang, *Asymptotic Speed of the
N-Branching Random Walk with Infinite Offspring* (Fudan University, 2026),
March 24, 2026 version, Theorem 1.1, using B. Mallein, *N-branching random walk with
α-stable spine*, Theorem 1.1 condition (1.9), arXiv:1503.03762v2.
-/

@[expose] public section
open _root_.MeasureTheory _root_.Filter _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.ENNReal _root_.Topology
namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
open _root_.ProbabilityTheory
open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine

noncomputable local instance (m : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin m) ℕ) :=
  RootIndexed.addressLinearOrder (Fin m) ℕ

set_option backward.isDefEq.respectTransparency false

/-- The weak-tail `L¹` strengthening of Wang Yiyang, March 24, 2026 version, Theorem 1.1,
for all initial exponents `0≤a≤1`, including one root and full capacity. Only `E[Y⁺]`
is assumed for the leftmost child; the reproductive assumption is precisely
Mallein's Theorem 1.1 (1.9), arXiv:1503.03762v2. -/
theorem tendsto_eLpNorm_one_countableRootEndpointMinimum_div_sub_of_spinalWeightTail
    (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hnonempty : L.raw nonemptySupport = 1)
    (hboundary : HasBoundaryNormalization L.potential L.raw)
    (htail : HasSpinalWeightTail L.potential L.raw)
    (hfirst : HasLeftmostFirstMoment L)
    {sigma a t : ℝ} (hsigma : 0 < sigma)
    (hspine : IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) L.sortedPotentialImage) (sigma ^ 2))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 < t)
    {N H : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t)) :
    let P := RootIndexed.stepFieldLaw (Root := ℕ) L.sortedPotentialImage
    let m n := ⌊(N n : ℝ) ^ a⌋₊
    let endpoint n := @countableRootEndpointMinimum (m n) (N n) (H n)
      (RootIndexed.addressLinearOrder (Fin (m n)) ℕ)
    let c := -a + (Real.pi ^ 2 / 2) * sigma ^ 2 * t
    Tendsto (fun n => eLpNorm (fun field => endpoint n field / Real.log (N n : ℝ) - c)
      1 P) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have ha0' : a = 0 := ha0.symm
    subst a
    have heq (n : ℕ) :
        @countableRootEndpointMinimum ⌊(N n : ℝ) ^ (0 : ℝ)⌋₊ (N n) (H n)
          (RootIndexed.addressLinearOrder (Fin ⌊(N n : ℝ) ^ (0 : ℝ)⌋₊) ℕ) =
        @countableRootEndpointMinimum 1 (N n) (H n)
          (RootIndexed.addressLinearOrder (Fin 1) ℕ) :=
      congrArg (fun m : ℕ => @countableRootEndpointMinimum m (N n) (H n)
        (RootIndexed.addressLinearOrder (Fin m) ℕ)) (by simp)
    have hi := tendsto_eLpNorm_one_singleRootEndpointMinimum_div_sub_of_spinalWeightTail
      L hnonempty hboundary htail hfirst hsigma hspine ht hN hH
    simpa only [heq, neg_zero, zero_add] using hi
  · exact tendsto_endpoint_L1_of_upper_mean L hnonempty hboundary hfirst hsigma hspine
      ha ha1 ht hN hH (fun ε hε =>
        eventually_endpointMean_div_log_le_of_firstMoment L hnonempty hboundary htail hfirst
          hsigma hspine hapos ha1 ht hε hN hH)

/-- Expectation convergence follows from the same `L¹` endpoint theorem
by native continuity of the Bochner integral, without a second proof of
uniform integrability. -/
theorem tendsto_integral_countableRootEndpointMinimum_div_of_spinalWeightTail
    (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hnonempty : L.raw nonemptySupport = 1)
    (hboundary : HasBoundaryNormalization L.potential L.raw)
    (htail : HasSpinalWeightTail L.potential L.raw)
    (hfirst : HasLeftmostFirstMoment L)
    {sigma a t : ℝ} (hsigma : 0 < sigma)
    (hspine : IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) L.sortedPotentialImage) (sigma ^ 2))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 < t)
    {N H : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t)) :
    let P := RootIndexed.stepFieldLaw (Root := ℕ) L.sortedPotentialImage
    let m n := ⌊(N n : ℝ) ^ a⌋₊
    let endpoint n := @countableRootEndpointMinimum (m n) (N n) (H n)
      (RootIndexed.addressLinearOrder (Fin (m n)) ℕ)
    let c := -a + (Real.pi ^ 2 / 2) * sigma ^ 2 * t
    Tendsto (fun n => ∫ field, endpoint n field / Real.log (N n : ℝ) ∂P)
      atTop (𝓝 c) := by
  intro P m F c
  have hL1 := tendsto_eLpNorm_one_countableRootEndpointMinimum_div_sub_of_spinalWeightTail L
    hnonempty hboundary htail hfirst hsigma hspine ha ha1 ht hN hH
  have hInt : ∀ᶠ n in atTop, Integrable (fun field => F n field / Real.log (N n : ℝ)) P := by
    have hfinite := hL1.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ∞ by simp))
    filter_upwards [hfinite] with n hn
    have hi : Integrable (fun field => F n field / Real.log (N n : ℝ) - c) P := by
      apply memLp_one_iff_integrable.mp
      rw [memLp_iff_eLpNorm_of_pos (by simp)]
      exact hn
    convert hi.add (integrable_const c) using 1
    ext field
    change F n field / Real.log (N n : ℝ) = (F n field / Real.log (N n : ℝ) - c) + c
    ring
  simpa using tendsto_integral_of_L1' (fun _ => c) hInt hL1

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
