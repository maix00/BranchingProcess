/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.SpeedLowerBound
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.SpeedUpperBound
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.Lemmas.LowerBound

public import BranchProc.Probability.BranchingRandomWalk.Spine.Variance
public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Spine
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.SpinalWeightTail

namespace BranchProc

@[expose] public section

/-!
# The asymptotic speed of the N-branching random walk

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.exists_speed_with_logSq_limit`: from each deterministic nonempty
  initial population of size at most $N$, the minimum divided by time
  converges almost surely and in $L^1$ to the common speed $v_N$.
  Under boundary normalization, nonempty offspring, the weak
  reproductive tail `x² μ̂{log W+X>x}→0`, centered spinal variance `σ²>0`
  and the leftmost first moment, $v_N(\log N)^2\to\pi^2\sigma^2/2$.
  Finite cross-child weight and a logarithmic square moment are unnecessary.

This is the subsequent AI-developed first-moment extension of the speed formula of Wang
Yiyang, *Asymptotic Speed of the N-Branching
Random Walk with Infinite Offspring* (Fudan University, 2026), March 24, 2026 version,
Theorem 1.2, with the reproductive assumption weakened to B. Mallein,
*N-branching random walk with α-stable spine*, Theorem 1.1, condition (1.9),
arXiv:1503.03762v2, in the reflected finite-variance setting.
-/

open _root_.Asymptotics _root_.BranchProc.Asymptotics _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal

namespace ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open EndpointDeviation _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine

noncomputable local instance (m : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin m) ℕ) :=
  RootIndexed.addressLinearOrder (Fin m) ℕ

/-- Common almost-sure and `L¹` speed and its logarithmic asymptotic under
Mallein's weak reproductive tail (Theorem 1.1, condition (1.9),
arXiv:1503.03762v2), by subsequent AI-developed first-moment refinements of the block
comparisons of Wang Yiyang,
*Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring*
(Fudan University, 2026), March 24, 2026 version, Theorem 1.2. -/
theorem exists_speed_with_logSq_limit
    (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hnonempty : L.raw nonemptySupport = 1)
    (hboundary : HasBoundaryNormalization L.potential L.raw)
    (htail : HasSpinalWeightTail L.potential L.raw)
    (hfirst : HasLeftmostFirstMoment L)
    {sigma : ℝ} (hsigma : 0 < sigma)
    (hspine : IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) L.sortedPotentialImage) (sigma ^ 2)) :
    ∃ speed : ℕ → ℝ,
      (∀ N m : ℕ, 0 < m → m ≤ N → ∀ initial : Fin m → ℝ,
        let P := finiteRootStepFieldLaw L.sortedPotentialImage m
        let endpoint := fun field n =>
          RootIndexed.selectedPopulationEndpointWithParameter m N n (initial, field)
        (∀ᵐ field ∂P, HasAsymptoticSpeed (𝕜 := ℝ) (endpoint field) (speed N)) ∧
        Tendsto (fun n : ℕ => eLpNorm (fun field =>
          (n : ℝ)⁻¹ * endpoint field n - speed N) 1 P) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 2 * speed N) atTop
        (𝓝 ((Real.pi ^ 2 / 2) * sigma ^ 2)) := by
  have hraw := hspine
  rw [L.tiltedPotentialLaw_sortedPotentialImage] at hraw
  have hsuper := isSupercritical_of_centered_positive_spineSecondMoment
    (⟨L.raw, inferInstance⟩ : BranchingProcess.OffspringConfigurationLaw ℕ ℝ)
    L.potential hboundary (sq_pos_of_pos hsigma) hraw
  obtain ⟨speed, hspeed, _⟩ := exists_speed_with_logSq_lowerBound_of_firstMoment L
    hsuper hnonempty hboundary hfirst hsigma hspine
  have hL1 (N : ℕ) (hN : 0 < N) := (hspeed N N hN le_rfl (fun _ => 0)).2
  refine ⟨speed, hspeed, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro r hr
    exact eventually_lt_logSq_mul_speed_of_firstMoment L hnonempty hboundary hfirst
      hsigma hspine speed hL1 hr
  · intro r hr
    exact eventually_logSq_mul_speed_lt_of_firstMoment L hnonempty hboundary htail hfirst
      hsigma hspine speed hL1 hr

end ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
