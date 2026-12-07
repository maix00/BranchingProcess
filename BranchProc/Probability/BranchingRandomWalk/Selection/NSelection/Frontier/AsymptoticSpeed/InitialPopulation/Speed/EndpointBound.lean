/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.PositiveMoment.FirstMoment
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.InitialPopulation.Speed.Transport
import Mathlib.Tactic

/-!
# The first-moment block estimate for selected speeds

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.speed_ge_of_endpoint_probability`:
  P(M_H≤a)≤p and a≥0 give v_left≥[a(1-p)-log N-1]/H,
  using the existing fixed-N first-moment speed entry.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, (2.4), Lemma 4.4 and §4.3 pp.16–17. Reflection
turns the source positive-part estimate into the left endpoint's negative
part and the right-speed upper bound into a left-speed lower bound. No
finite spinal variance, cross moment or fourth moment is assumed here.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

theorem speed_ge_of_endpoint_probability
    {ι E : Type*} [Countable ι] [MeasurableSpace E]
    {N H : ℕ} (hN : 0 < N) (hH : 0 < H) (L : StepLaw ι ℕ E)
    [IsProbabilityMeasure L.raw]
    (hb : HasBoundaryNormalization L.potential L.raw)
    (hne : L.raw nonemptySupport=1) (hfirst : HasLeftmostFirstMoment L)
    [MeasurableSpace (RootIndexed.TreeNode (Fin N) ℕ)]
    [Countable (RootIndexed.TreeNode (Fin N) ℕ)]
    [LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)]
    [MeasurableSingletonClass (RootIndexed.TreeNode (Fin N) ℕ)]
    {speed a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hL1 : Tendsto (fun n : ℕ => eLpNorm (fun field =>
      (n : ℝ)⁻¹*selectedPopulationEndpointTrajectoryWithParameter N
        ((fun _ => 0),field) n-speed) 1
      (finiteRootStepFieldLaw L.sortedPotentialImage N)) atTop (𝓝 0))
    (hprob : finiteRootStepFieldLaw L.sortedPotentialImage N
      {field | firstNSelectedEndpointMinimum N N H field ≤ a} ≤ ENNReal.ofReal p) :
    (a*(1-p)-(Real.log N+1))/H ≤ speed := by
  let μ := L.sortedPotentialImage
  let P := finiteRootStepFieldLaw μ N
  let M := firstNSelectedEndpointMinimum N N H
  let A := {field | M field ≤ a}
  let I := A.indicator (fun _ => (1 : ℝ))
  have hμb := L.sortedPotentialImage_hasBoundaryNormalization hb
  have hμne : μ nonemptySupport=1 := by
    rw [StepLaw.sortedPotentialImage_nonemptySupport, L.sorted_nonemptySupport, hne]
  obtain ⟨hneg,hnegBound⟩ := EndpointDeviation.integral_negative_endpoint_le_log N H hN μ hμb hμne
  have hM : Integrable M P :=
    finiteRootStepFieldLaw_integrable_firstNSelectedEndpointMinimum N N H hN hN L hb hne hfirst
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_firstNSelectedEndpointMinimum N N H) measurable_const
  have hI : Integrable I P := (integrable_const (1 : ℝ)).indicator hA
  have hIeq : (∫ field, I field ∂P)=P.real A := by
    simpa [I] using integral_indicator_const (1 : ℝ) hA
  have hdom (field : RootIndexed.StepField (Fin N) ℕ ℝ) :
      a-a*I field-max (-M field) 0 ≤ M field := by
    by_cases hf : field ∈ A
    · simp only [I,Set.indicator_of_mem hf,mul_one,sub_self,zero_sub]
      linarith [le_max_left (-M field) 0]
    · have hx : a < M field := lt_of_not_ge hf
      simp only [I,Set.indicator_of_notMem hf,mul_zero,sub_zero]
      linarith [le_max_right (-M field) 0]
  have hlow : a-a*P.real A-(Real.log N+1) ≤ ∫ field, M field ∂P := by
    have hm := integral_mono (((integrable_const a).sub (hI.const_mul a)).sub hneg) hM hdom
    simp only [Pi.sub_apply] at hm
    rw [integral_sub (f := fun field => a-a*I field) (g := fun field => max (-M field) 0)
      ((integrable_const a).sub (hI.const_mul a)) hneg,
      integral_sub (f := fun _ => a) (g := fun field => a*I field) (integrable_const a) (hI.const_mul a),integral_const,
      integral_const_mul,hIeq] at hm
    simp only [probReal_univ,smul_eq_mul,one_mul] at hm
    linarith
  have hPreal : P.real A ≤ p := by
    have ht := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hprob
    simpa [P,A,M,μ,measureReal_def,ENNReal.toReal_ofReal hp] using ht
  have hlow' : a*(1-p)-(Real.log N+1) ≤ ∫ field, M field ∂P := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hPreal)]
  have hspeed := integral_fullCapacityEndpoint_div_le_speed hN L hb hne hfirst hL1 hH
  have heq : (fun field => selectedPopulationEndpointTrajectoryWithParameter N
      ((fun _ => 0),field) H)=M := by
    funext field
    exact (firstNSelectedEndpointMinimum_eq_endpointWithParameter_zero N N H field).symm
  rw [heq] at hspeed
  exact (div_le_div_of_nonneg_right hlow' (Nat.cast_nonneg H)).trans hspeed

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
