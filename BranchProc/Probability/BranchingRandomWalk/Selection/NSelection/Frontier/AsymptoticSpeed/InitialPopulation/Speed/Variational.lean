/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.InitialPopulation.Speed.Transport
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.PositiveMoment.FirstMoment

/-!
# Variational formula for the minimum-selected speed

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.speed_eq_sSup_normalizedEndpointMean`:
  under nonempty normalized offspring and the one-sided leftmost first moment,
  the L¹ endpoint speed satisfies v = sup_{n≥1} E[Mₙ]/n for N roots at zero.
  The finite-block inequality is reused; L¹ convergence gives equality.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.4 (4.5), pp.14–15: reflection turns the
maximum-endpoint infimum for right selection into this minimum-endpoint
supremum for left selection. It requires no
stable-attraction or reproductive-tail hypothesis and does not assert the
separate common speed of all ranks in the same selected population.
-/

@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal

/-- The left-selection minimum supremum, equivalently the right-selection
maximum infimum in Mallein v2 Lemma 4.4 (4.5), under the one-sided first moment.
The L¹ speed exists by the existing fixed-N theorem. -/
theorem speed_eq_sSup_normalizedEndpointMean
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    {N : ℕ} (hN : 0 < N) (L : StepLaw ι ℕ X)
    [IsProbabilityMeasure L.raw]
    (hboundary : HasBoundaryNormalization L.potential L.raw)
    (hnonempty : L.raw nonemptySupport = 1)
    (hfirst : HasLeftmostFirstMoment L)
    [LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)]
    [MeasurableSpace (RootIndexed.TreeNode (Fin N) ℕ)]
    [Countable (RootIndexed.TreeNode (Fin N) ℕ)]
    [MeasurableSingletonClass (RootIndexed.TreeNode (Fin N) ℕ)]
    [MeasurableSingletonClass (Fin N × RootIndexed.TreeNode (Fin N) ℕ)]
    [MeasurableSingletonClass (Fin N → Fin N × RootIndexed.TreeNode (Fin N) ℕ)]
    {speed : ℝ}
    (hL1 : Tendsto (fun n : ℕ => eLpNorm (fun field =>
      (n : ℝ)⁻¹ * selectedPopulationEndpointTrajectoryWithParameter N
        ((fun _ => 0), field) n - speed) 1
      (finiteRootStepFieldLaw L.sortedPotentialImage N)) atTop (𝓝 0)) :
    speed = sSup (Set.range fun n : ℕ =>
      (∫ field, selectedPopulationEndpointTrajectoryWithParameter N
        ((fun _ => 0),field) (n+1)
        ∂finiteRootStepFieldLaw L.sortedPotentialImage N)/(n+1 : ℕ)) := by
  let P := finiteRootStepFieldLaw L.sortedPotentialImage N
  let F (n : ℕ) (field : RootIndexed.StepField (Fin N) ℕ ℝ) :=
    selectedPopulationEndpointTrajectoryWithParameter N ((fun _ => 0),field) n
  have hF (n : ℕ) : Integrable (F n) P := by
    have heq : F n = firstNSelectedEndpointMinimum N N n := by
      funext field
      exact (firstNSelectedEndpointMinimum_eq_endpointWithParameter_zero N N n field).symm
    rw [heq]
    exact finiteRootStepFieldLaw_integrable_firstNSelectedEndpointMinimum N N n hN hN
      L hboundary hnonempty hfirst
  have hmean : Tendsto (fun n : ℕ => (∫ field, F n field ∂P)/(n : ℝ))
      atTop (𝓝 speed) := by
    have h := tendsto_integral_of_L1' (μ := P) (fun _ => speed)
      (Eventually.of_forall fun n => (hF n).const_mul ((n : ℝ)⁻¹)) hL1
    simpa only [integral_const_mul,integral_const,probReal_univ,one_smul,
      div_eq_inv_mul] using h
  let u (n : ℕ) := (∫ field, F (n+1) field ∂P)/(n+1 : ℕ)
  have hbound (n : ℕ) : u n ≤ speed :=
    integral_fullCapacityEndpoint_div_le_speed hN L hboundary hnonempty hfirst
      hL1 (Nat.succ_pos n)
  change speed = sSup (Set.range u)
  symm
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.range_nonempty u)
  · rintro _ ⟨n,rfl⟩
    exact hbound n
  · intro a ha
    have hu : Tendsto u atTop (𝓝 speed) := hmean.comp (tendsto_add_atTop_nat 1)
    obtain ⟨n,hn⟩ := (hu.eventually (Ioi_mem_nhds ha)).exists
    exact ⟨u n,Set.mem_range_self n,hn⟩

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
