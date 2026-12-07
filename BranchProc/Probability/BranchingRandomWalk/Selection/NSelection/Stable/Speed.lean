/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.LowerSpeed
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.UpperSpeed
import BranchProc.Probability.Process.Stable.PathLaw.SelfSimilarity

/-!
# Stable selected speed under a one-sided first moment

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_speeds_with_rawClock_limit`:
  a StepLaw with arbitrary countable raw child slots, nonempty normalized
  supercritical offspring, E[(leftmost child)⁺]<∞, uncentered stable attraction
  and the weighted reproductive tail has actual fixed-N a.s. and L¹ endpoint
  speeds v_N for every deterministic full-capacity initial population.
  At the original increment clock κ_X(R)=R²/E[X²;|X|≤R],
  κ_X(log N)v_N→K and κ_X(log N)(−v_N)→−K, where K>0 is derived as
  −b C 2^α from the same stable clock and path escape law, for 0<α≤2.

B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Theorem 1.1 and §4, pp.2–3,12–19. This strengthens its extremal-child
square-moment hypothesis to a one-sided first moment for the same model,
and states the increment-clock normalization. It does not identify that
clock with the printed limiting-law clock without proof. The L¹ assertion
is n→∞ for fixed N, not a joint N/time limit or a uniform path theorem.
The independent original proof is retained in Research.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable
open BranchProc BranchProc.ProbabilityTheory BranchProc.Asymptotics
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false
private theorem coefficient_unique {ν limit : Measure ℝ} [IsProbabilityMeasure limit]
    {α : ℝ} {B : ℕ → ℝ} {K J : ℝ}
    (hK : ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => stableScaleTime α ν (B n)/(n : ℝ)) atTop (𝓝 b) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧ K=-b*C*2^α)
    (hJ : ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => stableScaleTime α ν (B n)/(n : ℝ)) atTop (𝓝 b) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧ J=-b*C*2^α) :
    K=J := by
  obtain ⟨b,hb,hclock,P,hP,C,hC,rfl⟩ := hK
  obtain ⟨d,hd,hclock',Q,hQ,D,hD,rfl⟩ := hJ
  have hbd : b=d := tendsto_nhds_unique hclock hclock'
  have hpq : (P : Measure (CadlagPath unitInterval ℝ))=(Q : Measure (CadlagPath unitInterval ℝ)) := hP.unitInterval_measure_eq hQ
  have hD' : HasStableProcessEscapeRate α limit (P : Measure _) D := by
    simpa only [hpq] using hD
  have hcd : C=D := tendsto_nhds_unique hC.2.2.2.2 hD'.2.2.2.2
  rw [hbd,hcd]

theorem exists_speeds_with_rawClock_limit
    {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (L : StepLaw ι ℕ E) [IsProbabilityMeasure L.raw]
    (hb : HasBoundaryNormalization L.potential L.raw)
    (hne : L.raw nonemptySupport=1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂L.raw)
    (hfirst : HasLeftmostFirstMoment L)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability L.potential L.raw hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw L.potential (-1) L.raw) limit B (fun _ => 0))
    (hStable : IsAlphaStable α limit) (hcdf : 0 < cdf limit 0 ∧ cdf limit 0 < 1)
    (htail : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight L.potential (-1) ξ i *
        (if R < relativeSpinalWeight L.potential (ξ,i) then 1 else 0) ∂L.raw).toReal) atTop (𝓝 0))

    (horder : ∀ N, LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)) :
    ∃ K : ℝ, 0 < K ∧ (∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw) (B n)/(n : ℝ)) atTop (𝓝 b) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧ K = -b*C*2^α) ∧ ∃ speed : ℕ → ℝ,
      (∀ N, 0 < N → letI := horder N
        ∀ initial : Fin N → ℝ, (∀ᵐ field ∂finiteRootStepFieldLaw L.sortedPotentialImage N,
          HasAsymptoticSpeed (𝕜 := ℝ)
            (selectedPopulationEndpointTrajectoryWithParameter N (initial,field)) (speed N)) ∧
        Tendsto (fun n : ℕ => eLpNorm (fun field => (n : ℝ)⁻¹*
          selectedPopulationEndpointTrajectoryWithParameter N (initial,field) n-speed N) 1
          (finiteRootStepFieldLaw L.sortedPotentialImage N)) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw)
        (Real.log (N : ℝ))*speed N) atTop (𝓝 K) ∧
      Tendsto (fun N : ℕ => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw)
        (Real.log (N : ℝ))*(-speed N)) atTop (𝓝 (-K)) := by
  classical
  let : MeasurableSpace ι := ⊤
  let _ := tiltedPotentialLaw_isProbability L.potential L.raw hb
  let μ := L.sortedPotentialImage
  have hμb := L.sortedPotentialImage_hasBoundaryNormalization hb
  have hμne : μ nonemptySupport=1 := by
    rw [StepLaw.sortedPotentialImage_nonemptySupport,L.sorted_nonemptySupport,hne]
  have hμo : μ (orderedBySteps realPotential)=1 := by
    rw [StepLaw.sortedPotentialImage_orderedBy]
    exact measure_univ
  have hμsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ := by
    rw [L.lintegral_childCount_sortedPotentialImage]
    exact hsuper
  have hμZ : Integrable (fun ξ : Step ℕ ℝ => max (value' ξ 0) 0) μ := by
    have hμF : Integrable (fun ξ : Step ℕ ℝ => value' ξ 0) μ :=
      (integrable_norm_iff (value'_measurable 0).aestronglyMeasurable).mp (by
        simpa only [Real.norm_eq_abs] using L.integrable_sortedPotentialImage_firstSlot_abs hb hfirst)
    exact hμF.sup (integrable_const 0)
  have hν : tiltedPotentialLaw realPotential (-1) μ =
      tiltedPotentialLaw L.potential (-1) L.raw := L.tiltedPotentialLaw_sortedPotentialImage (-1)
  have hDOAμ : letI := tiltedPotentialLaw_isProbability realPotential μ hμb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw realPotential (-1) μ) limit B (fun _ => 0) := by
    simpa only [hν] using hDOA
  have htailμ : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
        (if R < relativeSpinalWeight realPotential (ξ,i) then 1 else 0) ∂μ).toReal)
      atTop (𝓝 0) := by
    simpa only [μ,hν,L.relativeSpinalWeight_tail_integral_sortedPotentialImage] using htail
  obtain ⟨K,hK,hcert,speed,hspeed,hlo⟩ := exists_speeds_with_lower_rawClock_rate
    L hb hne hfirst hDOA hStable hcdf htail horder
  obtain ⟨J,hJ,hcert',speed',hspeed',hhi⟩ := exists_speeds_with_upper_rawClock_rate
    μ hμb hμne hμo hμsuper hμZ hDOAμ hStable hcdf htailμ horder
  have hJK : K=J := coefficient_unique hcert (by simpa only [hν] using hcert')
  subst J
  have hspeedEq (N : ℕ) (hN : 0 < N) : speed N=speed' N := by
    let _ := horder N
    let _ : IsProbabilityMeasure (finiteRootStepFieldLaw μ N) := inferInstance
    obtain ⟨field,ha,hb⟩ := (((hspeed N hN (fun _ => 0)).1).and
      (hspeed' N hN (fun _ => 0))).exists
    exact tendsto_nhds_unique ha hb
  have hlim : Tendsto (fun N : ℕ => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw)
      (Real.log (N : ℝ))*speed N) atTop (𝓝 K) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have hm : a < (a+K)/2 := by linarith
      have hmK : (a+K)/2<K := by linarith
      filter_upwards [hlo ((a+K)/2) hmK] with N hn
      exact hm.trans_le hn
    · intro a ha
      filter_upwards [hhi a ha,eventually_gt_atTop (0 : ℕ)] with N hn hN
      rw [← hspeedEq N hN] at hn
      simpa only [hν] using hn
  refine ⟨K,hK,hcert,speed,hspeed,hlim,?_⟩
  simpa only [mul_neg] using hlim.neg

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable
