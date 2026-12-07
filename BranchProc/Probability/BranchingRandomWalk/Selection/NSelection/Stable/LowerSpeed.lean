/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Endpoint
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.InitialPopulation.Speed.EndpointBound
public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Spine
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Scales

/-!
# One side of the stable selected-speed asymptotic

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_speeds_with_lower_rawClock_rate`:
  derives the actual fixed-N a.s./L1 endpoint speeds, and a constant K>0
  such that for every c<K, eventually c≤κ_X(log N)v_N for left selection.
  The exact identity K=-b C 2^α is included with both clock and escape
  certificates; K is not an unspecified positive lower bound.
  The right-selection mirror is the source speed upper bound.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2 Lemmas 4.4, 4.7 and §4.3 pp.16–17, with independent
slope and polynomial-time slacks. The original increment clock is retained;
the printed normalization audit and the opposite speed bound are separate.
Only the existing leftmost first moment is needed in this direction, rather
than the source's stronger (1.10). No finite spinal variance is assumed.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable
open BranchProc BranchProc.ProbabilityTheory BranchProc.Asymptotics
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

theorem exists_speeds_with_lower_rawClock_rate
    {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (L : StepLaw ι ℕ E) [IsProbabilityMeasure L.raw]
    (hb : HasBoundaryNormalization L.potential L.raw)
    (hne : L.raw nonemptySupport=1) (hfirst : HasLeftmostFirstMoment L)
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
      ∀ c : ℝ, c < K → ∀ᶠ N : ℕ in atTop,
        c ≤ stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw)
          (Real.log (N : ℝ))*speed N := by
  classical
  let : MeasurableSpace ι := ⊤
  let := tiltedPotentialLaw_isProbability L.potential L.raw hb
  let μ := L.sortedPotentialImage
  have hμb := L.sortedPotentialImage_hasBoundaryNormalization hb
  have hμne : μ nonemptySupport=1 := by
    rw [StepLaw.sortedPotentialImage_nonemptySupport,L.sorted_nonemptySupport,hne]
  have hν : tiltedPotentialLaw realPotential (-1) μ =
      tiltedPotentialLaw L.potential (-1) L.raw := L.tiltedPotentialLaw_sortedPotentialImage (-1)
  have hDOAμ : letI := tiltedPotentialLaw_isProbability realPotential μ hμb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw realPotential (-1) μ) limit B (fun _ => 0) := by
    simpa only [hν] using hDOA
  have htail_eq (R : ℝ) :
      (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
        (if R < relativeSpinalWeight realPotential (ξ,i) then 1 else 0) ∂μ) =
      ∫⁻ ξ, ∑' i, realizedPotentialWeight L.potential (-1) ξ i *
        (if R < relativeSpinalWeight L.potential (ξ,i) then 1 else 0) ∂L.raw :=
    L.relativeSpinalWeight_tail_integral_sortedPotentialImage R
  have htailμ : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
        (if R < relativeSpinalWeight realPotential (ξ,i) then 1 else 0) ∂μ).toReal)
      atTop (𝓝 0) := by
    simpa only [hν,htail_eq] using htail
  obtain ⟨K,hK,hCertificate,hpoly⟩ := BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_polynomial_selected_endpoint_bound
    realPotential μ hμb hDOAμ hStable hcdf htailμ horder
  have hexists (N : ℕ) : ∃ v : ℝ, ∀ _ : 0 < N, letI := horder N
      ∀ initial : Fin N → ℝ, (∀ᵐ field ∂finiteRootStepFieldLaw μ N, HasAsymptoticSpeed (𝕜 := ℝ)
        (selectedPopulationEndpointTrajectoryWithParameter N (initial,field)) v) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun field => (n : ℝ)⁻¹*
        selectedPopulationEndpointTrajectoryWithParameter N (initial,field) n-v) 1
        (finiteRootStepFieldLaw μ N)) atTop (𝓝 0) := by
    let _ := horder N
    by_cases hN : 0 < N
    · obtain ⟨v,hv⟩ := selectedPopulationEndpointTrajectory_ae_hasAsymptoticSpeed_and_L1_of_stepLaw
        hN L hb hne hfirst
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h => False.elim (hN h)⟩
  choose speed hspeed using hexists
  refine ⟨K,hK,?_,speed,hspeed,?_⟩
  · simpa only [hν] using hCertificate
  intro c hc
  let d := min (1/4) ((K-c)/(4*K))
  have hd : 0 < d := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hdhalf : d < 1/2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hA : c < (1-2*d)*K := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ)<4*K)).mp
      (min_le_right (1/4) ((K-c)/(4*K)))
    change d*(4*K)≤K-c at h
    nlinarith
  obtain ⟨η,hη,hprob⟩ := hpoly d hd hdhalf
  let κ := fun N : ℕ => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw) (Real.log (N : ℝ))
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
    (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable)
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos
      hStable.alpha_le_two hslow).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨C,hC,hκbound⟩ := StableScaleTime.exists_eventually_le_square
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) hκ
  have herror := BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.tendsto_clock_log_div_polynomial_floor hκ hC hη hκbound
  have hpzero : Tendsto (fun N : ℕ => 2*(N : ℝ)^(-η)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop).const_mul 2
  have hlimit : Tendsto (fun N : ℕ => (1-2*d)*K*(1-2*(N : ℝ)^(-η))-
      κ N*(Real.log (N : ℝ)+1)/⌊(N : ℝ)^η⌋₊) atTop (𝓝 ((1-2*d)*K)) := by
    simpa using (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hpzero).const_mul ((1-2*d)*K)).sub herror
  have hnpos := Asymptotics.eventually_floorBlockLength_pos
    ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hprob,hκ.eventually_gt_atTop 0,hnpos,eventually_gt_atTop (0 : ℕ),
    hlimit.eventually (Ioi_mem_nhds hA)] with N hpr hk hn hN htarget
  let _ := horder N
  let n := ⌊(N : ℝ)^η⌋₊
  let a := (1-2*d)*K/κ N*n
  change 0 < n at hn
  have ha : 0 ≤ a := by
    have had : 0 ≤ 1-2*d := by linarith
    dsimp [a]
    positivity
  have hp : 0 ≤ 2*(N : ℝ)^(-η) := by positivity
  have hminprob : finiteRootStepFieldLaw μ N
      {field | firstNSelectedEndpointMinimum N N n field ≤ a} ≤
      ENNReal.ofReal (2*(N : ℝ)^(-η)) := by
    have he : ∀ᵐ field ∂finiteRootStepFieldLaw μ N,
        (firstNSelectedEndpointMinimum N N n field ≤ a) ↔
          ∃ p ∈ RootIndexed.selectedPopulationTotalized N Finset.univ
            (fun _ : Fin N => (0 : ℝ)) realPotential id n field,
            pathPotential realPotential (field p.1) p.2 ≤ a := by
      filter_upwards [firstNSelectedEndpointMinimum_le_iff_endpointBelow_ae
        N N n hN hN μ hμb hμne a] with field hf
      have hpos (p : RootIndexed.TreeNode (Fin N) ℕ) :
          pathPotential realPotential (field p.1) p.2 =
            RootIndexed.position (fun _ : Fin N => (0 : ℝ)) id field p.1 p.2 := by
        simp [Spine.pathPotential,RootIndexed.position,RootIndexed.displace,displaceWith,realPotential]
      rw [← hf]
      constructor
      · rintro ⟨p,hp,hv⟩
        refine ⟨p,by simpa [firstNSelectedPopulation,realPotential] using hp,?_⟩
        rw [hpos p]
        exact hv
      · rintro ⟨p,hp,hv⟩
        refine ⟨p,by simpa [firstNSelectedPopulation,realPotential] using hp,?_⟩
        rw [← hpos p]
        exact hv
    have hsets : {field | firstNSelectedEndpointMinimum N N n field ≤ a} =ᵐ[finiteRootStepFieldLaw μ N]
        {field | ∃ p ∈ RootIndexed.selectedPopulationTotalized N Finset.univ
          (fun _ : Fin N => (0 : ℝ)) realPotential id n field,
          pathPotential realPotential (field p.1) p.2 ≤ a} := by
      filter_upwards [he] with field hf
      exact hf
    rw [measure_congr hsets]
    simpa only [hν,κ,n,a] using hpr
  have hs := speed_ge_of_endpoint_probability hN hn L hb hne hfirst
    ha hp (hspeed N hN (fun _ => 0)).2 hminprob
  have hscaled := mul_le_mul_of_nonneg_left hs hk.le
  have hnR : (n : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have heq : κ N*((a*(1-2*(N : ℝ)^(-η))-(Real.log (N : ℝ)+1))/n) =
      (1-2*d)*K*(1-2*(N : ℝ)^(-η))-κ N*(Real.log (N : ℝ)+1)/n := by
    dsimp [a]
    field_simp
  rw [heq] at hscaled
  exact le_trans htarget.le hscaled


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable
