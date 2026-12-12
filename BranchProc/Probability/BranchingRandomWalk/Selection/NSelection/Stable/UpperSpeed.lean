module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Crossing
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Failure
public import BranchProc.Probability.Process.Stable.PathLaw.SelfSimilarity
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.Speed
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.FailureCost
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Kingman.Limit
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.InitialPopulation.Speed.Transport
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.RestartCost
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Critical
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
/-!
# Upper stable speed bound from a one-sided first moment

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_speeds_with_upper_rawClock_rate`:
  ordered nonempty normalized supercritical offspring, stable attraction
  (0<α≤2), the weighted relative-family tail, and E[(Ξ_0)⁺]<∞ give actual
  fixed-N endpoint speeds v_N with limsup κ_X(log N)v_N≤K. The derived
  constant K=−b C 2^α includes the clock and stable escape-law certificates.

The original-clock, minimum-selection counterpart of the lower-speed proof
in B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, §4.4, pp.18–19. The same stopped process is used;
the bounded-subfamily first-moment failure budget replaces the source
extremal-child square moment. The arbitrary-positive-deadline crossing
bound is applied at deadline multiplier one, with the same floor horizon
and first-moment cost. The separately audited printed clock is not assumed.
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
theorem exists_speeds_with_upper_rawClock_rate
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hne : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hZ : Integrable (fun ξ : Step ℕ ℝ => max (value' ξ 0) 0) μ)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability realPotential μ hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw realPotential (-1) μ) limit B (fun _ => 0))
    (hStable : IsAlphaStable α limit) (hcdf : 0 < cdf limit 0 ∧ cdf limit 0 < 1)
    (htail : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
        (if R < relativeSpinalWeight realPotential (ξ,i) then 1 else 0) ∂μ).toReal)
      atTop (𝓝 0))
    (horder : ∀ N, LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)) :
    ∃ K : ℝ, 0 < K ∧ (∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ)
        (B n)/(n : ℝ)) atTop (𝓝 b) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧ K = -b*C*2^α) ∧
      ∃ speed : ℕ → ℝ,
        (∀ N, 0 < N → letI := horder N
          ∀ initial : Fin N → ℝ, ∀ᵐ field ∂finiteRootStepFieldLaw μ N,
            HasAsymptoticSpeed (𝕜 := ℝ)
              (selectedPopulationEndpointTrajectoryWithParameter N (initial,field)) (speed N)) ∧
        ∀ c : ℝ, K < c → ∀ᶠ N : ℕ in atTop,
          stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ)
            (Real.log (N : ℝ))*speed N < c := by
  classical
  let _ := tiltedPotentialLaw_isProbability realPotential μ hb
  obtain ⟨K,hK,hcert,hprob⟩ := exists_stretchedExponential_noCrossing_bound_any_deadline
    μ hb hDOA hStable hcdf htail horder
  have hfinite : ∀ᵐ ξ ∂μ, totalChildWeight ξ ≠ ∞ := by
    simpa [totalPotentialWeight_real_neg_one] using hb.ae_totalPotentialWeight_ne_top realPotential μ
  have hfirst : ∀ᵐ ξ ∂μ, survive ξ 0 := by
    have hord : ∀ᵐ ξ ∂μ, ξ ∈ orderedBySteps realPotential :=
      (ae_mem_iff_measure_eq (orderedBySteps_measurable (ι := ℕ) realPotential).nullMeasurableSet).2
        (by simpa using ho)
    have hnonempty : ∀ᵐ ξ ∂μ, ξ ∈ nonemptySupport :=
      (ae_mem_iff_measure_eq nonemptySupport_measurable.nullMeasurableSet).2 (by simpa using hne)
    filter_upwards [hord,hnonempty] with ξ hξ hnξ
    obtain ⟨j,hj⟩ := hnξ
    exact (survive_map_iff realPotential ξ 0).mp
      (orderedSteps_survive_of_le (ξ.map realPotential) hξ (Nat.zero_le j)
        ((survive_map_iff realPotential ξ j).mpr hj))
  have hnegative : Integrable (fun ξ : Step ℕ ℝ => max (-value' ξ 0) 0) μ := by
    simpa [Step.potentialValue',Step.potentialAt?,realPotential,value'_eq_getD,Step.map] using
      hb.integrable_negativePotentialValue realPotential μ 0
  have hvalue : Integrable (fun ξ : Step ℕ ℝ => value' ξ 0) μ := by
    apply (hZ.sub hnegative).congr
    filter_upwards [] with ξ
    change max (value' ξ 0) 0-max (-value' ξ 0) 0 = value' ξ 0
    by_cases h : 0 ≤ value' ξ 0
    · rw [max_eq_left h,max_eq_right (by linarith)]; ring
    · have hh : value' ξ 0 ≤ 0 := le_of_not_ge h
      rw [max_eq_right hh,max_eq_left (by linarith)]; ring
  have hslot := hvalue.abs
  obtain ⟨M,γ,hγ,hcost⟩ := Stopped.exists_eventually_event_integral_mark_pos_le_exp
    μ hfinite hfirst hZ hsuper
  have hex (N : ℕ) : ∃ v : ℝ, ∀ hN : 0 < N,
      ∀ᵐ rows ∂generationEnvironmentLaw μ N,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Stopped.run n rows ⟨0,hN⟩)
          atTop (𝓝 v) := by
    by_cases hN : 0 < N
    · obtain ⟨w,hw,_⟩ := repairedInfiniteSelection_tendsto_constant_L1_of_leftmostMoment
        hN μ hb hne ho hslot
      refine ⟨-w,fun _ => ?_⟩
      filter_upwards [hw] with rows hr
      simpa only [repairedInfiniteSelectionSubadditiveArray,Stopped.run,
        Nat.zero_add,mul_neg,neg_neg] using hr.neg
    · exact ⟨0,fun h => False.elim (hN h)⟩
  choose speed hspeed using hex
  refine ⟨K,hK,hcert,speed,?_,?_⟩
  · intro N hN
    let _ := horder N
    intro initial
    let rows := fun field t => selectedRootBatch (selectedPopulationRankRoots N initial) t field
    have hlaw := selectedPopulationRankBatch_hasLaw_generationEnvironment N initial μ
    have hr : ∀ᵐ field ∂finiteRootStepFieldLaw μ N,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Stopped.run n (rows field) ⟨0,hN⟩)
          atTop (𝓝 (speed N)) :=
      ae_of_ae_map hlaw.aemeasurable (hlaw.map_eq.symm ▸ hspeed N hN)
    have hg : ∀ᵐ field ∂finiteRootStepFieldLaw μ N,
        ∀ t, IsGoodInfiniteOffspringBatch (rows field t) :=
      ae_of_ae_map hlaw.aemeasurable
        (hlaw.map_eq.symm ▸ generationEnvironmentLaw_ae_allGood μ (by
      simpa [totalPotentialWeight_real_neg_one] using
        hb.ae_totalPotentialWeight_ne_top realPotential μ) hne N)
    filter_upwards [hr,hg] with field hr hg
    have horigin : HasAsymptoticSpeed (𝕜 := ℝ)
        (fun n => infiniteOffspringRun (rows field) hg (fun _ => 0) n ⟨0,hN⟩)
        (speed N) := by
      change Tendsto _ atTop (𝓝 (speed N))
      simpa only [Stopped.run_eq_infiniteOffspringRun (rows field) hg,smul_eq_mul] using hr
    have hpos := selectedPopulationRankPosition_hasAsymptoticSpeed_of_originRun
      hN initial field hg (speed N) horigin
    have hcards := selectedPopulationTotalized_card_eq_of_rankedBatches_good N initial field hg
    apply hpos.congr'
    filter_upwards [] with n
    change (n : ℝ)⁻¹ * selectedPopulationRankPosition N n initial field ⟨0,hN⟩ =
      (n : ℝ)⁻¹ * selectedPopulationEndpointWithParameter N N n (initial,field)
    rw [selectedPopulationEndpointWithParameter_eq_rankZero N n hN initial field (hcards n)]
  · intro c hc
    let ε := (c-K)/(4*K)
    have hε : 0 < ε := div_pos (sub_pos.mpr hc) (by positivity)
    have hgap : (1+2*ε)*K < c := by dsimp [ε]; field_simp; nlinarith
    let lam : ℝ := 1
    have hlam : 0 < lam := zero_lt_one
    obtain ⟨δ,hδ,hpr⟩ := hprob ((1+2*ε)*K) (by nlinarith) lam hlam
    let κ := fun N : ℕ => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ)
      (Real.log (N : ℝ))
    let H := fun N : ℕ => ⌊lam*(Real.log (N : ℝ)*κ N)⌋₊
    let I := ∫ ξ, max (value' ξ 0) 0 ∂μ
    have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
      (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable)
    have hκ : Tendsto κ atTop atTop :=
      (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos
        hStable.alpha_le_two hslow).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨C,hC,hκbound⟩ := StableScaleTime.exists_eventually_le_square
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) hκ
    have herror := BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.tendsto_clock_restart_firstMoment_error hκ hC hlam hδ hγ (M := (M : ℝ)) (I := I) hκbound
    have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hHpos : ∀ᶠ N in atTop, 0 < H N :=
      Asymptotics.eventually_floorBlockLength_pos
        ((hL.atTop_mul_atTop₀ hκ).const_mul_atTop hlam)
    filter_upwards [hpr,hκ.eventually_gt_atTop 0,hHpos,
      eventually_gt_atTop (0 : ℕ),hcost,herror.eventually (Iio_mem_nhds (by linarith : (0 : ℝ)<c-(1+2*ε)*K))]
      with N hp hk hH hN hcN he
    let _ := horder N
    let slope := (1+2*ε)*(K/κ N)
    have hmean := mean_mark_div_mean_duration_le_slope_add_failure_cost hN μ hfinite hne ho hslot (H N) hH slope
      (by dsimp [slope]; positivity)
    have hbudget := hcN hN (H N) slope (BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Failure.failure hN (H N) slope)
    have hmean' := hmean.trans (add_le_add le_rfl hbudget)
    have hv := Stopped.speed_le_cycle_mean hN μ hfinite hne ho hslot (H N) hH slope
      (speed N) ⟨0,hN⟩ (hspeed N hN)
    have hp' : (generationEnvironmentLaw μ N).real (BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Failure.failure hN (H N) slope) ≤
        Real.exp (-(N : ℝ)^δ) := by
      rw [measureReal_def,BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Failure.measure_failure_eq_noCrossing hN μ hb hne]
      have hp := by simpa only [mul_div_assoc] using hp
      exact (ENNReal.toReal_mono (by simp) hp).trans_eq (ENNReal.toReal_ofReal (Real.exp_nonneg _))
    have hbnd := mul_le_mul_of_nonneg_left (hv.trans hmean') hk.le
    have herr : κ N*((H N : ℝ)*M*(generationEnvironmentLaw μ N).real
        (BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Failure.failure hN (H N) slope)+(H N : ℝ)*N*I*Real.exp (-γ*N)) ≤
        κ N*((H N : ℝ)*M*Real.exp (-(N : ℝ)^δ)+(H N : ℝ)*N*I*Real.exp (-γ*N)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hp' (by positivity)) le_rfl) hk.le
    have hprincipal : κ N*slope = (1+2*ε)*K := by dsimp [slope]; field_simp
    change κ N*speed N < c
    dsimp only [I] at herr he
    rw [mul_add,hprincipal] at hbnd
    linarith


end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable
