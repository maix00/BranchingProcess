/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.StableClock
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Absorbed
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Capacity
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Deadline
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Restarted.Threshold
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Admissible.Real
import BranchProc.Probability.BranchingRandomWalk.Coupling.Field.Ranked.Basic

import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.CountConcentration
import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.Marked.Corridor
import BranchProc.Probability.BranchingRandomWalk.Spine.Tube.Corridor.MarkedRate
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Critical

/-!
# Actual selected trajectories and the absorbed population

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.noCrossing`: at each
  generation through H, some actual selected particle is at or above c*j.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.measurableSet_noCrossing`.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_stretchedExponential_noCrossing_bound`:
  the resulting exp(-N^δ) bound on the raw stable clock, for every sufficiently
  large fixed deadline multiplier and all stable indices in the source assumptions.
* `exists_stretchedExponential_noCrossing_bound_any_deadline`: the bound for every positive
  deadline multiplier, using the total marked path count from all independent roots.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.8 p.18, reflected to left selection. The
existing installed trajectory has the original path law. At first overflow,
its whole selected slice lies strictly below the line, including ties.

The short-deadline argument does not require a single root to produce more
than N descendants. It combines the marked corridor first moment on a
balanced shorter clock with a coarse second-moment upper bound, then applies
an exponential lower-tail bound to the sum of counts over all N roots.
The shorter horizon fits inside every prescribed positive deadline.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.ENNReal _root_.Topology
set_option backward.isDefEq.respectTransparency false

variable (N : ℕ) [LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)]

local instance : DecidableEq (RootIndexed.TreeNode (Fin N) ℕ) :=
  LinearOrder.toDecidableEq

def noCrossing (H : ℕ) (c : ℝ) : Set (FiniteRootStepField N ℕ ℝ) :=
  {field | ∀ j ≤ H, ∃ q ∈ RootIndexed.selectedPopulationTotalized
    N Finset.univ (fun _ => 0) id id j field,
    c*j ≤ RootIndexed.position (fun _ => 0) id field q.1 q.2}

theorem measurableSet_noCrossing (H : ℕ) (c : ℝ) :
    MeasurableSet (noCrossing N H c) := by
  let ℱ := RootIndexed.stepFiltration (Root := Fin N) (α := ℕ) (X := ℝ)
  simp only [noCrossing,Set.ofPred_forall,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun q => ?_
  have hS := (RootIndexed.selectedPopulationTotalized_adapted N Finset.univ
    (fun _ => 0) id measurable_id id measurable_id j).mono (ℱ.le j) le_rfl
  have hp := (RootIndexed.position_measurable (fun _ : Fin N => 0) id
    measurable_id q.1 q.2).mono (ℱ.le q.2.length) le_rfl
  exact (measurableSet_setOfPred.mpr ((measurable_finset_mem q).comp hS)).inter (measurableSet_le measurable_const hp)

set_option maxHeartbeats 1000000 in
private lemma measure_noCrossing_le (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hweight : ∀ᵐ ξ ∂μ, totalPotentialWeight realPotential (-1) ξ ≠ ∞)
    (H : ℕ) (c : ℝ) :
    finiteRootStepFieldLaw μ N (noCrossing N H c) ≤
      finiteRootStepFieldLaw μ N {field |
        (BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Absorbed.population realPotential N c H field).encard ≤ N} := by
  let P := BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Absorbed.population realPotential N c
  let hf := BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Absorbed.population_finiteSlices realPotential N c
  let left := RootIndexed.StepField.left (Root := Fin N) (α := ℕ) (X := ℝ)
  let lift := P.pullback left
    (fun k => RootIndexed.StepField.reindex_filtration_measurable (X := ℝ) Sum.inl k) rfl
  let lf := hf.pullback left
    (fun k => RootIndexed.StepField.reindex_filtration_measurable (X := ℝ) Sum.inl k) rfl
  let pop := lf.toFinset
  have hpopset (n field) : (↑(pop n field) : Set _) = P n (left field) :=
    lf.coe_toFinset n field
  let τ := finsetPopulationOverflowTime pop N
  let V := RootIndexed.restartedRealPositionTrajectoryField N Finset.univ (fun _ => 0) id pop
  let Q := finiteRootStepFieldLaw μ N
  let Q₂ := RootIndexed.stepFieldLaw (Root := Fin N ⊕ Fin N) μ
  have hzero (field) : pop 0 field = RootIndexed.initialPopulation (α := ℕ)
      (Finset.univ : Finset (Fin N)) := by
    apply Finset.coe_injective
    simp only [pop,RootIndexed.CausalPopulation.FiniteSlices.coe_toFinset]
    exact BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Absorbed.population_zero realPotential N c (left field)
  have hi : ∀ field, Cloud.SliceDominatingMap id
      (Combinatorics.Branching.Selection.Coupling.populationCloud id
        (RootIndexed.BranchingWalk.ofStepField (fun _ : Fin N => (0 : ℝ)) (left field))
        (pop 0 field))
      (Combinatorics.Branching.Selection.Coupling.populationCloud id
        (RootIndexed.BranchingWalk.ofStepField (fun _ : Fin N => (0 : ℝ))
          (RootIndexed.StepField.right field))
        (RootIndexed.restartedRealPositionNSelectedBRWPopulation N Finset.univ
          (fun _ => 0) id pop 0 field)) () := by
    intro field
    rw [hzero]
    simpa [RootIndexed.restartedRealPositionNSelectedBRWPopulation,
      RootIndexed.restartedRealPositionNSelectedBRWField,
      RootIndexed.restartedRealPositionSelectedBRWPopulationWithCapacity,
      RootIndexed.selectedPopulationTotalizedWithCapacity] using
      (BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling.RootIndexed.initialPopulationSliceDominatingMap_of_subset
        id id (fun _ : Fin N => (0 : ℝ)) (Finset.univ : Finset (Fin N))
        (Finset.univ : Finset (Fin N)) (fun _ h => h)
        (left field) (RootIndexed.StepField.right field))
  have hleft : ∀ᵐ ξ ∂μ, ξ.IsLeftLocallyFinite := hweight.mono fun ξ h =>
    ξ.isLeftLocallyFinite_of_totalPotentialWeight_ne_top (β := 1) zero_lt_one h
  have hadm := RootIndexed.selectedPopulationTotalized_admissible_ae_of_leftLocallyFinite
    μ hleft N (Finset.univ : Finset (Fin N)) (fun _ => 0)
  have ht := RootIndexed.restartedRealPosition_thresholdComparison_throughOverflow_ae
    μ N Finset.univ (fun _ => 0) hadm lift lf hi
  obtain ⟨hV,hVlaw⟩ := RootIndexed.restartedRealPositionTrajectoryField_measurable_law
    μ N Finset.univ (fun _ => 0) lift lf
  have hVL : Q₂.map V=Q := hVlaw
  have hinc : ∀ᵐ field ∂Q₂, V field ∈ noCrossing N H c →
      (P H (left field)).encard ≤ N := by
    filter_upwards [ht] with field ht
    intro havoid
    by_contra hn
    have hover : N < (pop H field).card := by
      have henc : (P H (left field)).encard = ((pop H field).card : ℕ∞) := by
        simpa only [Set.encard_coe_eq_coe_finsetCard] using
          (congrArg Set.encard (hpopset H field)).symm
      rw [henc] at hn
      exact_mod_cast lt_of_not_ge hn
    have hτH : τ field ≤ (H : WithTop ℕ) :=
      (finsetPopulationOverflowTime_le_iff pop N H field).mpr ⟨H,le_rfl,hover⟩
    obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top WithTop.coe_ne_top hτH)
    have hjH : j ≤ H := WithTop.coe_le_coe.mp (hj.le.trans hτH)
    have hjcard := card_gt_of_finsetPopulationOverflowTime_eq pop N j field hj.symm
    have hjpos : 0 < j := by
      by_contra hz
      have hz' : j=0 := by omega
      simp [hz',hzero,RootIndexed.initialPopulation] at hjcard
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos)
    simp only [Nat.succ_eq_add_one] at hjcard hjH
    have hfilter : ((pop (k+1) field).filter fun p =>
        RootIndexed.position (fun _ : Fin N => 0) id (left field) p.1 p.2 < c*(k+1)).card ≥ N := by
      have heq : (pop (k+1) field).filter (fun p =>
          RootIndexed.position (fun _ : Fin N => 0) id (left field) p.1 p.2 < c*(k+1)) =
          pop (k+1) field := by
        apply Finset.filter_eq_self.mpr
        intro p hp
        have hm := (lf.mem_toFinset (k+1) field p).mp hp
        simpa [realPotential] using
          BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Absorbed.position_lt_of_mem realPotential N c (left field) (by omega) hm
      rw [heq]
      omega
    have he := ht k (by simpa [τ,pop] using hj.le) (c*(k+1)) hfilter
    obtain ⟨q,hq,hbad⟩ := havoid (k+1) hjH
    exact (not_lt_of_ge hbad) (by simpa only [Nat.cast_add,Nat.cast_one] using he.2 q hq)
  have hcap : MeasurableSet {field | (P H field).encard ≤ N} := by
    have heq : {field | (P H field).encard ≤ N} =
        {field | (hf.toFinset H field).card ≤ N} := by
      ext field
      have hh : (P H field).encard = ((hf.toFinset H field).card : ℕ∞) := by
        simpa only [Set.encard_coe_eq_coe_finsetCard] using
          (congrArg Set.encard (hf.coe_toFinset H field)).symm
      change (P H field).encard ≤ (N : ℕ∞) ↔ _
      rw [hh]
      exact_mod_cast Iff.rfl
    rw [heq]
    exact measurableSet_le ((measurable_of_countable Finset.card).comp
      ((hf.measurable_toFinset H).mono ((RootIndexed.stepFiltration (Root := Fin N) (α := ℕ) (X := ℝ)).le H) le_rfl)) measurable_const
  have hmleft : Measurable left := measurable_pi_iff.mpr (fun r => measurable_pi_apply (Sum.inl r))
  have hleftlaw : Q₂.map left=Q := RootIndexed.stepFieldLaw_reindex μ Sum.inl Sum.inl_injective
  calc
    _ = Q₂ {field | V field ∈ noCrossing N H c} := by
      change Q (noCrossing N H c) = Q₂ (V ⁻¹' noCrossing N H c)
      rw [← hVL,Measure.map_apply hV (measurableSet_noCrossing N H c)]
    _ ≤ Q₂ {field | (P H (left field)).encard ≤ N} := measure_mono_ae hinc
    _ = _ := by
      change Q₂ (left ⁻¹' {field | (P H field).encard ≤ N}) =
        Q {field | (P H field).encard ≤ N}
      rw [← hleftlaw,Measure.map_apply hmleft hcap]

/-- Amplification on the actual selected trajectory, with an arbitrary later
horizon H. This is the finite-time source comparison before choosing scales. -/
private lemma exists_growth_failure_bound
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hweight : ∀ᵐ ξ ∂μ, totalPotentialWeight realPotential (-1) ξ ≠ ∞)
    (hne : μ nonemptySupport=1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (horder : ∀ N, LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)) :
    ∃ M : ℕ, ∃ γ p : ℝ, 0 < γ ∧ 0 < p ∧ ∀ᶠ N : ℕ in atTop,
      let _ := horder N
      let q := ⌊γ*Real.log (N : ℝ)⌋₊
      ∀ (m H : ℕ) (ν ε : ℝ), 0 < ν → 0 < ε →
        (M : ℝ)*q < ε*ν*m → m+q ≤ H →
        finiteRootStepFieldLaw μ N (noCrossing N H ((1+2*ε)*ν)) ≤
          ENNReal.ofReal (Real.exp (-(N : ℝ)*p*
            (offspringFieldLaw μ (Spine.hasPathHistoryIn realPotential m 0
              {path | ∀ j : Fin (m+1), path j ≤ (1+ε)*ν*j})).toReal)) := by
  obtain ⟨M,γ,p,hγ,hp,hbound⟩ :=
    BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.Absorbed.exists_capacity_failure_bound realPotential μ hweight hne hsuper
  refine ⟨M,γ,p,hγ,hp,?_⟩
  filter_upwards [hbound] with N hN
  let _ := horder N
  dsimp only
  intro m H ν ε hν hε hbudget htime
  have hsub : noCrossing N H ((1+2*ε)*ν) ⊆
      noCrossing N (m+⌊γ*Real.log (N : ℝ)⌋₊) ((1+2*ε)*ν) := by
    intro field hf j hj
    exact hf j (hj.trans htime)
  exact (measure_mono hsub).trans
    ((measure_noCrossing_le N μ hweight _ _).trans (hN m ν ε hν hε hbudget))

set_option maxHeartbeats 1000000 in
/-- The large-fixed-deadline version of Mallein's Lemma 4.8, at the
original increment clock. The literal arbitrary-lambda assertion is separate. -/
theorem exists_stretchedExponential_noCrossing_bound
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hne : μ nonemptySupport=1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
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
      ∀ ε : ℝ, 0 < ε → ∃ δ lambda0 : ℝ, 0 < δ ∧ 0 < lambda0 ∧
        ∀ lambda : ℝ, lambda0 < lambda → ∀ᶠ N : ℕ in atTop,
          letI := horder N
          let κ := stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ) (Real.log (N : ℝ))
          let H := ⌊lambda*(Real.log (N : ℝ)*κ)⌋₊
          finiteRootStepFieldLaw μ N (noCrossing N H ((1+2*ε)*(K/κ))) ≤
            ENNReal.ofReal (Real.exp (-(N : ℝ)^δ)) := by
  let _ := tiltedPotentialLaw_isProbability realPotential μ hb
  obtain ⟨b,hbpos,hclock,P,hP,C,hEscape,hBound⟩ :=
    BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.exists_eventually_capacityClock_survival_bounds
      realPotential μ hb hDOA hStable hcdf htail
  let K := -b*C*2^α
  have hK : 0 < K := by
    have ht := mul_pos (mul_pos hbpos (neg_pos.mpr hEscape.negative))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) α)
    simpa [K,neg_mul,mul_neg] using ht
  let κ := fun N : ℕ => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ)
    (Real.log (N : ℝ))
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
    (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable)
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos
      hStable.alpha_le_two hslow).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨M,γ,p,hγ,hp,hGrowth⟩ := exists_growth_failure_bound μ
    (hb.ae_totalPotentialWeight_ne_top realPotential μ) hne hsuper horder
  refine ⟨K,hK,⟨b,hbpos,hclock,P,hP,C,hEscape,rfl⟩,?_⟩
  intro ε hε
  let s := (1+ε)*K
  have hs : 0 < s := mul_pos (by linarith) hK
  let r := (K/s)^(1/α)
  have hr : r < 1 := Real.rpow_lt_one (div_nonneg hK.le hs.le)
    ((div_lt_one hs).mpr (by dsimp [s]; nlinarith)) (one_div_pos.mpr hStable.alpha_pos)
  let η := (1-r)/4
  let δ := 1-r-2*η
  have hη : 0 < η := by dsimp [η]; linarith
  have hδ : 0 < δ := by dsimp [δ,η]; linarith
  obtain ⟨h₀,hh₀,hTrial⟩ := hBound s hs η hη
  obtain ⟨lambda0,hlambda0,hDeadline⟩ := BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.Lemmas.Lower.exists_growth_deadline_and_margin
    hκ hK hε hγ (Nat.cast_nonneg M) h₀
  refine ⟨δ,lambda0,hδ,hlambda0,?_⟩
  intro lambda hlambda
  obtain ⟨hhalf,hTime⟩ := hDeadline lambda hlambda
  have hSurv := hTrial (lambda/2) hhalf
  have hsmall : ∀ᶠ N : ℕ in atTop, (N : ℝ)^(-η) ≤ p :=
    ((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_le_const hp
  filter_upwards [hGrowth,hTime,hSurv,hsmall,hκ.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with N hG hT hS hpN hk hN
  let _ := horder N
  let m := ⌊(lambda/2)*(Real.log (N : ℝ)*κ N)⌋₊
  let H := ⌊lambda*(Real.log (N : ℝ)*κ N)⌋₊
  let rho := offspringFieldLaw μ (hasPathHistoryIn realPotential m 0
    {path | ∀ j : Fin (m+1), path j ≤ (1+ε)*(K/κ N)*j})
  have hreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hρ : (N : ℝ)^(-r-η) ≤ rho.toReal := by
    have hh := ENNReal.toReal_mono (measure_ne_top _ _) hS.1
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg hreal.le _),
      s,m,r,rho,← mul_div_assoc] using hh
  have hprob := hG m H (K/κ N) ε (div_pos hK hk) hε hT.2.2.2.1 hT.2.2.1
  have hmass : (N : ℝ)^δ ≤ (N : ℝ)*p*rho.toReal := by
    calc
      _ = (N : ℝ)*(N : ℝ)^(-η)*(N : ℝ)^(-r-η) := by
        calc
          _ = (N : ℝ)^(1+(-η)+(-r-η)) := by congr 1; dsimp [δ]; ring
          _ = _ := by rw [Real.rpow_add hreal,Real.rpow_add hreal,Real.rpow_one]
      _ ≤ _ := by gcongr
  exact hprob.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg hmass)))

private theorem measure_noCrossing_le_of_marked_moments
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (N H : ℕ) (hN : 0 < N) [LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)] (c : ℝ)
    (F : (Fin (H+1) → ℝ) × (Fin H → ℝ) → ℝ≥0∞) (hFm : Measurable F)
    (hunit : ∀ p, F p ≤ 1)
    (hF : ∀ p, F p ≠ 0 → ∀ k : Fin (H+1), p.1 k ∈
        (if k.val=0 then Set.Iic 0 else Set.Iio (c*k)))
    (m s : ℝ) (hm : 2 ≤ m) (hs : 0 < s)
    (hmean : ENNReal.ofReal m ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential) H F t
        ∂State.treeKernel (offspringKernel realPotential μ) (some 0))
    (hsecond : (∫⁻ t, (State.markedPathCount 0
      (relativeSpinalWeight (ι := ℕ) realPotential) H F t)^2
        ∂State.treeKernel (offspringKernel realPotential μ) (some 0)) ≤ ENNReal.ofReal s) :
    finiteRootStepFieldLaw μ N (Selection.NSelection.Stable.noCrossing N H c) ≤
      ENNReal.ofReal (Real.exp (-((N : ℝ)*m^2/(16*s)))) := by
  let C := State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential) H F
  let T := stateTree (α := ℕ) (fun (x e : ℝ) => x+realPotential e) 0
  let g := fun ω => C (T ω)
  have hC : Measurable C :=
    (State.markedPathCount_measurable 0 _ (relativeSpinalWeight_measurable_fixedSlot realPotential)
      H hFm).mono (State.treeFiltration.le H) le_rfl
  have hT : Measurable T :=
    (stateTree_measurable (fun (x e : ℝ) => x+realPotential e)
      (measurable_fst.add (realPotential.measurable_toFun.comp measurable_snd))).comp
        (measurable_const.prodMk measurable_id)
  have hmap : (offspringFieldLaw μ).map T = State.treeKernel (offspringKernel realPotential μ) (some 0) :=
    map_stateTree_law realPotential μ 0
  have hg : Measurable g := hC.comp hT
  have hg1 : ENNReal.ofReal m ≤ ∫⁻ ω, g ω ∂offspringFieldLaw μ := by
    change _ ≤ ∫⁻ ω, C (T ω) ∂offspringFieldLaw μ
    rwa [← lintegral_map hC hT, hmap]
  have hg2 : (∫⁻ ω, (g ω)^2 ∂offspringFieldLaw μ) ≤ ENNReal.ofReal s := by
    change (∫⁻ ω, (C (T ω))^2 ∂offspringFieldLaw μ) ≤ _
    have he := lintegral_map (hC.pow_const 2) hT (μ := offspringFieldLaw μ)
    rw [hmap] at he
    rwa [← he]
  have hbound : ∀ ω, g ω ≤ 1 + (g ω)^2 := by
    intro ω
    by_cases h : g ω ≤ 1
    · exact h.trans (le_add_right le_rfl)
    · have h' : 1 ≤ g ω := le_of_not_ge h
      rw [pow_two]
      calc
        g ω = g ω * 1 := by simp
        _ ≤ g ω * g ω := mul_le_mul' le_rfl h'
        _ ≤ 1 + g ω * g ω := le_add_left le_rfl
  have hgTop : (∫⁻ ω, g ω ∂offspringFieldLaw μ) ≠ ∞ := by
    have hm' := lintegral_mono (μ := offspringFieldLaw μ) hbound
    rw [lintegral_add_left measurable_const, lintegral_const] at hm'
    simp only [one_mul] at hm'
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg2⟩) hm'
  have hweight := hb.ae_totalPotentialWeight_ne_top realPotential μ
  refine (measure_noCrossing_le N μ hweight H c).trans ?_
  refine (measure_mono_ae
    (s := {ω | (Lemmas.Lower.Absorbed.population realPotential N c H ω).encard ≤ N})
    (t := {ω | (∑ i : Fin N, g (ω i)) ≤ ENNReal.ofReal ((N : ℝ)*m/2)}) ?_).trans
      (RootIndexed.measure_finiteRoot_sum_le_half_of_moments μ N hN g hg m s (by linarith) hs hg1 hgTop hg2)
  let good := {ξ : Step ℕ ℝ | totalPotentialWeight realPotential (-1) ξ ≠ ∞}
  have hh : MeasurableSet good :=
    (measurableSet_eq_fun (totalPotentialWeight_measurable realPotential (-1)) measurable_const).compl
  have hμ : μ good = 1 := by simpa using (ae_mem_iff_measure_eq hh.nullMeasurableSet).mp hweight
  filter_upwards [finiteRootStepFieldLaw_ae_all_of_measure_one (α := ℕ) hh μ hμ N] with ω hw
  intro hsmall
  have hn : ENNReal.ofReal (N : ℝ) ≤ ENNReal.ofReal ((N : ℝ)*m/2) :=
    ENNReal.ofReal_le_ofReal (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  exact (Lemmas.Lower.Absorbed.sum_marked_le_absorbed realPotential N H c ω hw F hunit hF).trans
    ((show ((Lemmas.Lower.Absorbed.population realPotential N c H ω).encard : ℝ≥0∞) ≤ ENNReal.ofReal (N : ℝ) by
      exact_mod_cast hsmall).trans hn)

private theorem marked_secondMoment_le_coarse_corridor
    {E : Type*} [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ℕ E))
    [IsProbabilityMeasure μ] (hb : HasBoundaryNormalization φ μ)
    (n : ℕ) (L V : ℕ → ℝ) (a z R : ℝ)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hR : 0 ≤ R)
    (hL : ∀ j ≤ n, -a ≤ L j) (hV : V n ≤ z)
    {F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin (n+1), L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (hmark : ∀ p, F p ≠ 0 → ∀ j : Fin n, p.2 j ≤ Real.log (1+Real.exp R)) :
    (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential) n F t)^2
        ∂State.treeKernel (offspringKernel φ μ) (some 0)) ≤
      ENNReal.ofReal (((n : ℝ)+1)*Real.exp (a+2*z+R)) := by
  let := tiltedIncrementFieldLaw_isProbability φ μ hb
  have hprob (k : ℕ) (_ : k ≤ n) (y : ℝ) :
      tiltedIncrementFieldLaw φ μ {inc | ∀ j : Fin (n-k+1),
        L (k+j) ≤ ProbabilityTheory.RandomWalk.history (n-k) y inc j ∧
        ProbabilityTheory.RandomWalk.history (n-k) y inc j ≤ V (k+j)} ≤
          ENNReal.ofReal (Real.exp (0 : ℝ)) := by
    calc
      _ ≤ tiltedIncrementFieldLaw φ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = _ := by simp
  have he := (MarkedCorridor.markedCount_probability_ratio_of_exponentialTubeBounds
    φ μ hb n L V R hF hunit hpath hmark (fun _ => 0) hprob).2.2.1
  let D := ENNReal.ofReal (Real.exp (z+a+R))
  have hD : 1 ≤ D := by
    dsimp [D]
    exact_mod_cast ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  have hsum :
      (∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R))) ≤ (n : ℝ≥0∞)*D := by
    calc
      _ ≤ ∑ _k ∈ Finset.range n, D := by
        apply Finset.sum_le_sum
        intro k hk
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        linarith [hL (k+1) (Finset.mem_range.mp hk)]
      _ = _ := by simp [nsmul_eq_mul]
  have hbracket : (1+∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R))) ≤
      ((n : ℝ≥0∞)+1)*D := by
    rw [add_mul,one_mul,add_comm ((n : ℝ≥0∞)*D)]
    exact add_le_add hD hsum
  have hz' : ENNReal.ofReal (Real.exp (V n)) ≤ ENNReal.ofReal (Real.exp z) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hV)
  refine (by simpa using he : _ ≤
      ENNReal.ofReal (Real.exp (V n)) *
        (1 + ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (V n-L (k+1)+R)))).trans ?_
  refine (mul_le_mul' hz' hbracket).trans_eq ?_
  have hN : ((n : ℝ≥0∞)+1) = ENNReal.ofReal ((n : ℝ)+1) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hN,show a+2*z+R=(z+a+R)+z by ring,Real.exp_add]
  dsimp [D]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)+1),
    ENNReal.ofReal_mul (Real.exp_nonneg _)]
  ac_rfl

private theorem measure_noCrossing_le_of_marked_shortCorridor_mean
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (N H : ℕ) (hN : 0 < N) [LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)] (c : ℝ)
    (L V : ℕ → ℝ) (a z R : ℝ)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hR : 0 ≤ R)
    (hL : ∀ j ≤ H, -a ≤ L j) (hV : V H ≤ z)
    (F : (Fin (H+1) → ℝ) × (Fin H → ℝ) → ℝ≥0∞) (hFm : Measurable F)
    (hunit : ∀ p, F p ≤ 1)
    (hstrip : ∀ p, F p ≠ 0 → ∀ j : Fin (H+1), L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (hF : ∀ p, F p ≠ 0 → ∀ k : Fin (H+1), p.1 k ∈
        (if k.val=0 then Set.Iic 0 else Set.Iio (c*k)))
    (hmark : ∀ p, F p ≠ 0 → ∀ j : Fin H, p.2 j ≤ Real.log (1+Real.exp R))
    (hmean : (2 : ℝ≥0∞) ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential) H F t
        ∂State.treeKernel (offspringKernel realPotential μ) (some 0)) :
    finiteRootStepFieldLaw μ N (Selection.NSelection.Stable.noCrossing N H c) ≤
      ENNReal.ofReal (Real.exp (-((N : ℝ)/(4*(((H : ℝ)+1)*Real.exp (a+2*z+R)))))) := by
  let s := ((H : ℝ)+1)*Real.exp (a+2*z+R)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsecond := marked_secondMoment_le_coarse_corridor realPotential μ hb H L V a z R
    ha hz hR hL hV hFm hunit hstrip hmark
  have h := measure_noCrossing_le_of_marked_moments μ hb N H hN c F hFm hunit hF
    2 s le_rfl hs (by simpa using hmean) hsecond
  convert h using 4
  change (N : ℝ) / (4*s) = (N : ℝ)*2^2/(16*s)
  field_simp [hs.ne']
  ring

private theorem exists_shortClock_parameters {α K s lambda : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hKs : K < s) (hlambda : 0 < lambda) :
    ∃ r width θ q : ℝ, 0 < r ∧ 0 < width ∧ 0 < θ ∧ 0 < q ∧
      r^(α+1) < lambda ∧ θ < s*r^α ∧ q < θ-K*width^(-α) ∧
      (width+2*θ+1)*r < 1 := by
  let J := (K+s)/2
  let T := (J+s)/2
  have hJ : 0 < J := by dsimp [J]; linarith
  have hKJ : K < J := by dsimp [J]; linarith
  have hJs : J < s := by dsimp [J]; linarith
  have hJT : J < T := by dsimp [T]; linarith
  have hTs : T < s := by dsimp [T]; linarith
  have hT := hJ.trans hJT
  let A := (K/J)^(1/α)
  have hA : 0 < A := Real.rpow_pos_of_pos (div_pos hK hJ) _
  have hA1 : A < 1 := Real.rpow_lt_one (div_nonneg hK.le hJ.le)
    ((div_lt_one hJ).mpr hKJ) (one_div_pos.mpr hα)
  have hAα : A^α = K/J := by
    dsimp [A]
    rw [← Real.rpow_mul (div_pos hK hJ).le,one_div_mul_cancel hα.ne',Real.rpow_one]
  have hbudget : 0 < (1-A)/(2*T+1) := div_pos (sub_pos.mpr hA1) (by positivity)
  let r := min (min lambda 1) ((1-A)/(2*T+1))/2
  have hr : 0 < r := by dsimp [r]; exact div_pos (lt_min (lt_min hlambda zero_lt_one) hbudget) (by norm_num)
  have hrlambda : r < lambda := by
    have h := min_le_left (min lambda 1) ((1-A)/(2*T+1))
    dsimp [r]; linarith [h, min_le_left lambda (1:ℝ)]
  have hr1 : r < 1 := by
    have h := min_le_left (min lambda 1) ((1-A)/(2*T+1))
    dsimp [r]; linarith [h, min_le_right lambda (1:ℝ)]
  have hrBudget : r*(2*T+1) < 1-A := by
    apply (lt_div_iff₀ (show 0 < 2*T+1 by positivity)).mp
    dsimp [r]
    linarith [min_le_right (min lambda 1) ((1-A)/(2*T+1))]
  let width := A/r
  let θ := T*r^α
  let q := (T-J)*r^α/2
  have hw : 0 < width := div_pos hA hr
  have hpow : 0 < r^α := Real.rpow_pos_of_pos hr _
  have hrTime : r^(α+1) < lambda := by
    rw [Real.rpow_add hr,Real.rpow_one]
    exact (mul_le_of_le_one_left hr.le (Real.rpow_le_one hr.le hr1.le hα.le)).trans_lt hrlambda
  have hθ : θ < s*r^α := mul_lt_mul_of_pos_right hTs hpow
  have he : K*width^(-α) = J*r^α := by
    dsimp [width]
    rw [Real.div_rpow hA.le hr.le,Real.rpow_neg hA.le,Real.rpow_neg hr.le,hAα]
    field_simp [hJ.ne',hK.ne',hpow.ne']
  have hq : q < θ-K*width^(-α) := by
    rw [he]
    dsimp [q,θ]
    nlinarith [mul_pos (sub_pos.mpr hJT) hpow]
  have hwr : width*r=A := div_mul_cancel₀ _ hr.ne'
  refine ⟨r,width,θ,q,hr,hw,mul_pos hT hpow,div_pos (mul_pos (sub_pos.mpr hJT) hpow) (by norm_num),
    hrTime,hθ,hq,?_⟩
  have hθT : θ ≤ T := mul_le_of_le_one_right hT.le (Real.rpow_le_one hr.le hr1.le hα.le)
  have ht := mul_le_mul_of_nonneg_right (show 2*θ+1 ≤ 2*T+1 by linarith) hr.le
  nlinarith [hwr,hrBudget,ht]

set_option maxHeartbeats 3500000 in
/-- For every positive deadline multiplier, a strictly supercritical slope
has a stretched-exponential bound for the probability of no crossing. -/
theorem exists_stretchedExponential_noCrossing_bound_any_deadline
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability realPotential μ hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw realPotential (-1) μ) limit B (fun _ => 0))
    (hStable : IsAlphaStable α limit) (hcdf : 0 < cdf limit 0 ∧ cdf limit 0 < 1)
    (htail : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
        (if R < relativeSpinalWeight realPotential (ξ,i) then 1 else 0) ∂μ).toReal)
      atTop (𝓝 0))
    (horder : ∀ N, LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)) :
    ∃ K : ℝ, 0 < K ∧ (∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ)
        (B n)/(n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧ K = -d*C*2^α) ∧
      ∀ s : ℝ, K < s → ∀ lambda : ℝ, 0 < lambda → ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ N : ℕ in atTop,
          letI := horder N
          let κ := stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ) (Real.log (N : ℝ))
          let H := ⌊lambda*(Real.log (N : ℝ)*κ)⌋₊
          finiteRootStepFieldLaw μ N (Selection.NSelection.Stable.noCrossing N H (s/κ)) ≤
            ENNReal.ofReal (Real.exp (-(N : ℝ)^δ)) := by
  let := tiltedPotentialLaw_isProbability realPotential μ hb
  obtain ⟨d,hd,hclock,P,hP,C,hEscape,hFirst⟩ :=
    MarkedRate.exists_eventually_firstMoment_lower realPotential μ hb hDOA hStable hcdf
  let K := -d*C*2^α
  have hK : 0 < K := by
    have hh := mul_pos (mul_pos hd (neg_pos.mpr hEscape.negative))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) α)
    simpa only [K,neg_mul,mul_neg] using hh
  have hα := hStable.alpha_pos
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
    (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable)
  obtain ⟨u,hu,hCritical⟩ := StableScaleTime.exists_criticalScale_of_stableSlowVariation hα
    hStable.alpha_le_two hslow
  refine ⟨K,hK,⟨d,hd,hclock,P,hP,C,hEscape,rfl⟩,?_⟩
  intro s hKs lambda hLambda
  obtain ⟨r,w,θ,q,hr,hw,hθ,hq,hrLambda,hSlope,hProfit,hBudget⟩ :=
    exists_shortClock_parameters hα hK hKs hLambda
  let h := r^(α+1)
  have hh : 0 < h := Real.rpow_pos_of_pos hr _
  let κ := stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ)
  let a := fun N : ℕ => Real.log (N : ℝ)
  have ha : Tendsto a atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hκ := (stableScaleTime_tendsto_atTop_of_stableSlowVariation hα
    hStable.alpha_le_two hslow).comp ha
  have hTime : Tendsto (fun N => a N*κ (a N)) atTop atTop := ha.atTop_mul_atTop₀ hκ
  let J := fun N => ⌊h*(a N*κ (a N))⌋₊
  have hJ : Tendsto J atTop atTop := Asymptotics.tendsto_floorBlockLength_atTop (hTime.const_mul_atTop hh)
  have hJratio : Tendsto (fun N => (J N : ℝ)/(a N*κ (a N))) atTop (𝓝 h) := by
    have ht := (Asymptotics.tendsto_floorBlockLength_div_argument (hTime.const_mul_atTop hh)).mul_const h
    simp only [one_mul] at ht
    apply ht.congr'
    filter_upwards [hTime.eventually_gt_atTop 0] with N hn
    change (J N : ℝ)/(h*(a N*κ (a N)))*h = _
    field_simp [hh.ne',hn.ne']
  have hClockRatio : Tendsto (fun N =>
      u (J N)*κ (u (J N))/(a N*κ (a N))) atTop (𝓝 h) := by
    have ht := (hCritical.comp hJ).mul hJratio
    simp only [one_mul] at ht
    apply ht.congr'
    filter_upwards [hJ.eventually_gt_atTop 0] with N hn
    change (u (J N)*κ (u (J N))/(J N : ℝ))*((J N : ℝ)/(a N*κ (a N)))=_
    field_simp [show (J N : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  have hrBack : h^(1/(α+1)) = r := by
    dsimp [h]
    rw [← Real.rpow_mul hr.le, show (α+1)*(1/(α+1)) = 1 by field_simp, Real.rpow_one]
  have hRatio : Tendsto (fun N => u (J N)/a N) atTop (𝓝 r) := by
    simpa only [hrBack,Function.comp_apply] using
      StableScaleTime.tendsto_scale_div_of_criticalClock_ratio
        hα hStable.alpha_le_two hh hslow ha (hu.comp hJ) hClockRatio
  have hCoefficient : Tendsto (fun N => (s/κ (a N))*(J N : ℝ)/u (J N))
      atTop (𝓝 (s*h/r)) := by
    have hc := (hJratio.const_mul s).div hRatio hr.ne'
    apply hc.congr'
    filter_upwards [ha.eventually_gt_atTop 0,hκ.eventually_gt_atTop 0,
      (hu.comp hJ).eventually_gt_atTop 0] with N hn hk huN
    change (s*((J N : ℝ)/(a N*κ (a N))))/(u (J N)/a N) = _
    field_simp [hn.ne',show κ (a N) ≠ 0 from hk.ne',huN.ne']
  have hsl : θ < s*h/r := by
    dsimp [h]
    rw [Real.rpow_add hr,Real.rpow_one]
    convert hSlope using 1
    field_simp [hr.ne']
  have hRare := BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.MarkedTail.marked_cutoff_of_weighted_family_tail
    realPotential μ hb hDOA hStable htail (by norm_num : (0:ℝ)<1) hu
  have hq' : q < θ+d*C*2^α*w^(-α) := by
    dsimp [K] at hProfit
    linarith
  have hFt := hJ.eventually (hFirst θ w 1 hθ.le hw zero_lt_one u hu hCritical hRare q hq')
  have hbal : ∀ᶠ n in atTop, (1/2 : ℝ) ≤ u n*κ (u n)/n :=
    (hCritical.eventually (Ioi_mem_nhds (by norm_num : (1/2 : ℝ)<1))).mono (fun _ hp => hp.le)
  have hLog := StableScaleTime.tendsto_log_nat_div (by norm_num : (0 : ℝ)<1/2) hu hbal
  have h8 := (show Tendsto (fun n => Real.log 8/u n) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop hu).add hLog
  have h8' : Tendsto (fun N => (Real.log 8+Real.log (J N : ℝ))/u (J N)) atTop (𝓝 0) := by
    have ht := h8.comp hJ
    rw [zero_add] at ht
    apply ht.congr'
    exact Eventually.of_forall fun N => (add_div _ _ _).symm
  let b := w+2*θ+1
  let δ := (1-b*r)/2
  have hδ : 0 < δ := by dsimp [δ,b]; linarith
  have hden : Tendsto (fun N => (b+(Real.log 8+Real.log (J N : ℝ))/u (J N))*
      (u (J N)/a N)) atTop (𝓝 (b*r)) := by
    simpa using (tendsto_const_nhds.add h8').mul hRatio
  have hden' : b*r < 1-δ := by dsimp [δ,b] at *; linarith
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hFt,hCoefficient.eventually (lt_mem_nhds hsl),
    hden.eventually (gt_mem_nhds hden'), (hu.comp hJ).eventually_gt_atTop (Real.log 2/q),
    (hu.comp hJ).eventually_gt_atTop 0, hκ.eventually_gt_atTop 0, ha.eventually_gt_atTop 0,
    hJ.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℕ)] with N hfirst hcoeff hdN hmean huN hkN haN hJN hN
  let _ := horder N
  let m := J N
  let A := u m
  let c := s/κ (a N)
  let L := fun j : ℕ => -(w*A)+(θ*A/m)*j
  let V := fun j : ℕ => (θ*A/m)*j
  let G : Set ((Fin (m+1) → ℝ) × (Fin m → ℝ)) :=
    {p | (∀ j : Fin (m+1), L j ≤ p.1 j ∧ p.1 j ≤ V j) ∧
      ∀ j : Fin m, p.2 j ≤ Real.log (1+Real.exp A)}
  let F := G.indicator (fun _ => (1 : ℝ≥0∞))
  have hG : MeasurableSet G := by
    change MeasurableSet
      ({p : (Fin (m+1) → ℝ) × (Fin m → ℝ) | ∀ j : Fin (m+1), L j ≤ p.1 j ∧ p.1 j ≤ V j} ∩
        {p : (Fin (m+1) → ℝ) × (Fin m → ℝ) | ∀ j : Fin m, p.2 j ≤ Real.log (1+Real.exp A)})
    apply MeasurableSet.inter
    · simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro j
      have hp : Measurable (fun p : (Fin (m+1) → ℝ) × (Fin m → ℝ) => p.1 j) := by fun_prop
      exact (measurableSet_le measurable_const hp).inter (measurableSet_le hp measurable_const)
    · simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro j
      exact measurableSet_le
        (show Measurable (fun p : (Fin (m+1) → ℝ) × (Fin m → ℝ) => p.2 j) by fun_prop)
        measurable_const
  have hmem (p) (hp : F p ≠ 0) : p ∈ G := by
    by_contra hf
    exact hp (Set.indicator_of_notMem hf _)
  have hunit (p) : F p ≤ 1 := by by_cases hp : p ∈ G <;> simp [F,hp]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hJN
  have hrate : θ*A/m < c := by
    change θ < c*(m : ℝ)/A at hcoeff
    apply (div_lt_iff₀ hmR).mpr
    exact (lt_div_iff₀ (show 0 < A from huN)).mp hcoeff
  have hF : ∀ p, F p ≠ 0 → ∀ j : Fin (m+1), p.1 j ∈
      (if j.val=0 then Set.Iic 0 else Set.Iio (c*j)) := by
    intro p hp j
    have hv := ((hmem p hp).1 j).2
    by_cases hj : j.val = 0
    · rw [hj] at hv ⊢
      simpa [V] using hv
    · simp only [ite_eq_right hj, Set.mem_Iio]
      exact hv.trans_lt (mul_lt_mul_of_pos_right hrate (by exact_mod_cast Nat.pos_of_ne_zero hj))
  have h2 : (2 : ℝ≥0∞) ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι:=ℕ) realPotential) m F t
        ∂State.treeKernel (offspringKernel realPotential μ) (some 0) := by
    have hlow : 2 ≤ Real.exp (q*A) := by
      rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
      apply Real.exp_le_exp.mpr
      change Real.log 2 / q < A at hmean
      exact (by simpa only [mul_comm A q] using (div_lt_iff₀ hq).mp hmean : Real.log 2 < q*A).le
    have hh := (show (2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (q*A)) by
      exact_mod_cast ENNReal.ofReal_le_ofReal hlow)
    refine hh.trans ?_
    simpa only [m,A,F,G,L,V,one_mul] using hfirst
  have hV : V m ≤ θ*A := by
    dsimp [V]
    rw [div_mul_cancel₀ _ hmR.ne']
  have hL (j : ℕ) (_ : j ≤ m) : -(w*A) ≤ L j := by
    apply le_add_of_nonneg_right
    exact mul_nonneg (div_nonneg (mul_nonneg hθ.le huN.le) hmR.le) (Nat.cast_nonneg j)
  have hcross := measure_noCrossing_le_of_marked_shortCorridor_mean μ hb N m (by omega) c
    L V (w*A) (θ*A) A (mul_nonneg hw.le huN.le) (mul_nonneg hθ.le huN.le) huN.le
    hL hV F (measurable_const.indicator hG) hunit
    (fun p hp => (hmem p hp).1) hF (fun p hp => (hmem p hp).2) h2
  have hJle : m ≤ ⌊lambda*(a N*κ (a N))⌋₊ := by
    apply Nat.floor_le_floor
    exact mul_le_mul_of_nonneg_right hrLambda.le (mul_nonneg haN.le hkN.le)
  refine (measure_mono (t := Selection.NSelection.Stable.noCrossing N m c) ?_).trans (hcross.trans ?_)
  · intro field hf j hj
    exact hf j (hj.trans hJle)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hlogN : Real.log 8 + Real.log (m : ℝ)+b*A ≤ (1-δ)*a N := by
    have hx := mul_lt_mul_of_pos_right (show
        (b+(Real.log 8+Real.log (m : ℝ))/A)*(A/a N) < 1-δ from hdN) haN
    have he : ((b+(Real.log 8+Real.log (m : ℝ))/A)*(A/a N))*a N =
        Real.log 8+Real.log (m : ℝ)+b*A := by field_simp [show A ≠ 0 from huN.ne',haN.ne']; ring
    rw [he] at hx
    exact hx.le
  have hdenom : 4*(((m : ℝ)+1)*Real.exp (w*A+2*(θ*A)+A)) ≤ (N : ℝ)^(1-δ) := by
    have hm1 : (m : ℝ)+1 ≤ 2*(m : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hJN)
      linarith
    calc
      _ ≤ (8*(m : ℝ))*Real.exp (b*A) := by
        rw [show w*A+2*(θ*A)+A=b*A by dsimp [b]; ring]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ = Real.exp (Real.log 8+Real.log (m : ℝ)+b*A) := by
        rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<8),Real.exp_log hmR]
      _ ≤ _ := by
        rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < N by omega))]
        exact Real.exp_le_exp.mpr (by simpa [a,mul_comm] using hlogN)
  have hnR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    (N : ℝ)^δ = (N : ℝ)/(N : ℝ)^(1-δ) := by
      nth_rw 2 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_sub hnR]
      congr 1
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left hnR.le (by positivity) hdenom

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable
