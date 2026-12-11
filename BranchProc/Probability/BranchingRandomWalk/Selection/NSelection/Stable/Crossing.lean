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

/-!
# Actual selected trajectories and the absorbed population

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.noCrossing`: at each
  generation through H, some actual selected particle is at or above c*j.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.measurableSet_noCrossing`.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_stretchedExponential_noCrossing_bound`:
  the resulting exp(-N^δ) bound on the raw stable clock, for every sufficiently
  large fixed deadline multiplier and all stable indices in the source assumptions.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.8 p.18, reflected to left selection. The
existing installed trajectory has the original path law. At first overflow,
its whole selected slice lies strictly below the line, including ties.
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

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable
