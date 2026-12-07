/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.BoundedOffspringCost
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.StoppedBatch
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.FiniteSlot.Growth

/-!
# One-sided first-moment cost of the actual stopped-cycle displacement

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped`:

* `event_integral_mark_pos_le_bounded_cost`: for any event A,
  E[D_+;A] <= H M P(A)+H E[insufficientOffspringCost].
* `eventually_event_integral_mark_pos_le_exp`: a bounded supercritical selected
  subfamily gives E[D_+;A] <= H M P(A)+H N E[(Xi_0)_+] exp(-γ N), for some
  γ > 0 and all large N, uniformly over H, the crossing slope and A.

* `exists_eventually_event_integral_mark_pos_le_exp` derives that subfamily
  from the raw supercritical mean and almost-sure slot-zero survival, giving
  the same estimate for some integer M and γ > 0 without a supplied selector.

Only positive slot-zero integrability, almost-sure finite family weight and
survival of slot zero are required. No ordering or normalized mean weight,
second moment, or independence between A and D is assumed. On the true
failure event {tau>H}, the duration is H; success at tau=H is not failure.

This refines the crude square-moment failure estimate of B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2 §4.4,
pp.18–19, for the same clipped restart process reflected to left selection.
It is an intermediate strengthening, not a claim that the full first-moment
stable-speed theorem or the printed clock calibration has been completed.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.FiniteSlot
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.ENNReal

private lemma ae_good_and_first (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ ξ ∂μ, totalChildWeight ξ ≠ ∞)
    (hfirst : ∀ᵐ ξ ∂μ, survive ξ 0) (N : ℕ) :
    ∀ᵐ rows ∂generationEnvironmentLaw μ N,
      (∀ t, IsGoodInfiniteOffspringBatch (rows t)) ∧ ∀ t i, survive (rows t i) 0 := by
  have hn : μ nonemptySupport = 1 :=
    (mem_ae_iff_prob_eq_one nonemptySupport_measurable).mp
      (hfirst.mono fun ξ hξ => ⟨0,hξ⟩)
  have hall : ∀ᵐ rows ∂generationEnvironmentLaw μ N, ∀ t i, survive (rows t i) 0 := by
    apply ae_all_iff.mpr
    intro t
    apply ae_all_iff.mpr
    intro i
    have hlaw : HasLaw (fun rows : GenerationEnvironment N => rows t i) μ
        (generationEnvironmentLaw μ N) := by
      refine ⟨((measurable_pi_apply i).comp (measurable_pi_apply t)).aemeasurable,?_⟩
      change (generationEnvironmentLaw μ N).map
        ((fun batch : GenerationBatch N => batch i) ∘ (fun rows : GenerationEnvironment N => rows t)) = μ
      rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply t),
        generationEnvironmentLaw_generation_marginal μ N t,generationBatchLaw_parent_marginal μ i]
    exact (hlaw.ae_iff (measurableSet_setOfPred.mp (survive_measurableSet 0))).mpr hfirst
  filter_upwards [generationEnvironmentLaw_ae_allGood μ hfinite hn N,hall] with rows hg hf
  exact ⟨hg,hf⟩

private lemma mark_pos_le_bounded_cost
    (S : Step.FiniteSelection ℕ ℝ) {N : ℕ} (hN : 0 < N) (H : ℕ) (slope M : ℝ)
    (hM : 0 ≤ M) (hbounded : ∀ ξ j, j ∈ S ξ → value' ξ j ≤ M)
    (rows : GenerationEnvironment N) (hg : ∀ t, IsGoodInfiniteOffspringBatch (rows t))
    (hf : ∀ t i, survive (rows t i) 0) :
    max (mark hN H slope rows).2 0 ≤
      (H : ℝ)*M+∑ t ∈ Finset.range H, insufficientOffspringCost S (rows t) := by
  have hdom : (mark hN H slope rows).2 ≤
      (duration hN H slope rows : ℝ)*M+
        ∑ t ∈ Finset.range (duration hN H slope rows), insufficientOffspringCost S (rows t) := by
    change Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0,hN⟩⟩)
      (run (duration hN H slope rows) rows) ≤ _
    rw [run_eq_infiniteOffspringRun rows hg]
    exact Finset.sup'_le _ _ fun i _ =>
      run_le_add_insufficientOffspringCost S rows hg hf M hM hbounded _ i
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (duration_le hN H slope rows))
    (fun t _ _ => insufficientOffspringCost_nonneg S (rows t))
  have htime : (duration hN H slope rows : ℝ)*M ≤ (H : ℝ)*M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast duration_le hN H slope rows) hM
  apply max_le (hdom.trans (add_le_add htime hsum))
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hM)
    (Finset.sum_nonneg fun t _ => insufficientOffspringCost_nonneg S (rows t))

theorem event_integral_mark_pos_le_bounded_cost
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ ξ ∂μ, totalChildWeight ξ ≠ ∞)
    (hfirst : ∀ᵐ ξ ∂μ, survive ξ 0)
    (hZ : Integrable (fun ξ : Step ℕ ℝ => max (value' ξ 0) 0) μ)
    (M : ℝ) (hM : 0 ≤ M) (hbounded : ∀ ξ j, j ∈ S ξ → value' ξ j ≤ M)
    {N : ℕ} (hN : 0 < N) (H : ℕ) (slope : ℝ) (A : Set (GenerationEnvironment N)) :
    (∫ rows in A, max (mark hN H slope rows).2 0 ∂generationEnvironmentLaw μ N) ≤
      (H : ℝ)*M*(generationEnvironmentLaw μ N).real A +
        (H : ℝ)*(∫ batch, insufficientOffspringCost S batch ∂generationBatchLaw μ N) := by
  classical
  let P := generationEnvironmentLaw μ N
  let _ : IsProbabilityMeasure P := generationEnvironmentLaw_isProbability μ N
  let F := fun rows : GenerationEnvironment N =>
    ∑ t ∈ Finset.range H, insufficientOffspringCost S (rows t)
  have hQ := integrable_insufficientOffspringCost S hS μ hZ N
  have ht (t : ℕ) : HasLaw (fun rows : GenerationEnvironment N => rows t)
      (generationBatchLaw μ N) P :=
    ⟨(measurable_pi_apply t).aemeasurable,generationEnvironmentLaw_generation_marginal μ N t⟩
  have hI (t : ℕ) : Integrable (fun rows : GenerationEnvironment N =>
      insufficientOffspringCost S (rows t)) P := (ht t).integrable_comp hQ
  have hFI : Integrable F P := integrable_finsetSum (Finset.range H) (fun t _ => hI t)
  have hQt (t : ℕ) : (∫ rows, insufficientOffspringCost S (rows t) ∂P) =
      ∫ batch, insufficientOffspringCost S batch ∂generationBatchLaw μ N := by
    simpa only [Function.comp_def] using
      (ht t).integral_comp (measurable_insufficientOffspringCost S hS N).aestronglyMeasurable
  have hmean : (∫ rows, F rows ∂P) =
      (H : ℝ)*(∫ batch, insufficientOffspringCost S batch ∂generationBatchLaw μ N) := by
    rw [show F = (fun rows => ∑ t ∈ Finset.range H,
      insufficientOffspringCost S (rows t)) from rfl,
      integral_finsetSum (Finset.range H) (fun t _ => hI t)]
    simp_rw [hQt]
    simp
  have hm : Measurable (fun rows => max (mark hN H slope rows).2 0) :=
    (measurable_snd.comp ((mark_measurable_stopped hN H slope).mono
      (duration_isStoppingTime hN H slope).measurableSpace_le le_rfl)).max measurable_const
  have hdom : ∀ᵐ rows ∂P, max (mark hN H slope rows).2 0 ≤ (H : ℝ)*M+F rows := by
    filter_upwards [ae_good_and_first μ hfinite hfirst N] with rows hr
    exact mark_pos_le_bounded_cost S hN H slope M hM hbounded rows hr.1 hr.2
  have hmajor : Integrable (fun rows => (H : ℝ)*M+F rows) P :=
    (integrable_const _).add hFI
  have hD : Integrable (fun rows => max (mark hN H slope rows).2 0) P := by
    apply hmajor.mono' hm.aestronglyMeasurable
    filter_upwards [hdom] with rows hr
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ max (mark hN H slope rows).2 0 from le_max_right _ _)]
    exact hr
  calc
    _ ≤ ∫ rows in A, (H : ℝ)*M+F rows ∂P :=
      integral_mono_ae hD.integrableOn hmajor.integrableOn (ae_restrict_of_ae hdom)
    _ = (H : ℝ)*M*P.real A+(∫ rows in A, F rows ∂P) := by
      rw [integral_add (integrable_const _) hFI.integrableOn,setIntegral_const]
      simp only [smul_eq_mul,mul_comm (P.real A)]
    _ ≤ (H : ℝ)*M*P.real A+(∫ rows, F rows ∂P) :=
      add_le_add_right (integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun rows => Finset.sum_nonneg
          fun t _ => insufficientOffspringCost_nonneg S (rows t)) hFI) _
    _ = _ := by rw [hmean]

/-- An exponential-in-capacity first-moment budget, uniform over the deadline,
crossing slope and event. The source cycle itself has not been replaced. -/
theorem eventually_event_integral_mark_pos_le_exp
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ ξ ∂μ, totalChildWeight ξ ≠ ∞)
    (hfirst : ∀ᵐ ξ ∂μ, survive ξ 0)
    (hZ : Integrable (fun ξ : Step ℕ ℝ => max (value' ξ 0) 0) μ)
    (M : ℝ) (hM : 0 ≤ M) (hbounded : ∀ ξ j, j ∈ S ξ → value' ξ j ≤ M)
    (L : ℕ) (hcap : S.IsBoundedBy L)
    (hmean : 1 < ∫ ξ, ((S ξ).card : ℝ) ∂μ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (hN : 0 < N) (H : ℕ) (slope : ℝ) (A : Set (GenerationEnvironment N)),
        (∫ rows in A, max (mark hN H slope rows).2 0 ∂generationEnvironmentLaw μ N) ≤
          (H : ℝ)*M*(generationEnvironmentLaw μ N).real A +
            (H : ℝ)*N*(∫ ξ, max (value' ξ 0) 0 ∂μ)*Real.exp (-γ*N) := by
  obtain ⟨γ,hγ,hcost⟩ := eventually_integral_insufficientOffspringCost_le_exp S hS μ hZ L hcap hmean
  refine ⟨γ,hγ,hcost.mono ?_⟩
  intro N hcost hN H slope A
  apply (event_integral_mark_pos_le_bounded_cost S hS μ hfinite hfirst hZ
    M hM hbounded hN H slope A).trans
  have h := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
  apply add_le_add le_rfl
  simpa only [mul_assoc] using h

/-- Nonempty supercritical offspring themselves provide the bounded subfamily:
no selected-subfamily or moment bound beyond the positive extreme first moment
is supplied by the caller. -/
theorem exists_eventually_event_integral_mark_pos_le_exp (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ ξ ∂μ, totalChildWeight ξ ≠ ∞)
    (hfirst : ∀ᵐ ξ ∂μ, survive ξ 0)
    (hZ : Integrable (fun ξ : Step ℕ ℝ => max (value' ξ 0) 0) μ)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ) :
    ∃ M : ℕ, ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (hN : 0 < N) (H : ℕ) (slope : ℝ) (A : Set (GenerationEnvironment N)),
        (∫ rows in A, max (mark hN H slope rows).2 0 ∂generationEnvironmentLaw μ N) ≤
          (H : ℝ)*M*(generationEnvironmentLaw μ N).real A +
            (H : ℝ)*N*(∫ ξ, max (value' ξ 0) 0 ∂μ)*Real.exp (-γ*N) := by
  classical
  let ν : ProbabilityMeasure (Step ℕ ℝ) := ⟨μ,inferInstance⟩
  let R : Step.FiniteSelection ℕ ℝ := Step.FiniteSelection.firstNBySlotOrder 2
  have hR : Measurable R.select := Step.FiniteSelection.firstTwoBySlotOrder_measurable
  have hcapR : R.IsBoundedBy 2 := Step.FiniteSelection.firstNBySlotOrder_isBoundedBy 2
  have hnR : ∀ᵐ ξ ∂μ, (R ξ).Nonempty := hfirst.mono fun ξ hξ =>
    Step.FiniteSelection.firstNBySlotOrder_nonempty_of_support_nonempty (by norm_num) ξ ⟨0,hξ⟩
  have hsplit : 0 < μ {ξ | 2 ≤ (R ξ).card} := by
    refine lt_of_lt_of_le (Offspring.measure_pos_childCount_ge_two_of_expectedChildCount_gt_one μ hsuper) ?_
    apply measure_mono
    intro ξ hξ
    exact le_of_eq (Step.FiniteSelection.card_firstNBySlotOrder_eq_of_le_childCount 2 ξ hξ).symm
  have hmR := finiteSlotOffspringMeanReal_gt_one_of_nonempty_and_split ν R hR hcapR hnR hsplit
  obtain ⟨M,hM⟩ := exists_nat_cutoff_binaryOffspringMean_gt_one ν R hR hcapR realPotential hmR
  let S := R.belowPotential realPotential (M : ℝ)
  have hS : Measurable S.select := R.belowPotential_measurable hR realPotential M
  have hcap : S.IsBoundedBy 2 := fun ξ =>
    (Finset.card_le_card (fun i hi => (Step.FiniteSelection.mem_filter R _ ξ i).mp hi |>.1)).trans (hcapR ξ)
  have hmean : 1 < ∫ ξ, ((S ξ).card : ℝ) ∂μ := by
    convert hM using 1
    exact (Selection.Stepwise.binaryOffspringLaw_integral_childCount ν S hS hcap).symm
  have hedge : ∀ ξ i, i ∈ S ξ → value' ξ i ≤ (M : ℝ) := by
    intro ξ i hi
    simpa [Step.potentialValue',Step.potentialAt?,realPotential,value'_eq_getD] using
      ((Step.FiniteSelection.mem_filter R _ ξ i).mp hi).2
  obtain ⟨γ,hγ,hbound⟩ := eventually_event_integral_mark_pos_le_exp S hS μ hfinite hfirst hZ
    M (Nat.cast_nonneg _) hedge 2 hcap hmean
  exact ⟨M,γ,hγ,hbound⟩

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped
