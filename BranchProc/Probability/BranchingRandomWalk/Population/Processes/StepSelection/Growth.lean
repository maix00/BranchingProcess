/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.StepSelection.SelectedPath
public import BranchProc.Combinatorics.BranchingWalk.Basic.Position.DisplacementMap
public import BranchProc.Combinatorics.BranchingWalk.Step.Measurability
public import BranchProc.Probability.BranchingProcess.Offspring.FieldLaw
public import BranchProc.Combinatorics.BranchingWalk.Step.Count
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.FiniteSlot.NormalizedGrowth
import BranchProc.Probability.BranchingRandomWalk.Step.Selection.BoundedSplit
import BranchProc.Probability.MeasureTheory.Convergence.PositiveTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Bounded supercritical selected populations

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.exists_bounded_supercritical_growth`:
  nonempty supercritical offspring admit a measurable selector S with at most
  two children, expected retained count greater than one and all retained
  potential increments at most a fixed integer M. Every selected generation-n
  path has displacement at most M n, and at q_N=floor(γ log N) its population
  exceeds N with a fixed positive probability, eventually in N.

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.exists_bounded_selector_mean_gt`:
  bounded selectors can retain a mean arbitrarily close to the full offspring mean.

This concerns the actual selected population in the original pre-sampled field;
no N-selection mechanism or binary address encoding appears in the conclusion.
The proof reuses normalized Galton–Watson population convergence and the existing
encoding/cardinality identity. B. Mallein, *N-branching random walk with α-stable
spine*, arXiv:1503.03762v2, Lemma 4.8, p.18.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.FiniteSlot
open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

theorem exists_bounded_supercritical_growth
    {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hne : μ nonemptySupport=1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ) :
    ∃ M : ℕ, ∃ S : Step.FiniteSelection ℕ E, ∃ _hS : Measurable S.select,
      S.IsBoundedBy 2 ∧ (∀ ξ i, i ∈ S ξ → ξ.potentialValue' φ i ≤ M) ∧
      (∀ ω n u, u ∈ Selection.Stepwise.population S n ω →
        displaceWith φ ω [] u ≤ (M : ℝ)*n) ∧
      (1 < ∫ ξ, ((S ξ).card : ℝ) ∂μ) ∧ ∃ γ p : ℝ, 0 < γ ∧ 0 < p ∧ ∀ᶠ N : ℕ in atTop,
        p ≤ (offspringFieldLaw μ).real
          {ω | N < (Selection.Stepwise.population S ⌊γ*Real.log (N : ℝ)⌋₊ ω).card} := by
  classical
  let ν : ProbabilityMeasure (Step ℕ E) := ⟨μ,inferInstance⟩
  let R : Step.FiniteSelection ℕ E := Step.FiniteSelection.firstNBySlotOrder 2
  have hR : Measurable R.select := by
    simpa [R] using (Step.FiniteSelection.firstTwoBySlotOrder_measurable (α := ℕ) (X := E))
  have hcapR : R.IsBoundedBy 2 := Step.FiniteSelection.firstNBySlotOrder_isBoundedBy 2
  have hneR : ∀ᵐ ξ ∂μ, (R ξ).Nonempty := by
    filter_upwards [OffspringConfigurationLaw.hasAtLeastOneChild_ae ν hne] with ξ hξ
    exact Step.FiniteSelection.firstNBySlotOrder_nonempty_of_support_nonempty (by norm_num) ξ hξ
  have hsplit : 0 < μ {ξ | 2 ≤ (R ξ).card} := by
    refine lt_of_lt_of_le (Offspring.measure_pos_childCount_ge_two_of_expectedChildCount_gt_one μ hsuper)
      (measure_mono ?_)
    intro ξ hξ
    have hh : (2 : ℕ∞) ≤ ξ.childCount := hξ
    exact le_of_eq (Step.FiniteSelection.card_firstNBySlotOrder_eq_of_le_childCount 2 ξ hh).symm
  have hmR := finiteSlotOffspringMeanReal_gt_one_of_nonempty_and_split ν R hR hcapR hneR hsplit
  obtain ⟨M,hM⟩ := exists_nat_cutoff_binaryOffspringMean_gt_one ν R hR hcapR φ hmR
  let S := R.belowPotential φ (M : ℝ)
  have hS : Measurable S.select := R.belowPotential_measurable hR φ M
  have hsub (ξ) : S ξ ⊆ R ξ := fun i hi =>
    ((Step.FiniteSelection.mem_filter R _ ξ i).mp hi).1
  have hcap : S.IsBoundedBy 2 := fun ξ => (Finset.card_le_card (hsub ξ)).trans (hcapR ξ)
  let ρ := finiteSlotOffspringMeanReal (Selection.Stepwise.binaryOffspringLaw ν S hS)
  have hρ : 1 < ρ := hM
  have hρp : 0 < ρ := zero_lt_one.trans hρ
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  obtain ⟨W,_,hWI,hmean,hlim⟩ := finiteSlotPopulationSizeReal_div_mean_pow_tendsto_ae μ S hS hcap hρ
  obtain ⟨p,hp,hprob⟩ := exists_eventually_measure_gt_pos_of_integral_gt hWI hlim
    (show 1/ρ < ∫ ω, W ω ∂offspringFieldLaw μ by
      rw [hmean]
      simpa using one_div_lt_one_div_of_lt zero_lt_one hρ)
  let γ := 2/Real.log ρ
  have hγ : 0 < γ := div_pos (by norm_num) hlog
  have hd : Tendsto (fun N : ℕ => ⌊γ*Real.log (N : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hγ)
  have hedge (ξ) (i) (hi : i ∈ S ξ) : ξ.potentialValue' φ i ≤ M :=
    ((Step.FiniteSelection.mem_filter R _ ξ i).mp hi).2
  have hpath (ω : StepField ℕ E) : ∀ v u,
      Selection.Stepwise.selectedAlong S ω v u →
        displaceWith φ ω v u ≤ (M : ℝ)*u.length := by
    intro v u
    induction u generalizing v with
    | nil => simp
    | cons i u ih =>
      rintro ⟨hi,hu⟩
      have he : value' ((ω v).map φ) i ≤ (M : ℝ) := by
        simpa only [Step.potentialValue',Step.potentialAt?,value',Step.map] using hedge (ω v) i hi
      rw [displaceWith_cons]
      have hh := add_le_add he (ih (v++[i]) hu)
      simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm] using hh
  have hmean : 1 < ∫ ξ, ((S ξ).card : ℝ) ∂μ := by
    simpa only [ν,ρ,finiteSlotOffspringMeanReal,finiteSlotChildCountReal,
      ProbabilityMeasure.coe_mk,
      Selection.Stepwise.binaryOffspringLaw_integral_childCount ν S hS hcap] using hρ
  refine ⟨M,S,hS,hcap,hedge,?_,hmean,γ,p,hγ,hp,?_⟩
  · intro ω n u hu
    obtain ⟨hlen,hsel⟩ := (Selection.Stepwise.mem_population_iff_length_selectedAlong S ω n u).mp hu
    simpa only [hlen] using hpath ω [] u hsel
  filter_upwards [hd.eventually hprob, eventually_ge_atTop (1 : ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*Real.log ρ))] with N hN hNpos hlarge
  change 2*Real.log ρ ≤ Real.log (N : ℝ) at hlarge
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hNpos
  let q := ⌊γ*Real.log (N : ℝ)⌋₊
  have hq : γ*Real.log (N : ℝ)-1 ≤ (q : ℝ) := by
    exact (Nat.sub_one_lt_floor _).le
  have hexp : Real.log ρ+Real.log (N : ℝ) ≤ (q : ℝ)*Real.log ρ := by
    have hh := mul_le_mul_of_nonneg_right hq hlog.le
    have he : γ*Real.log (N : ℝ)*Real.log ρ = 2*Real.log (N : ℝ) := by
      dsimp [γ]
      field_simp
    rw [sub_mul,one_mul,he] at hh
    linarith
  have hscale : ρ*(N : ℝ) ≤ ρ^q := by
    calc
      ρ*(N : ℝ) = Real.exp (Real.log ρ+Real.log (N : ℝ)) := by
        rw [Real.exp_add,Real.exp_log hρp,Real.exp_log hNp]
      _ ≤ Real.exp ((q : ℝ)*Real.log ρ) := Real.exp_le_exp.mpr hexp
      _ = ρ^q := by rw [Real.exp_nat_mul,Real.exp_log hρp]
  refine hN.trans (measureReal_mono ?_)
  intro ω hω
  have hz := (lt_div_iff₀ (pow_pos hρp q)).mp hω
  have he : (1/ρ)*ρ^q < finiteSlotPopulationSizeReal S ω q := hz
  have hbound : (N : ℝ) ≤ (1/ρ)*ρ^q := by
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ hρp).mpr (by simpa only [mul_comm] using hscale)
  have hcard : finiteSlotPopulationSizeReal S ω q =
      ((Selection.Stepwise.population S q ω).card : ℝ) := by
    dsimp only [finiteSlotPopulationSizeReal]
    exact_mod_cast finiteSlotActiveLabels_card_eq_population_card S ω hcap q
  rw [hcard] at he
  exact_mod_cast hbound.trans_lt he

private noncomputable def cutoffSlots {E : Type*} [MeasurableSpace E] (φ : Potential E) (K : ℕ) : Step.FiniteSelection ℕ E := by
  classical
  exact ⟨fun ξ => (Finset.range K).filter (fun i => survive ξ i ∧ ξ.potentialValue' φ i ≤ K),
    fun ξ i hi => ((Finset.mem_filter.mp hi).2).1⟩

private theorem mem_cutoffSlots {E : Type*} [MeasurableSpace E] (φ : Potential E) (K i : ℕ) (ξ : Step ℕ E) :
    i ∈ cutoffSlots φ K ξ ↔ i<K ∧ survive ξ i ∧ ξ.potentialValue' φ i ≤ K := by
  classical
  change i ∈ (Finset.range K).filter (fun i => survive ξ i ∧ ξ.potentialValue' φ i ≤ K) ↔ _
  simp

private theorem cutoffSlots_measurable {E : Type*} [MeasurableSpace E] (φ : Potential E) (K : ℕ) : Measurable (cutoffSlots φ K).select := by
  rw [measurable_finset_iff]
  intro i
  apply measurableSet_setOfPred.mp
  simp_rw [show ∀ ξ, i ∈ (cutoffSlots φ K).select ξ ↔
      i<K ∧ survive ξ i ∧ ξ.potentialValue' φ i ≤ K from mem_cutoffSlots φ K i]
  by_cases hi : i<K
  · simp only [hi,true_and]
    exact (survive_measurableSet (X:=E) i).inter (measurableSet_le (Step.potentialValue'_measurable φ i) measurable_const)
  · simp [hi]

private theorem cutoffSlots_mono {E : Type*} [MeasurableSpace E] (φ : Potential E) (ξ : Step ℕ E) :
    Monotone (fun K : ℕ => (↑(cutoffSlots φ K ξ) : Set ℕ)) := by
  intro K J h i hi
  obtain ⟨hi,hs,hv⟩ := (mem_cutoffSlots φ K i ξ).mp hi
  exact (mem_cutoffSlots φ J i ξ).mpr ⟨hi.trans_le h,hs,hv.trans (by exact_mod_cast h)⟩

private theorem iSup_cutoffSlots_card {E : Type*} [MeasurableSpace E] (φ : Potential E) (ξ : Step ℕ E) :
    (⨆ K : ℕ, ((cutoffSlots φ K ξ).card : ℝ≥0∞)) = (ξ.childCount : ℝ≥0∞) := by
  have hu : (⋃ K : ℕ, (↑(cutoffSlots φ K ξ) : Set ℕ)) = support ξ := by
    ext i; simp only [Set.mem_iUnion,Finset.mem_coe,mem_cutoffSlots]
    constructor
    · rintro ⟨K,_,hi,_⟩; exact hi
    · intro hi
      obtain ⟨K,hK⟩ := exists_nat_gt (ξ.potentialValue' φ i)
      refine ⟨max (i+1) K, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), hi,
        hK.le.trans ?_⟩
      exact_mod_cast le_max_right (i+1) K
  have hm := (cutoffSlots_mono φ ξ).measure_iUnion (μ := Measure.count)
  rw [hu,Measure.count_apply (Set.to_countable _).measurableSet] at hm
  simpa only [Measure.count_apply_finset,Step.childCount] using hm.symm

/-- Any finite mean strictly below the mean offspring count is achieved by
some selector keeping only finitely many slots with bounded displacement. -/
theorem exists_bounded_selector_mean_gt {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ] (m : ℝ) (hm : 0 ≤ m)
    (hmean : ENNReal.ofReal m < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ) :
    ∃ K : ℕ, ∃ S : Step.FiniteSelection ℕ E, Measurable S.select ∧ S.IsBoundedBy K ∧
      (∀ ξ i, i ∈ S ξ → ξ.potentialValue' φ i ≤ K) ∧ m < ∫ ξ, ((S ξ).card : ℝ) ∂μ := by
  classical
  let f (K : ℕ) (ξ : Step ℕ E) := ((cutoffSlots φ K ξ).card : ℝ≥0∞)
  have hmeas (K : ℕ) : Measurable (f K) := (measurable_of_countable (fun t : Finset ℕ => (t.card : ℝ≥0∞))).comp (cutoffSlots_measurable φ K)
  have hmono : Monotone f := fun i j hij ξ => by
    change ((cutoffSlots φ i ξ).card : ℝ≥0∞) ≤ ((cutoffSlots φ j ξ).card : ℝ≥0∞)
    exact_mod_cast Finset.card_le_card (cutoffSlots_mono φ ξ hij)
  have hsup : (∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ) = ⨆ K : ℕ, ∫⁻ ξ, f K ξ ∂μ := by
    rw [← lintegral_iSup hmeas hmono]
    exact lintegral_congr fun ξ => (iSup_cutoffSlots_card φ ξ).symm
  rw [hsup,lt_iSup_iff] at hmean
  obtain ⟨K,hK⟩ := hmean
  have hcap (ξ : Step ℕ E) : (cutoffSlots φ K ξ).card ≤ K := by
    unfold cutoffSlots
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hI : Integrable (fun ξ => ((cutoffSlots φ K ξ).card : ℝ)) μ := by
    apply Integrable.of_bound ((measurable_of_countable (fun t : Finset ℕ => (t.card : ℝ))).comp (cutoffSlots_measurable φ K)).aestronglyMeasurable K
    filter_upwards [] with ξ
    change ‖((cutoffSlots φ K ξ).card : ℝ)‖ ≤ (K : ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact_mod_cast hcap ξ
  have he := ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ => by positivity)
  have hK' : ENNReal.ofReal m < ENNReal.ofReal (∫ ξ, ((cutoffSlots φ K ξ).card : ℝ) ∂μ) := by
    rw [he]
    simpa only [f, ENNReal.ofReal_natCast] using hK
  exact ⟨K,cutoffSlots φ K,cutoffSlots_measurable φ K,hcap,
    fun ξ i hi => ((mem_cutoffSlots φ K i ξ).mp hi).2.2,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hm).mp hK'⟩

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise
