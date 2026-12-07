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

/-!
# Bounded supercritical selected populations

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.exists_bounded_supercritical_growth`:
  nonempty supercritical offspring admit a measurable selector S with at most
  two children, expected retained count greater than one and all retained
  potential increments at most a fixed integer M. Every selected generation-n
  path has displacement at most M n, and at q_N=floor(γ log N) its population
  exceeds N with a fixed positive probability, eventually in N.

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

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise
