/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.TerminalEnvelope
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.GrowthConcentration
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.MapSteps
public import BranchProc.Combinatorics.BranchingWalk.Step.Selection.Restriction
public import BranchProc.MeasureTheory.BranchingWalk.Step.Selection.Slot
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.StepSelection.Growth

/-!
# Finite-horizon terminal fill from offspring-count concentration

## Public declarations

* `measure_selectedPopulation_terminal_underfill`: Actual variable-capacity selection has terminal underfill probability ≤ kq under the backward envelope.
* `firstTwo_restrictStep_card`: If at most two slots are retained, first-two selection of the restricted step has exactly that cardinality.
* `measure_thinnedPopulation_terminal_underfill`: Bounded-slot thinned selection has underfill probability ≤ 4k/(L(a-r)^2).

These estimates support a terminal-capacity repair to the recursive selection argument in B. Mallein,
*Branching random walk with selection at critical rate*, arXiv:1502.07390v3, Theorem 4.2,
pp. 25–26. They explicitly retain the backward capacity envelope rather than asserting terminal fill
under continuity alone.
-/

@[expose] public section
open BranchProc
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators Classical
open BranchProc
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.Combinatorics.Selection.NSelection
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection
open scoped Classical
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open MeasureTheory
open scoped ENNReal Classical

theorem measure_selectedPopulation_terminal_underfill
    {Root : Type*} [Countable Root] [DecidableEq (RootIndexed.TreeNode Root ℕ)]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    [MeasurableSpace Root] [MeasurableSingletonClass Root]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (k L : ℕ) (hL : 0 < L)
    (slots : Step ℕ ℝ → Finset ℕ)
    (hslots : ∀ ξ i, i ∈ slots ξ → survive ξ i)
    (g : Step ℕ ℝ → ℝ) (hg : Measurable g) (hLp : MemLp g 2 μ)
    (hgcard : ∀ ξ, g ξ = ((slots ξ).card : ℝ))
    (mean second rate : ℝ) (hrate : rate < mean) (hs : 0 ≤ second)
    (hfirst : (∫ ξ, g ξ ∂μ) = mean)
    (hsecond : (∫ ξ, (g ξ)^2 ∂μ) ≤ second)
    (hlf : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=Root) μ),
      ∀ p : RootIndexed.TreeNode Root ℕ, (ω p.1 p.2).IsLeftLocallyFinite)
    (hr : 1 ≤ rate) (hcap : ∀ j ≤ k, L ≤ capacity j)
    (hinit : L ≤ roots.card)
    (hstart : (capacity k : ℝ) ≤ rate^k * roots.card)
    (henvelope : ∀ j ≤ k, (capacity k : ℝ) ≤ rate^(k-j)*(capacity j : ℝ)) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {ω | (selectedPopulationTotalizedWithCapacity capacity roots initial id id k ω).card < capacity k} ≤
      (k : ℝ≥0∞) * ENNReal.ofReal (second / ((L : ℝ)*(mean-rate)^2)) := by
  classical
  let P := RootIndexed.stepFieldLaw (Root:=Root) μ
  let cnt (j : ℕ) (ω : RootIndexed.StepField Root ℕ ℝ) : ℝ :=
    (selectedPopulationTotalizedWithCapacity capacity roots initial id id j ω).card
  have hzero (ω : RootIndexed.StepField Root ℕ ℝ) : cnt 0 ω = roots.card := by
    simp [cnt, selectedPopulationTotalizedWithCapacity, initialPopulation_card]
  have hh := measure_terminalCapacity_failure_le P rate hr
    (fun j => (capacity j : ℝ)) cnt k (L : ℝ) (by positivity)
    (ENNReal.ofReal (second / ((L : ℝ)*(mean-rate)^2)))
    (fun j hj => by exact_mod_cast hcap j hj)
    (fun ω => by rw [hzero]; exact_mod_cast hinit)
    (fun ω => by rw [hzero]; exact hstart) henvelope
    (fun j _ => by
      simpa only [cnt, Nat.cast_le, mul_comm rate] using
        measure_selectedPopulation_succ_growth_failure μ capacity roots initial j L hL
          slots hslots g hg hLp hgcard mean second rate hrate hs hfirst hsecond hlf)
  simpa only [cnt, Nat.cast_lt] using hh

end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open MeasureTheory ProbabilityTheory
open BranchProc.Combinatorics.Branching
open scoped Classical

theorem firstTwo_restrictStep_card
    (S : Step.FiniteSelection ℕ ℝ) (hS : S.IsBoundedBy 2) (ξ : Step ℕ ℝ) :
    (Step.FiniteSelection.firstNBySlotOrder 2 (S.restrictStep ξ)).card = (S ξ).card := by
  have hfinite : (support (S.restrictStep ξ)).Finite := by
    rw [S.restrictStep_support]
    exact (S ξ).finite_toSet
  have heq : hfinite.toFinset = S ξ := by
    ext i
    simp [S.restrictStep_support]
  rw [(Step.FiniteSelection.firstNBySlotOrder_spec 2 (S.restrictStep ξ)).card_finite hfinite,
    heq, min_eq_right (hS ξ)]


theorem measure_thinnedPopulation_terminal_underfill
    {Root : Type*} [Countable Root] [DecidableEq (RootIndexed.TreeNode Root ℕ)]
    [LinearOrder (RootIndexed.TreeNode Root ℕ)]
    [MeasurableSpace Root] [MeasurableSingletonClass Root]
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    (hbound : S.IsBoundedBy 2)
    (capacity : ℕ → ℕ) (roots : Finset Root) (initial : Root → ℝ)
    (k L : ℕ) (hL : 0 < L) (rate : ℝ)
    (hrate : rate < ∫ ξ, ((S ξ).card : ℝ) ∂μ)
    (hr : 1 ≤ rate) (hcap : ∀ j ≤ k, L ≤ capacity j)
    (hinit : L ≤ roots.card)
    (hstart : (capacity k : ℝ) ≤ rate^k * roots.card)
    (henvelope : ∀ j ≤ k, (capacity k : ℝ) ≤ rate^(k-j)*(capacity j : ℝ)) :
    (RootIndexed.stepFieldLaw (Root := Root) μ)
      {ω | (selectedPopulationTotalizedWithCapacity capacity roots initial id id k
        (fun r u => S.restrictStep (ω r u))).card < capacity k} ≤
      (k : ℝ≥0∞) * ENNReal.ofReal (4 / ((L : ℝ)*((∫ ξ, ((S ξ).card : ℝ) ∂μ)-rate)^2)) := by
  classical
  let ν := μ.map S.restrictStep
  have hF := S.restrictStep_measurable hS
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  let T : Step.FiniteSelection ℕ ℝ := Step.FiniteSelection.firstNBySlotOrder 2
  have hT : Measurable T.select := Step.FiniteSelection.firstTwoBySlotOrder_measurable
  let g : Step ℕ ℝ → ℝ := fun ξ => (T ξ).card
  have hg : Measurable g := (measurable_of_countable (fun A : Finset ℕ => (A.card : ℝ))).comp hT
  have hb (ξ : Step ℕ ℝ) : g ξ ∈ Set.Icc (-(2:ℝ)) 2 := by
    constructor
    · change -(2:ℝ) ≤ ((T ξ).card : ℝ)
      exact (by norm_num : -(2:ℝ) ≤ 0).trans (Nat.cast_nonneg _)
    · change ((T ξ).card : ℝ) ≤ 2
      exact_mod_cast Step.FiniteSelection.firstNBySlotOrder_isBoundedBy (X:=ℝ) 2 ξ
  have hLp : MemLp g 2 ν := memLp_of_bounded (ae_of_all _ hb) hg.aestronglyMeasurable 2
  have hfirst : (∫ ξ, g ξ ∂ν) = ∫ ξ, ((S ξ).card : ℝ) ∂μ := by
    rw [integral_map hF.aemeasurable hg.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [g,T,firstTwo_restrictStep_card S hbound]
  have hsecond : (∫ ξ, (g ξ)^2 ∂ν) ≤ 4 := by
    calc
      _ ≤ ∫ _ : Step ℕ ℝ, (4:ℝ) ∂ν := by
        apply integral_mono (hLp.integrable_sq) (integrable_const _)
        intro ξ
        nlinarith [(hb ξ).1,(hb ξ).2]
      _ = _ := by simp
  have hmap : Measurable (fun ω : RootIndexed.StepField Root ℕ ℝ =>
      fun r u => S.restrictStep (ω r u)) := by
    apply Measurable.of_eval
    intro r
    apply Measurable.of_eval
    intro u
    exact hF.comp ((measurable_pi_apply u).comp (measurable_pi_apply r))
  have hlf : ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=Root) ν),
      ∀ p : RootIndexed.TreeNode Root ℕ, (ω p.1 p.2).IsLeftLocallyFinite := by
    rw [← stepFieldLaw_mapSteps μ S.restrictStep hF]
    apply (ae_map_iff ?_ ?_).2
    · exact ae_of_all _ fun ω p => S.restrictStep_isLeftLocallyFinite (ω p.1 p.2)
    · exact hmap.aemeasurable
    · have hms (p : RootIndexed.TreeNode Root ℕ) : MeasurableSet
          {ω : RootIndexed.StepField Root ℕ ℝ | (ω p.1 p.2).IsLeftLocallyFinite} :=
        Step.measurableSet_isLeftLocallyFinite.preimage
          ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
      rw [show {ω : RootIndexed.StepField Root ℕ ℝ | ∀ p : RootIndexed.TreeNode Root ℕ,
          (ω p.1 p.2).IsLeftLocallyFinite} =
          ⋂ p : RootIndexed.TreeNode Root ℕ, {ω | (ω p.1 p.2).IsLeftLocallyFinite} by
        ext ω; simp]
      exact MeasurableSet.iInter hms
  have hh := measure_selectedPopulation_terminal_underfill ν capacity roots initial k L hL
    T.select (fun ξ i hi => T.mem_support ξ hi) g hg hLp (fun _ => rfl)
    _ 4 rate hrate (by norm_num) hfirst hsecond hlf hr hcap hinit hstart henvelope
  rw [← stepFieldLaw_mapSteps μ S.restrictStep hF] at hh
  rw [Measure.map_apply] at hh
  · exact hh
  · exact hmap
  · exact (measurableSet_lt ((measurable_of_countable Finset.card).comp
      ((selectedPopulationTotalizedWithCapacity_adapted capacity roots initial id measurable_id id measurable_id k).mono
        (by exact Filtration.le _ _) le_rfl)) measurable_const)
end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
