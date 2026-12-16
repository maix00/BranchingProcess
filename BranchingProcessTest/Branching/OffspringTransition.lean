module

public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Selection
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.Transition
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.Observation.CountingMeasure
public import BranchProc.MeasureTheory.Selection.NSelection.AtRank
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Ordering
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Capacity
public import Mathlib.Tactic.FunProp

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.BranchProc.Combinatorics.Branching.Population _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open scoped _root_.ENNReal

namespace BranchingProcessTest.OffspringTransition

local instance {α β : Type*} [LinearOrder α] [LinearOrder β] : LinearOrder (α × β) :=
  LinearOrder.lift' toLex toLex.injective

private def rawStep (i : ℕ) : Option ℝ := if i < 2 then some (-(i : ℝ)) else none

private theorem raw_support_finite : (support rawStep).Finite := by
  apply (Finset.finite_toSet (Finset.range 2)).subset
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hn
  obtain ⟨x, hx⟩ := hi
  simp only [rawStep, ite_eq_right hn] at hx
  cases hx

private noncomputable def rawLaw : StepLaw ℕ ℕ ℝ :=
  StepLaw.ranked realPotential (Measure.dirac rawStep) (by
    filter_upwards [ae_eq_dirac (id : Step ℕ ℝ → Step ℕ ℝ)] with ξ hξ
    change ξ = rawStep at hξ
    rw [hξ]
    intro p _
    exact raw_support_finite.subset fun _ h => h.1)

private instance : IsProbabilityMeasure rawLaw.raw := by
  change IsProbabilityMeasure (Measure.dirac rawStep)
  infer_instance

private theorem finite_updated_sublevels (f : ℝ → ℝ) :
    ∀ᵐ ξ ∂rawLaw.raw, ∀ a, stepPointMeasure (ξ.map f) (Set.Iic a) < ∞ := by
  rw [show rawLaw.raw = Measure.dirac rawStep by rfl]
  have hraw : ∀ a, stepPointMeasure (Step.map f rawStep) (Set.Iic a) < ∞ := by
    intro a
    apply lt_of_le_of_lt (measure_mono (Set.subset_univ _))
    rw [stepPointMeasure_univ, Step.childCount_map, Step.childCount]
    exact ENat.toENNReal_lt_top.mpr (Set.encard_lt_top_iff.mpr raw_support_finite)
  filter_upwards [ae_eq_dirac (fun ξ : Step ℕ ℝ =>
    ∀ a, stepPointMeasure (ξ.map f) (Set.Iic a) < ∞)] with ξ hξ
  exact hξ.mpr hraw

-- A nontrivial unsorted law, with arbitrary random parent shift and arbitrary
-- capacity (including zero and below-capacity populations). The joint past
-- state is retained, not just the marginal next-generation measure.
example (ρ : Measure ℝ) (N : ℕ) :
    (ρ.prod (Measure.pi fun _ : Fin 2 => rawLaw.sorted)).map
        (fun xb => (xb.1, selectedOffspringCountingMeasure N
          (fun (p : Fin 2) y => some (xb.1 + y + p.val)) xb.2)) =
      (ρ.prod (Measure.pi fun _ : Fin 2 => rawLaw.raw)).map
        (fun xb => (xb.1, selectedOffspringCountingMeasure N
          (fun (p : Fin 2) y => some (xb.1 + y + p.val)) xb.2)) := by
  apply rawLaw.selectedOffspringCountingMeasure_jointLaw ρ N
    (fun x (p : Fin 2) y => some (x + y + p.val))
  · intro p
    exact measurable_option_some.comp (by fun_prop)
  · filter_upwards [] with x
    intro p
    simpa only [Step.filterMap_some] using finite_updated_sublevels
      (fun y => x + y + p.val)

-- Empty active populations contribute no artificial offspring, for any batch
-- law and any capacity. This uses the same selector as the nonempty case.
example (N : ℕ) (update : Fin 0 → ℝ → Option ℝ) (batch : Fin 0 → Step ℕ ℝ) :
    selectedOffspringCountingMeasure N update batch = 0 := by
  have he : selectFirstNFromSetTotalized N
      (fun b (p : Fin 0 × ℕ) => ((b p.1 p.2).bind (update p.1)).getD 0)
      (fun b => {p | (b p.1 p.2).bind (update p.1) ≠ none}) batch = ∅ := by
    ext p
    exact Fin.elim0 p.1
  simp only [selectedOffspringCountingMeasure, selectedCountingMeasure, he, Finset.sum_empty]

-- Actual empty selected-population cells use the empty product, rather
-- than the repaired full-capacity batch. The past observation can be kept.
example (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ] (N n : ℕ) :
    ((RootIndexed.stepFieldLaw (Root := ℕ) μ).restrict
        (Set.univ ∩ {field | RootIndexed.selectedPopulationTotalized N {0}
          (fun _ => (1 : ℝ)) id id n field = ∅})).map
        (fun field => ((5 : ℝ), fun p : (∅ : Finset (ℕ × List ℕ)) =>
          field p.1.1 p.1.2)) =
      (((RootIndexed.stepFieldLaw (Root := ℕ) μ).restrict
        (Set.univ ∩ {field | RootIndexed.selectedPopulationTotalized N {0}
          (fun _ => (1 : ℝ)) id id n field = ∅})).map (fun _ => (5 : ℝ))).prod
        (Measure.pi fun _ : (∅ : Finset (ℕ × List ℕ)) => μ) := by
  exact RootIndexed.selectedPopulationTotalized_batchLaw_on_cell (Root := ℕ) (α := ℕ) μ N {0}
    (fun _ => (1 : ℝ)) id measurable_id n ∅ (by simp)
    (fun _ => (5 : ℝ)) measurable_const Set.univ MeasurableSet.univ

-- The concrete full-candidate successor is identified with the batch
-- observer, including ties/under-capacity cases for every capacity N.
example (N : ℕ) :
    (∑ q ∈ RootIndexed.selectedPopulationTotalized N ({0} : Finset ℕ)
      (fun _ => (0 : ℝ)) id id 1 (fun _ _ => rawStep),
      Measure.dirac (RootIndexed.observedPositionAtGeneration
        (fun _ : ℕ => (0 : ℝ)) id id 1 (fun _ _ => rawStep) q)) =
    selectedOffspringCountingMeasure N
      (fun (p : RootIndexed.initialPopulation (α := ℕ) ({0} : Finset ℕ)) x =>
        some (RootIndexed.position (fun _ : ℕ => (0 : ℝ)) id
          (fun _ _ => rawStep) p.1.1 p.1.2 + x))
      (fun _ => rawStep) := by
  apply RootIndexed.selectedPopulationTotalized_countingMeasure_succ_on_cell
    N ({0} : Finset ℕ) (fun _ => (0 : ℝ)) 0
    (RootIndexed.initialPopulation ({0} : Finset ℕ)) (fun _ _ => rawStep) rfl
  intro p hp a
  exact raw_support_finite.subset fun _ hi => hi.1

-- An absent update discards every child, even when the original branch is
-- nonempty. It does not create zero-position particles.
example : stepPointMeasure (Step.filterMap (fun _ => (none : Option ℝ)) rawStep) = 0 := by
  ext B hB
  rw [stepPointMeasure_filterMap_apply _ measurable_const _ B hB]
  simp

-- Optional ranks retain absence beyond the actual finite population size.
example (k : ℕ) (hk : 2 ≤ k) :
    valueAtRankBy? (fun _ : Fin 2 => (0 : ℝ)) Finset.univ k = none :=
  (valueAtRankBy?_eq_none_iff _ _ _).2 (by simpa using hk)

private theorem raw_leftFinite : Step.IsLeftLocallyFinite rawStep :=
  fun _ => raw_support_finite.subset (fun _ h => h.1)

private theorem rawLaw_leftFinite : ∀ᵐ ξ ∂rawLaw.raw, ξ.IsLeftLocallyFinite := by
  rw [show rawLaw.raw = Measure.dirac rawStep by rfl]
  filter_upwards [ae_eq_dirac (id : Step ℕ ℝ → Step ℕ ℝ)] with ξ hξ
  change ξ = rawStep at hξ
  simpa only [hξ] using raw_leftFinite

-- One initial particle and capacity two: the entire actual trajectory law,
-- rather than just full-capacity transitions, survives local sorting.
example :
    (RootIndexed.stepFieldLaw (Root := ℕ) rawLaw.sorted).map
        (fun field n => fun i : Fin 2 =>
          RootIndexed.selectedPopulationPositionsByRank 2 {0} (fun _ => 0) n field i.val) =
      (RootIndexed.stepFieldLaw (Root := ℕ) rawLaw.raw).map
        (fun field n => fun i : Fin 2 =>
          RootIndexed.selectedPopulationPositionsByRank 2 {0} (fun _ => 0) n field i.val) :=
  RootIndexed.selectedPopulationPositionsByRank_law_sorted rawLaw rawLaw_leftFinite
    2 {0} (by simp) (fun _ => 0)

-- Zero capacity with an empty initial population is part of the same law,
-- with no repaired branch or nonempty-root premise.
example :
    (RootIndexed.stepFieldLaw (Root := ℕ) rawLaw.sorted).map
        (fun field n => fun i : Fin 0 =>
          RootIndexed.selectedPopulationPositionsByRank 0 ∅ (fun _ => 0) n field i.val) =
      (RootIndexed.stepFieldLaw (Root := ℕ) rawLaw.raw).map
        (fun field n => fun i : Fin 0 =>
          RootIndexed.selectedPopulationPositionsByRank 0 ∅ (fun _ => 0) n field i.val) :=
  RootIndexed.selectedPopulationPositionsByRank_law_sorted rawLaw rawLaw_leftFinite
    0 ∅ (by simp) (fun _ => 0)

-- Extinction is allowed: even the all-empty offspring law realizes the
-- ordinary canonical kernel trajectory, with missing ranks retained.
example :
    (RootIndexed.stepFieldLaw (Root := ℕ) (Measure.dirac (fun _ : ℕ => (none : Option ℝ)))).map
        (fun field n => fun i : Fin 2 =>
          RootIndexed.selectedPopulationPositionsByRank 2 {0} (fun _ => 0) n field i.val) =
      ProbabilityTheory.Kernel.trajMeasure
        (Measure.dirac (fun i : Fin 2 => valueAtRankBy? (fun _ : ℕ => (0 : ℝ)) {0} i.val))
        (ProbabilityTheory.Kernel.historyKernel
          (Selection.NSelection.transitionKernel 2 (Measure.dirac (fun _ : ℕ => (none : Option ℝ))))) := by
  apply RootIndexed.selectedPopulationPositionsByRank_law
  · filter_upwards [ae_eq_dirac (id : Step ℕ ℝ → Step ℕ ℝ)] with ξ hξ
    change ξ = (fun _ : ℕ => (none : Option ℝ)) at hξ
    rw [hξ]
    intro a
    simp [survive, value']
  · simp

private def infiniteStep (i : ℕ) : Option ℝ := some (i : ℝ)

private theorem infinite_leftFinite : Step.IsLeftLocallyFinite infiniteStep := by
  intro a
  obtain ⟨n, hn⟩ := exists_nat_gt a
  apply (Set.finite_Iio n).subset
  intro i hi
  have hia : (i : ℝ) ≤ a := by simpa [infiniteStep, value'] using hi.2
  exact_mod_cast hia.trans_lt hn

private noncomputable def infiniteLaw : StepLaw ℕ ℕ ℝ :=
  StepLaw.ranked realPotential (Measure.dirac infiniteStep) (by
    filter_upwards [ae_eq_dirac (id : Step ℕ ℝ → Step ℕ ℝ)] with ξ hξ
    change ξ = infiniteStep at hξ
    rw [hξ]
    apply isLowerFiniteBy_of_level_finite
    intro a
    simpa [Step.potentialValue', Step.potentialAt?, realPotential, support, survive,
      infiniteStep, value'] using infinite_leftFinite a)

private instance : IsProbabilityMeasure infiniteLaw.raw := by
  change IsProbabilityMeasure (Measure.dirac infiniteStep)
  infer_instance

-- Infinitely many actual children are selected from all slots, never from
-- a front-N truncation of the original presentation.
example :
    (RootIndexed.stepFieldLaw (Root := ℕ) infiniteLaw.sorted).map
        (fun field n => fun i : Fin 2 =>
          RootIndexed.selectedPopulationPositionsByRank 2 {0} (fun _ => 0) n field i.val) =
      (RootIndexed.stepFieldLaw (Root := ℕ) infiniteLaw.raw).map
        (fun field n => fun i : Fin 2 =>
          RootIndexed.selectedPopulationPositionsByRank 2 {0} (fun _ => 0) n field i.val) := by
  apply RootIndexed.selectedPopulationPositionsByRank_law_sorted
  · rw [show infiniteLaw.raw = Measure.dirac infiniteStep by rfl]
    filter_upwards [ae_eq_dirac (id : Step ℕ ℝ → Step ℕ ℝ)] with ξ hξ
    change ξ = infiniteStep at hξ
    simpa only [hξ] using infinite_leftFinite
  · simp

-- The existing scalar endpoint is a measurable projection of the actual
-- position trajectory. Both a one-root initial state and zero capacity are covered.
example (initial : Fin 1 → ℝ) :
    (finiteRootStepFieldLaw rawLaw.sorted 1).map
        (fun field n => RootIndexed.selectedPopulationEndpointWithParameter 1 2 n (initial, field)) =
      (finiteRootStepFieldLaw rawLaw.raw 1).map
        (fun field n => RootIndexed.selectedPopulationEndpointWithParameter 1 2 n (initial, field)) :=
  RootIndexed.endpointTrajectoryLaw_sorted 1 2 rawLaw rawLaw_leftFinite (by decide) initial

example :
    (finiteRootStepFieldLaw rawLaw.sorted 0).map
        (fun field n => RootIndexed.selectedPopulationEndpointWithParameter 0 0 n ((fun _ => 0), field)) =
      (finiteRootStepFieldLaw rawLaw.raw 0).map
        (fun field n => RootIndexed.selectedPopulationEndpointWithParameter 0 0 n ((fun _ => 0), field)) :=
  RootIndexed.endpointTrajectoryLaw_sorted 0 0 rawLaw rawLaw_leftFinite le_rfl (fun _ => 0)

#print axioms BranchProc.MeasureTheory.Measure.iOptionDiracSum_apply_eq_encard
#print axioms BranchProc.Combinatorics.Selection.NSelection.isLowerFiniteBy_of_optionalPointMeasure
#print axioms BranchProc.Combinatorics.Selection.NSelection.selectedCountingMeasure_eq_of_optionalPointMeasure
#print axioms BranchProc.Combinatorics.Branching.Population.selectedOffspringCountingMeasure
#print axioms BranchProc.Combinatorics.Branching.Population.measurable_selectedOffspringCountingMeasure_with_update
#print axioms BranchProc.Combinatorics.Branching.Population.measurable_selectedOffspringCountingMeasure
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.selectedOffspringCountingMeasure_law
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.selectedOffspringCountingMeasure_jointLaw
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_batchLaw_on_cell

#print axioms BranchProc.Combinatorics.Branching.Step.filterMap
#print axioms BranchProc.Combinatorics.Branching.Step.filterMap_apply
#print axioms BranchProc.Combinatorics.Branching.Step.filterMap_measurable
#print axioms BranchProc.Combinatorics.Branching.Step.filterMap_some
#print axioms BranchProc.Combinatorics.Branching.stepPointMeasure_filterMap_apply
#print axioms BranchProc.Combinatorics.Branching.stepPointMeasure_filterMap_congr
#print axioms BranchProc.Combinatorics.Branching.Step.isLeftLocallyFinite_iff_pointMeasure_Iic_lt_top
#print axioms BranchProc.Combinatorics.Selection.NSelection.IsFirstNBy.countingMeasure_eq_of_bijOn
#print axioms BranchProc.Combinatorics.Branching.Population.selectedOffspring_isLowerFiniteBy
#print axioms BranchProc.Combinatorics.Branching.Population.selectedOffspring_pointMeasure_congr
#print axioms BranchProc.Combinatorics.Branching.Population.selectedOffspringCountingMeasure_reindex
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_countingMeasure_succ_on_cell
#print axioms BranchProc.Combinatorics.Selection.NSelection.valueAtRankBy?
#print axioms BranchProc.Combinatorics.Selection.NSelection.valueAtRankBy?_eq_none_iff
#print axioms BranchProc.Combinatorics.Selection.NSelection.valueAtRankBy?_eq_of_thresholdCounts
#print axioms BranchProc.Combinatorics.Selection.NSelection.valueAtRankBy?_eq_of_countingMeasure
#print axioms Combinatorics.Selection.NSelection.measurable_valueAtRankBy?
#print axioms BranchProc.MeasureTheory.Measure.measurable_finsetDiracSum

#print axioms BranchProc.MeasureTheory.Measure.map_prod_pair_eq_of_ae_map_eq
#print axioms BranchProc.Combinatorics.Branching.Population.selectedOffspringCountingMeasure_embed
#print axioms BranchProc.Combinatorics.Branching.Population.selectedOffspringPositions
#print axioms BranchProc.Combinatorics.Branching.Population.selectedOffspringPositions_eq_of_countingMeasure
#print axioms BranchProc.Combinatorics.Branching.Population.measurable_selectedOffspringPositions_with_update
#print axioms BranchProc.Combinatorics.Branching.Population.measurable_selectedOffspringPositions
#print axioms BranchProc.Combinatorics.Branching.Step.IsLeftLocallyFinite.map_add_left
#print axioms BranchProc.Combinatorics.Selection.NSelection.rankByEmbedding
#print axioms BranchProc.Combinatorics.Selection.NSelection.mem_range_rankByEmbedding_iff
#print axioms BranchProc.Combinatorics.Selection.NSelection.valueAtRankBy?_rankByEmbedding
#print axioms Combinatorics.Selection.NSelection.selectedValueAtRank?
#print axioms Combinatorics.Selection.NSelection.selectedValueAtRank?_eq_of_countingMeasure
#print axioms Combinatorics.Selection.NSelection.measurable_selectedValueAtRank?
#print axioms BranchProc.Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_card_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_card_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalizedWithCapacity_card_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalizedWithCapacity_adapted
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalizedWithCapacity_succ_subset
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalizedWithCapacity_depth
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.selectedBRWPopulationTotalizedWithCapacityCausalPopulation_finiteSlices
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.selectedPopulationWithCapacityCoupling_of_le_const_ae
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalizedWithCapacity_succ_spec
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalizedWithCapacity_updateGeneration_of_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalizedWithCapacity_admissible_ae_of_leftLocallyFinite
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Coupling.RootIndexed.selectedPopulationTotalizedWithCapacity_rankInstalledField_measurable_of_lt
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.rankInstalledField_totalizedSelectedPopulationWithCapacity_filtration_measurable
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.rankInstalledField_totalizedSelectedPopulationWithCapacity_measurable_law
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.rankInstalledField_causalPopulationWithCapacity_measurable_law
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.restartedRealPositionSelectedBRWFieldWithCapacity
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.restartedRealPositionSelectedBRWPopulationWithCapacity
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity_eq_stage
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.restartedRealPositionTrajectoryFieldWithCapacity_measurable_law
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.restartedRealPositionComparisonWithCapacity_ae
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.selectedPopulationWithCapacityCoupling_of_le_ae
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.selectedOffspringPositions_law
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.selectedOffspringPositions_jointLaw
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.selectedOffspringCountingMeasure_embed_law
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.selectedOffspringPositions_embed_law
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.transitionKernel
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.transitionKernel_isMarkovKernel
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.transitionKernel_apply
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.transitionKernel_sorted
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.transitionKernel_eq_activeBatch
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationPositionsByRank
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationPositionsByRank_zero
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationPositionsByRank_adapted
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationPositionsByRank_measurable
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationPositionsByRank_succ_on_cell
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationPositionsByRank_transition_on_cell
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationPositionsByRank_transition
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationPositionsByRank_law
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationPositionsByRank_law_sorted

#print axioms BranchProc.Combinatorics.Selection.NSelection.valueAtRankBy?_getD_zero
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationEndpointWithParameter_eq_rankZero
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.endpointTrajectoryLaw_sorted

end BranchingProcessTest.OffspringTransition

#print axioms BranchProc.Combinatorics.Selection.NSelection.isFirstNBy_of_finite_sublevel
#print axioms BranchProc.Combinatorics.Selection.NSelection.measurable_selectFirstNFromSetTotalized_of_measurable_capacity
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalizedWithAdaptedCapacity_adapted
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.restartedRealPositionComparisonWithCapacityThroughHorizon_ae

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalizedWithAdaptedCapacity_admissible_ae_of_leftLocallyFinite
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalizedWithAdaptedCapacity_succ_spec_ae_of_leftLocallyFinite
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.selectedPopulationWithAdaptedCapacityCouplingThroughHorizon_ae
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.adaptedTargetField
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.adaptedTargetComparisonThroughHorizon_ae
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.adaptedTargetTrajectoryField
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.adaptedTargetTrajectoryField_eq_stage
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.adaptedTargetField_measurable_law
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.adaptedTargetTrajectoryField_measurable_law
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.selectedBRWPopulationTotalizedWithAdaptedCapacityCausalPopulation
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.selectedBRWPopulationTotalizedWithAdaptedCapacityCausalPopulation_finiteSlices
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.rankInstalledField_adaptedTargetPopulation_measurable_law
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedBy_threshold_eq_selectedPopulationTotalizedWithCapacity

#print axioms BranchProc.Combinatorics.Selection.NSelection.isFirstNBy_of_finite_lowerPredicate
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedBy_eq_selectedPopulationTotalizedWithCapacity_of_lowerPredicate
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.CausalPopulation.selectedBy_card_adapted
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.RootIndexed.populationCouplingThroughHorizon_of_ae_selectedRepresentation
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.childrenAtGeneration_threshold_finite_of_leftLocallyFinite
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.generationLeftFinite_measurable
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.locallyFinitePositionSublevel
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.locallyFinitePositionSublevel_finite
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.locallyFinitePositionSublevel_adapted
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.locallyFinitePositionSublevel_lower
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.locallyFinitePositionSublevel_eq_selectedPopulation_ae
