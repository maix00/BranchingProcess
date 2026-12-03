module

public import Probability.BranchingRandomWalk.Step.Ordering.Selection
public import Probability.BranchingRandomWalk.Population.Processes.Selected.Transition
public import Probability.BranchingRandomWalk.Population.Processes.Selected.Observation.CountingMeasure
public import MeasureTheory.Selection.NSelection.AtRank
public import Mathlib.Tactic.FunProp

@[expose] public section

open MeasureTheory Combinatorics.Branching Combinatorics.Selection.NSelection
open Combinatorics.Branching.Population ProbabilityTheory.BranchingRandomWalk
open scoped ENNReal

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

#print axioms MeasureTheory.Measure.iOptionDiracSum_apply_eq_encard
#print axioms Combinatorics.Selection.NSelection.isLowerFiniteBy_of_optionalPointMeasure
#print axioms Combinatorics.Selection.NSelection.selectedCountingMeasure_eq_of_optionalPointMeasure
#print axioms Combinatorics.Branching.Population.selectedOffspringCountingMeasure
#print axioms Combinatorics.Branching.Population.measurable_selectedOffspringCountingMeasure_with_update
#print axioms Combinatorics.Branching.Population.measurable_selectedOffspringCountingMeasure
#print axioms ProbabilityTheory.BranchingRandomWalk.StepLaw.selectedOffspringCountingMeasure_law
#print axioms ProbabilityTheory.BranchingRandomWalk.StepLaw.selectedOffspringCountingMeasure_jointLaw
#print axioms ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_batchLaw_on_cell

#print axioms Combinatorics.Branching.Step.filterMap
#print axioms Combinatorics.Branching.Step.filterMap_apply
#print axioms Combinatorics.Branching.Step.filterMap_measurable
#print axioms Combinatorics.Branching.Step.filterMap_some
#print axioms Combinatorics.Branching.stepPointMeasure_filterMap_apply
#print axioms Combinatorics.Branching.stepPointMeasure_filterMap_congr
#print axioms Combinatorics.Branching.Step.isLeftLocallyFinite_iff_pointMeasure_Iic_lt_top
#print axioms Combinatorics.Selection.NSelection.IsFirstNBy.countingMeasure_eq_of_bijOn
#print axioms Combinatorics.Branching.Population.selectedOffspring_isLowerFiniteBy
#print axioms Combinatorics.Branching.Population.selectedOffspring_pointMeasure_congr
#print axioms Combinatorics.Branching.Population.selectedOffspringCountingMeasure_reindex
#print axioms ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_countingMeasure_succ_on_cell
#print axioms Combinatorics.Selection.NSelection.valueAtRankBy?
#print axioms Combinatorics.Selection.NSelection.valueAtRankBy?_eq_none_iff
#print axioms Combinatorics.Selection.NSelection.valueAtRankBy?_eq_of_thresholdCounts
#print axioms Combinatorics.Selection.NSelection.valueAtRankBy?_eq_of_countingMeasure
#print axioms Combinatorics.Selection.NSelection.measurable_valueAtRankBy?
#print axioms MeasureTheory.Measure.measurable_finsetDiracSum

end BranchingProcessTest.OffspringTransition
