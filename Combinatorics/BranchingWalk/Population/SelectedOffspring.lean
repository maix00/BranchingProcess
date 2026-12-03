/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Combinatorics.BranchingWalk.Step.Measure.PointMeasure
public import MeasureTheory.Selection.NSelection.CountingMeasure

/-!
# Selected offspring as a position counting measure

## Public declarations

- `Population.selectedOffspringCountingMeasure`: observe the existing first-N
  selection of all present children of a parent-indexed batch. An optional real
  observation `update p x` may also discard a child by returning `none`.
  Ordinary real updates are the `some`-valued case. Absence and multiplicity
  are retained.
- `Population.selectedOffspring_isLowerFiniteBy`: finite updated sublevel
  mass at each finite parent gives a lawful global candidate order.
- `Population.selectedOffspringCountingMeasure_reindex`: finite parent
  bijections preserve selected position measures, without preserving tie order.
- `Population.selectedOffspring_pointMeasure_congr`: parentwise point-measure
  equality preserves the complete offspring measure.
- `Population.measurable_selectedOffspringCountingMeasure`: this observation
  is measurable for countable labels and measurable updates. No finiteness,
  nonempty-offspring or additive-displacement assumption is needed.
- `Population.measurable_selectedOffspringCountingMeasure_with_update`:
  the same statement for a jointly measurable sample-dependent update and batch.

Empty parent states can thus suppress their entire offspring batch without
introducing fictitious zero-position particles. This is a one-step observation
of the existing selector, not a second
branching-process recursion. Its ordered-law invariance belongs to
`Probability.BranchingRandomWalk.Step.Ordering.Selection`.
-/

@[expose] public section

open MeasureTheory Combinatorics.Selection.NSelection
open scoped ENNReal

namespace Combinatorics.Branching.Population

/-- Observe the actual first-N selection of the whole offspring batch as a
position measure. Absence stays absent; no full-capacity repair is used. -/
noncomputable def selectedOffspringCountingMeasure
    {Parent ι Mark : Type*} [LinearOrder (Parent × ι)]
    (N : ℕ) (update : Parent → Mark → Option ℝ) (batch : Parent → Step ι Mark) : Measure ℝ :=
  selectedCountingMeasure N
    (fun (b : Parent → Step ι Mark) (p : Parent × ι) => ((b p.1 p.2).bind (update p.1)).getD 0)
    (fun (b : Parent → Step ι Mark) => {p : Parent × ι | ((b p.1 p.2).bind (update p.1)) ≠ none}) batch

private theorem batchPointMeasure_eq_sum
    {Parent ι Mark : Type*} [MeasurableSpace Mark]
    (update : Parent → Mark → Option ℝ) (batch : Parent → Step ι Mark) :
    Measure.iOptionDiracSum (fun p : Parent × ι => (batch p.1 p.2).bind (update p.1)) =
      Measure.sum (fun p => stepPointMeasure ((batch p).filterMap (update p))) := by
  unfold Measure.iOptionDiracSum stepPointMeasure stepAtomMeasure Step.filterMap
  exact (Measure.sum_sum (fun p i => ((batch p i).bind (update p)).elim 0 Measure.dirac)).symm

/-- Finite updated sublevel mass at each of finitely many parents makes
the entire offspring candidate set lower finite, with arbitrary label ties. -/
theorem selectedOffspring_isLowerFiniteBy
    {Parent ι Mark : Type*} [Fintype Parent] [MeasurableSpace Mark]
    [LinearOrder (Parent × ι)]
    (update : Parent → Mark → Option ℝ) (batch : Parent → Step ι Mark)
    (hfinite : ∀ p a, stepPointMeasure ((batch p).filterMap (update p)) (Set.Iic a) < ∞) :
    IsLowerFiniteBy (fun p : Parent × ι => ((batch p.1 p.2).bind (update p.1)).getD 0)
      {p | ((batch p.1 p.2).bind (update p.1)) ≠ none} := by
  apply isLowerFiniteBy_of_optionalPointMeasure
  intro a
  rw [batchPointMeasure_eq_sum, Measure.sum_apply _ measurableSet_Iic,
    tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun p _ => hfinite p a

/-- Equality of each parent's updated offspring measure gives equality of
the whole candidate measure, including coincident values and absent slots. -/
theorem selectedOffspring_pointMeasure_congr
    {Parent ι κ Mark : Type*} [MeasurableSpace Mark]
    (update : Parent → Mark → Option ℝ) (left : Parent → Step ι Mark) (right : Parent → Step κ Mark)
    (h : ∀ p, stepPointMeasure ((left p).filterMap (update p)) =
      stepPointMeasure ((right p).filterMap (update p))) :
    Measure.iOptionDiracSum (fun p : Parent × ι => (left p.1 p.2).bind (update p.1)) =
      Measure.iOptionDiracSum (fun p : Parent × κ => (right p.1 p.2).bind (update p.1)) := by
  rw [batchPointMeasure_eq_sum, batchPointMeasure_eq_sum]
  congr 1
  funext p
  exact h p

/-- Reindexing a finite parent population bijectively preserves its selected
position measure. Label tie orders need not be preserved. -/
theorem selectedOffspringCountingMeasure_reindex
    {Parent NewParent ι Mark : Type*} [Fintype Parent] [Fintype NewParent]
    [MeasurableSpace Mark] [LinearOrder (Parent × ι)] [LinearOrder (NewParent × ι)]
    (N : ℕ) (update : Parent → Mark → Option ℝ) (batch : Parent → Step ι Mark)
    (e : NewParent ≃ Parent)
    (hfinite : ∀ p a, stepPointMeasure ((batch p).filterMap (update p)) (Set.Iic a) < ∞) :
    selectedOffspringCountingMeasure N (fun p => update (e p)) (fun p => batch (e p)) =
      selectedOffspringCountingMeasure N update batch := by
  let value : Parent × ι → ℝ := fun q => ((batch q.1 q.2).bind (update q.1)).getD 0
  let candidates : Set (Parent × ι) := {q | (batch q.1 q.2).bind (update q.1) ≠ none}
  let f : NewParent × ι ≃ Parent × ι := e.prodCongr (Equiv.refl ι)
  have hspec := selectFirstNFromSetTotalized_spec N
    (fun b (q : Parent × ι) => ((b q.1 q.2).bind (update q.1)).getD 0)
    (fun b => {q : Parent × ι | (b q.1 q.2).bind (update q.1) ≠ none}) batch
    (selectedOffspring_isLowerFiniteBy update batch hfinite)
  have hspec' := selectFirstNFromSetTotalized_spec N
    (fun b (q : NewParent × ι) => ((b q.1 q.2).bind (update (e q.1))).getD 0)
    (fun b => {q : NewParent × ι | (b q.1 q.2).bind (update (e q.1)) ≠ none})
    (fun p => batch (e p))
    (selectedOffspring_isLowerFiniteBy (fun p => update (e p)) (fun p => batch (e p))
      (fun p => hfinite (e p)))
  have hbij : Set.BijOn f {q | (batch (e q.1) q.2).bind (update (e q.1)) ≠ none} candidates := by
    refine ⟨fun _ h => h, f.injective.injOn, ?_⟩
    intro q hq
    refine ⟨f.symm q, ?_, f.apply_symm_apply q⟩
    simpa [f, candidates] using hq
  exact hspec'.countingMeasure_eq_of_bijOn hspec f hbij (fun _ _ => rfl)

/-- Measurability also holds when the update and the offspring batch depend
on the same sample. This is used with a past-measurable parent population. -/
theorem measurable_selectedOffspringCountingMeasure_with_update
    {Ω Parent ι Mark : Type*} [MeasurableSpace Ω] [Countable Parent] [Countable ι]
    [MeasurableSpace Mark] [LinearOrder (Parent × ι)]
    (N : ℕ) (update : Ω → Parent → Mark → Option ℝ)
    (hupdate : ∀ p, Measurable (fun x : Ω × Mark => update x.1 p x.2))
    (batch : Ω → Parent → Step ι Mark) (hbatch : Measurable batch) :
    Measurable (fun ω => selectedOffspringCountingMeasure N (update ω) (batch ω)) := by
  have hm (p : Parent × ι) : Measurable (fun ω => (batch ω p.1 p.2).bind (update ω p.1)) := by
    have hp : Measurable (fun ω : Ω => batch ω p.1) :=
      (measurable_pi_apply p.1).comp hbatch
    have hc : Measurable (fun ω : Ω => batch ω p.1 p.2) :=
      (measurable_pi_apply p.2).comp hp
    have hf : Measurable (fun x : Ω × Mark => update x.1 p.1 x.2) := hupdate p.1
    convert hc.option_elim (g := fun _ => (none : Option ℝ))
      (f := fun ω x => update ω p.1 x) measurable_const hf using 1
    funext ω
    cases batch ω p.1 p.2 <;> rfl
  unfold selectedOffspringCountingMeasure
  apply measurable_selectedCountingMeasure
  · rw [measurable_set_iff]
    intro p
    have hn := hm p measurableSet_option_none
    simpa only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq] using measurableSet_setOfPred.mp hn.compl
  · intro p
    exact (measurable_optionGetD 0).comp (hm p)

/-- Countable labels and measurable updates suffice for this observation. -/
theorem measurable_selectedOffspringCountingMeasure
    {Parent ι Mark : Type*} [Countable Parent] [Countable ι]
    [MeasurableSpace Mark] [LinearOrder (Parent × ι)]
    (N : ℕ) (update : Parent → Mark → Option ℝ) (hupdate : ∀ p, Measurable (update p)) :
    Measurable (selectedOffspringCountingMeasure (ι := ι) N update) :=
  measurable_selectedOffspringCountingMeasure_with_update N (fun _ => update)
    (fun p => (hupdate p).comp measurable_snd) id measurable_id

end Combinatorics.Branching.Population
