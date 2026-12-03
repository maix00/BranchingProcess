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
  selection of all present children of a parent-indexed batch, using arbitrary
  real update functions `update p x`. Absence and repeated values are retained.
- `Population.measurable_selectedOffspringCountingMeasure`: this observation
  is measurable for countable labels and measurable updates. No finiteness,
  nonempty-offspring or additive-displacement assumption is needed.
- `Population.measurable_selectedOffspringCountingMeasure_with_update`:
  the same statement for a jointly measurable sample-dependent update and batch.

This is a one-step observation of the existing selector, not a second
branching-process recursion. Its ordered-law invariance belongs to
`Probability.BranchingRandomWalk.Step.Ordering.Selection`.
-/

@[expose] public section

open MeasureTheory Combinatorics.Selection.NSelection

namespace Combinatorics.Branching.Population

/-- Observe the actual first-N selection of the whole offspring batch as a
position measure. Absence stays absent; no full-capacity repair is used. -/
noncomputable def selectedOffspringCountingMeasure
    {Parent ι Mark : Type*} [LinearOrder (Parent × ι)]
    (N : ℕ) (update : Parent → Mark → ℝ) (batch : Parent → Step ι Mark) : Measure ℝ :=
  selectedCountingMeasure N
    (fun (b : Parent → Step ι Mark) (p : Parent × ι) => ((b p.1 p.2).map (update p.1)).getD 0)
    (fun (b : Parent → Step ι Mark) => {p : Parent × ι | ((b p.1 p.2).map (update p.1)) ≠ none}) batch

/-- Measurability also holds when the update and the offspring batch depend
on the same sample. This is used with a past-measurable parent population. -/
theorem measurable_selectedOffspringCountingMeasure_with_update
    {Ω Parent ι Mark : Type*} [MeasurableSpace Ω] [Countable Parent] [Countable ι]
    [MeasurableSpace Mark] [LinearOrder (Parent × ι)]
    (N : ℕ) (update : Ω → Parent → Mark → ℝ)
    (hupdate : ∀ p, Measurable (fun x : Ω × Mark => update x.1 p x.2))
    (batch : Ω → Parent → Step ι Mark) (hbatch : Measurable batch) :
    Measurable (fun ω => selectedOffspringCountingMeasure N (update ω) (batch ω)) := by
  have hm (p : Parent × ι) : Measurable (fun ω => (batch ω p.1 p.2).map (update ω p.1)) := by
    have hp : Measurable (fun ω : Ω => batch ω p.1) :=
      (measurable_pi_apply p.1).comp hbatch
    have hc : Measurable (fun ω : Ω => batch ω p.1 p.2) :=
      (measurable_pi_apply p.2).comp hp
    have hf : Measurable (fun x : Ω × Mark => some (update x.1 p.1 x.2)) :=
      measurable_option_some.comp (hupdate p.1)
    convert hc.option_elim (g := fun _ => (none : Option ℝ))
      (f := fun ω x => some (update ω p.1 x)) measurable_const hf using 1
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
    (N : ℕ) (update : Parent → Mark → ℝ) (hupdate : ∀ p, Measurable (update p)) :
    Measurable (selectedOffspringCountingMeasure (ι := ι) N update) :=
  measurable_selectedOffspringCountingMeasure_with_update N (fun _ => update)
    (fun p => (hupdate p).comp measurable_snd) id measurable_id

end Combinatorics.Branching.Population
