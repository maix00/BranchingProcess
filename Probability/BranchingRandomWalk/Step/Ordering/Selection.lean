/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.BranchingRandomWalk.Step.Ordering.Law
public import Combinatorics.BranchingWalk.Population.SelectedOffspring
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Selection of a fresh offspring batch is invariant under local ordering

## Public declarations

- `StepLaw.selectedOffspringCountingMeasure_law`: for finitely many parents,
  raw and ordered independent offspring batches have identical selected
  position laws when raw updated position sublevels have finite mass a.s.
  This includes ties, empty batches, under-capacity selection and infinite
  offspring. It is a one-generation law identity, not an assertion that
  sorting at unchanged addresses preserves a realized tree or its trajectory.
- `StepLaw.selectedOffspringCountingMeasure_jointLaw`: the same law identity
  jointly with any random past state and jointly measurable update; the state
  law may be an unnormalized cell restriction. No conditional-distribution
  existence assumption is required.
-/

@[expose] public section

open MeasureTheory Combinatorics.Branching Combinatorics.Selection.NSelection
open Combinatorics.Branching.Population
open scoped ENNReal

namespace ProbabilityTheory.BranchingRandomWalk

private theorem batchPointMeasure_eq_sum
    {Parent ι Mark : Type*} [MeasurableSpace Mark]
    (update : Parent → Mark → ℝ) (batch : Parent → Step ι Mark) :
    Measure.iOptionDiracSum (fun p : Parent × ι => (batch p.1 p.2).map (update p.1)) =
      Measure.sum (fun p => stepPointMeasure ((batch p).map (update p))) := by
  unfold Measure.iOptionDiracSum stepPointMeasure stepAtomMeasure Step.map
  exact (Measure.sum_sum (fun p i => ((batch p i).map (update p)).elim 0 Measure.dirac)).symm

private theorem optional_lowerFinite_of_sum
    {Parent ι Mark : Type*} [Fintype Parent] [MeasurableSpace Mark]
    [LinearOrder (Parent × ι)]
    (update : Parent → Mark → ℝ) (batch : Parent → Step ι Mark)
    (hfinite : ∀ p a, stepPointMeasure ((batch p).map (update p)) (Set.Iic a) < ∞) :
    IsLowerFiniteBy (fun p : Parent × ι => ((batch p.1 p.2).map (update p.1)).getD 0)
      {p | ((batch p.1 p.2).map (update p.1)) ≠ none} := by
  apply isLowerFiniteBy_of_optionalPointMeasure
  intro a
  rw [batchPointMeasure_eq_sum, Measure.sum_apply _ measurableSet_Iic,
    tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun p _ => hfinite p a

/-- Local ordering preserves a finite-parent selection transition law.
Only finite updated sublevel mass is required; it is independent of boundary
normalization, nonempty offspring, and any integrability needed for speeds. -/
theorem StepLaw.selectedOffspringCountingMeasure_law
    {Parent ι κ Mark : Type*} [Fintype Parent] [Countable ι] [Countable κ]
    [MeasurableSpace Mark] [LT κ]
    [LinearOrder (Parent × ι)] [LinearOrder (Parent × κ)]
    (L : StepLaw ι κ Mark) [IsProbabilityMeasure L.raw]
    (N : ℕ) (update : Parent → Mark → ℝ) (hupdate : ∀ p, Measurable (update p))
    (hfinite : ∀ p, ∀ᵐ ξ ∂L.raw, ∀ a,
      stepPointMeasure (ξ.map (update p)) (Set.Iic a) < ∞) :
    (Measure.pi fun _ : Parent => L.sorted).map (selectedOffspringCountingMeasure N update) =
      (Measure.pi fun _ : Parent => L.raw).map (selectedOffspringCountingMeasure N update) := by
  let T : (Parent → Step ι Mark) → Parent → Step κ Mark :=
    fun batch p => L.ordering (batch p)
  have hT : Measurable T := Measurable.of_eval fun p =>
    L.ordering.measurable_ordered.comp (measurable_pi_apply p)
  have hpush : (Measure.pi fun _ : Parent => L.raw).map T =
      Measure.pi fun _ : Parent => L.sorted :=
    Measure.pi_map_pi (fun _ => L.ordering.measurable_ordered.aemeasurable)
  rw [← hpush, Measure.map_map (measurable_selectedOffspringCountingMeasure N update hupdate) hT]
  apply Measure.map_congr
  have hgood : ∀ᵐ batch ∂Measure.pi (fun _ : Parent => L.raw),
      ∀ p, batch p ∈ L.ordering.domain ∧ ∀ a,
        stepPointMeasure ((batch p).map (update p)) (Set.Iic a) < ∞ := by
    apply ae_all_iff.mpr
    intro p
    exact (measurePreserving_eval (fun _ : Parent => L.raw) p).quasiMeasurePreserving.ae
      (L.ae_domain.and (hfinite p))
  filter_upwards [hgood] with batch hb
  have hmeasure p : stepPointMeasure ((T batch p).map (update p)) =
      stepPointMeasure ((batch p).map (update p)) := by
    rw [stepPointMeasure_map _ (hupdate p), stepPointMeasure_map _ (hupdate p)]
    rw [L.sorted_pointMeasure _ (hb p).1]
  have h := selectedCountingMeasure_eq_of_optionalPointMeasure N _ _
    (optional_lowerFinite_of_sum update (T batch) (by
      intro p a
      rw [hmeasure p]
      exact (hb p).2 a))
    (optional_lowerFinite_of_sum update batch (fun p => (hb p).2)) (by
      rw [batchPointMeasure_eq_sum, batchPointMeasure_eq_sum]
      congr 1
      funext p
      exact hmeasure p)
  simpa only [selectedOffspringCountingMeasure, selectedCountingMeasure,
    selectFirstNFromSetTotalized, Function.comp_apply] using h

private theorem measurable_jointSelectedOffspring
    {State Parent Label Mark : Type*} [MeasurableSpace State]
    [Countable Parent] [Countable Label] [MeasurableSpace Mark]
    [LinearOrder (Parent × Label)] (N : ℕ) (update : State → Parent → Mark → ℝ)
    (hupdate : ∀ p, Measurable (fun x : State × Mark => update x.1 p x.2)) :
    Measurable (fun xb : State × (Parent → Step Label Mark) =>
      (xb.1, selectedOffspringCountingMeasure N (update xb.1) xb.2)) := by
  apply measurable_fst.prodMk
  apply measurable_selectedOffspringCountingMeasure_with_update
  · intro p
    exact (hupdate p).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  · exact measurable_snd

/-- The common transition law remains valid jointly with a random past
state, for an arbitrary state law. This is the conditional-kernel identity
needed before iterating transitions, rather than merely a fixed-state marginal. -/
theorem StepLaw.selectedOffspringCountingMeasure_jointLaw
    {State Parent ι κ Mark : Type*} [MeasurableSpace State]
    [Fintype Parent] [Countable ι] [Countable κ] [MeasurableSpace Mark] [LT κ]
    [LinearOrder (Parent × ι)] [LinearOrder (Parent × κ)]
    (L : StepLaw ι κ Mark) [IsProbabilityMeasure L.raw]
    (ρ : Measure State) (N : ℕ) (update : State → Parent → Mark → ℝ)
    (hupdate : ∀ p, Measurable (fun x : State × Mark => update x.1 p x.2))
    (hfinite : ∀ᵐ x ∂ρ, ∀ p, ∀ᵐ ξ ∂L.raw, ∀ a,
      stepPointMeasure (ξ.map (update x p)) (Set.Iic a) < ∞) :
    (ρ.prod (Measure.pi fun _ : Parent => L.sorted)).map
        (fun xb => (xb.1, selectedOffspringCountingMeasure N (update xb.1) xb.2)) =
      (ρ.prod (Measure.pi fun _ : Parent => L.raw)).map
        (fun xb => (xb.1, selectedOffspringCountingMeasure N (update xb.1) xb.2)) := by
  have hmRaw := measurable_jointSelectedOffspring (Label := ι) N update hupdate
  have hmSorted := measurable_jointSelectedOffspring (Label := κ) N update hupdate
  ext B hB
  rw [Measure.map_apply hmSorted hB, Measure.map_apply hmRaw hB,
    Measure.prod_apply (hmSorted hB), Measure.prod_apply (hmRaw hB)]
  apply lintegral_congr_ae
  filter_upwards [hfinite] with x hfinite_x
  have hup p : Measurable (update x p) := (hupdate p).comp measurable_prodMk_left
  have h := L.selectedOffspringCountingMeasure_law N (update x) hup hfinite_x
  have hsection := hB.preimage (measurable_prodMk_left (x := x))
  have heval := congrArg (fun ν : Measure (Measure ℝ) => ν (Prod.mk x ⁻¹' B)) h
  rw [Measure.map_apply (measurable_selectedOffspringCountingMeasure N (update x) hup) hsection,
    Measure.map_apply (measurable_selectedOffspringCountingMeasure N (update x) hup) hsection] at heval
  exact heval

end ProbabilityTheory.BranchingRandomWalk
