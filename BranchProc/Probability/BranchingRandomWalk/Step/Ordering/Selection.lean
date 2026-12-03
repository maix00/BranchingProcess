/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Law
public import BranchProc.Combinatorics.BranchingWalk.Population.SelectedOffspring
public import Mathlib.MeasureTheory.Constructions.Pi
public import BranchProc.MeasureTheory.Measure.Prod

namespace BranchProc

/-!
# Selection of a fresh offspring batch is invariant under local ordering

## Public declarations

- `StepLaw.selectedOffspringCountingMeasure_law`: for finitely many parents,
  raw and ordered independent offspring batches have identical selected
  position laws when raw updated position sublevels have finite mass a.s.
  This includes ties, empty batches, under-capacity selection and infinite
  offspring. It is a one-generation law identity, not an assertion that
  sorting at unchanged addresses preserves a realized tree or its trajectory.
- `StepLaw.selectedOffspringPositions_law` and
  `StepLaw.selectedOffspringPositions_jointLaw`: the same invariance for the
  entire optional rank sequence, including missing ranks and multiplicities.
- `StepLaw.selectedOffspringCountingMeasure_jointLaw`: the same law identity
  jointly with any random past state and jointly measurable update; the state
  law may be an unnormalized cell restriction. No conditional-distribution
  existence assumption is required.
-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.BranchProc.Combinatorics.Branching.Population
open scoped _root_.ENNReal

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

private theorem selectedOffspring_measure_ae
    {Parent ι κ Mark : Type*} [Fintype Parent] [Countable ι] [Countable κ]
    [MeasurableSpace Mark] [LT κ]
    [LinearOrder (Parent × ι)] [LinearOrder (Parent × κ)]
    (L : StepLaw ι κ Mark) [IsProbabilityMeasure L.raw]
    (N : ℕ) (update : Parent → Mark → Option ℝ) (hupdate : ∀ p, Measurable (update p))
    (hfinite : ∀ p, ∀ᵐ ξ ∂L.raw, ∀ a,
      stepPointMeasure (ξ.filterMap (update p)) (Set.Iic a) < ∞) :
    ∀ᵐ batch ∂Measure.pi (fun _ : Parent => L.raw),
      selectedOffspringCountingMeasure N update (fun p => L.ordering (batch p)) =
        selectedOffspringCountingMeasure N update batch := by
  let T : (Parent → Step ι Mark) → Parent → Step κ Mark := fun batch p => L.ordering (batch p)
  have hgood : ∀ᵐ batch ∂Measure.pi (fun _ : Parent => L.raw),
      ∀ p, batch p ∈ L.ordering.domain ∧ ∀ a,
        stepPointMeasure ((batch p).filterMap (update p)) (Set.Iic a) < ∞ := by
    apply ae_all_iff.mpr
    intro p
    exact (measurePreserving_eval (fun _ : Parent => L.raw) p).quasiMeasurePreserving.ae
      (L.ae_domain.and (hfinite p))
  filter_upwards [hgood] with batch hb
  have hmeasure p : stepPointMeasure ((T batch p).filterMap (update p)) =
      stepPointMeasure ((batch p).filterMap (update p)) := by
    exact stepPointMeasure_filterMap_congr _ (hupdate p)
      (L.sorted_pointMeasure _ (hb p).1)
  have h := selectedCountingMeasure_eq_of_optionalPointMeasure N _ _
    (selectedOffspring_isLowerFiniteBy update (T batch) (by
      intro p a
      rw [hmeasure p]
      exact (hb p).2 a))
    (selectedOffspring_isLowerFiniteBy update batch (fun p => (hb p).2)) (by
      exact selectedOffspring_pointMeasure_congr update (T batch) batch hmeasure)
  simpa only [selectedOffspringCountingMeasure, selectedCountingMeasure,
    selectFirstNFromSetTotalized, Function.comp_apply] using h


/-- Local ordering preserves a finite-parent selection transition law.
Only finite updated sublevel mass is required; it is independent of boundary
normalization, nonempty offspring, and any integrability needed for speeds. -/
theorem StepLaw.selectedOffspringCountingMeasure_law
    {Parent ι κ Mark : Type*} [Fintype Parent] [Countable ι] [Countable κ]
    [MeasurableSpace Mark] [LT κ]
    [LinearOrder (Parent × ι)] [LinearOrder (Parent × κ)]
    (L : StepLaw ι κ Mark) [IsProbabilityMeasure L.raw]
    (N : ℕ) (update : Parent → Mark → Option ℝ) (hupdate : ∀ p, Measurable (update p))
    (hfinite : ∀ p, ∀ᵐ ξ ∂L.raw, ∀ a,
      stepPointMeasure (ξ.filterMap (update p)) (Set.Iic a) < ∞) :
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
  exact selectedOffspring_measure_ae L N update hupdate hfinite

private theorem measurable_countingMeasure_withState
    {State Parent Label Mark : Type*} [MeasurableSpace State]
    [Countable Parent] [Countable Label] [MeasurableSpace Mark]
    [LinearOrder (Parent × Label)] (N : ℕ) (update : State → Parent → Mark → Option ℝ)
    (hupdate : ∀ p, Measurable (fun x : State × Mark => update x.1 p x.2)) :
    Measurable (fun xb : State × (Parent → Step Label Mark) =>
      selectedOffspringCountingMeasure N (update xb.1) xb.2) := by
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
    (ρ : Measure State) (N : ℕ) (update : State → Parent → Mark → Option ℝ)
    (hupdate : ∀ p, Measurable (fun x : State × Mark => update x.1 p x.2))
    (hfinite : ∀ᵐ x ∂ρ, ∀ p, ∀ᵐ ξ ∂L.raw, ∀ a,
      stepPointMeasure (ξ.filterMap (update x p)) (Set.Iic a) < ∞) :
    (ρ.prod (Measure.pi fun _ : Parent => L.sorted)).map
        (fun xb => (xb.1, selectedOffspringCountingMeasure N (update xb.1) xb.2)) =
      (ρ.prod (Measure.pi fun _ : Parent => L.raw)).map
        (fun xb => (xb.1, selectedOffspringCountingMeasure N (update xb.1) xb.2)) := by
  apply Measure.map_prod_pair_eq_of_ae_map_eq ρ _ _ _ _
    (measurable_countingMeasure_withState (Label := κ) N update hupdate)
    (measurable_countingMeasure_withState (Label := ι) N update hupdate)
  filter_upwards [hfinite] with x hx
  exact L.selectedOffspringCountingMeasure_law N (update x)
    (fun p => (hupdate p).comp measurable_prodMk_left) hx

/-- Local sorting preserves the law of the entire optional position sequence,
not merely a single endpoint or a full-capacity repaired state. -/
theorem StepLaw.selectedOffspringPositions_law
    {Parent ι κ Mark : Type*} [Fintype Parent] [Countable ι] [Countable κ]
    [MeasurableSpace Mark] [LT κ]
    [LinearOrder (Parent × ι)] [LinearOrder (Parent × κ)]
    (L : StepLaw ι κ Mark) [IsProbabilityMeasure L.raw]
    (N : ℕ) (update : Parent → Mark → Option ℝ) (hupdate : ∀ p, Measurable (update p))
    (hfinite : ∀ p, ∀ᵐ ξ ∂L.raw, ∀ a,
      stepPointMeasure (ξ.filterMap (update p)) (Set.Iic a) < ∞) :
    (Measure.pi fun _ : Parent => L.sorted).map (selectedOffspringPositions N update) =
      (Measure.pi fun _ : Parent => L.raw).map (selectedOffspringPositions N update) := by
  let T : (Parent → Step ι Mark) → Parent → Step κ Mark := fun batch p => L.ordering (batch p)
  have hT : Measurable T := Measurable.of_eval fun p =>
    L.ordering.measurable_ordered.comp (measurable_pi_apply p)
  have hpush : (Measure.pi fun _ : Parent => L.raw).map T =
      Measure.pi fun _ : Parent => L.sorted :=
    Measure.pi_map_pi (fun _ => L.ordering.measurable_ordered.aemeasurable)
  rw [← hpush, Measure.map_map (measurable_selectedOffspringPositions N update hupdate) hT]
  apply Measure.map_congr
  filter_upwards [selectedOffspring_measure_ae L N update hupdate hfinite] with batch hb
  exact selectedOffspringPositions_eq_of_countingMeasure N N _ _ _ _ hb

/-- The entire optional rank-sequence law remains unchanged jointly with
an arbitrary random past state. The state measure need not be finite. -/
theorem StepLaw.selectedOffspringPositions_jointLaw
    {State Parent ι κ Mark : Type*} [MeasurableSpace State]
    [Fintype Parent] [Countable ι] [Countable κ] [MeasurableSpace Mark] [LT κ]
    [LinearOrder (Parent × ι)] [LinearOrder (Parent × κ)]
    (L : StepLaw ι κ Mark) [IsProbabilityMeasure L.raw]
    (ρ : Measure State) (N : ℕ) (update : State → Parent → Mark → Option ℝ)
    (hupdate : ∀ p, Measurable (fun x : State × Mark => update x.1 p x.2))
    (hfinite : ∀ᵐ x ∂ρ, ∀ p, ∀ᵐ ξ ∂L.raw, ∀ a,
      stepPointMeasure (ξ.filterMap (update x p)) (Set.Iic a) < ∞) :
    (ρ.prod (Measure.pi fun _ : Parent => L.sorted)).map
        (fun xb => (xb.1, selectedOffspringPositions N (update xb.1) xb.2)) =
      (ρ.prod (Measure.pi fun _ : Parent => L.raw)).map
        (fun xb => (xb.1, selectedOffspringPositions N (update xb.1) xb.2)) := by
  apply Measure.map_prod_pair_eq_of_ae_map_eq ρ _ _ _ _
  · apply measurable_selectedOffspringPositions_with_update
    · intro p
      exact (hupdate p).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    · exact measurable_snd
  · apply measurable_selectedOffspringPositions_with_update
    · intro p
      exact (hupdate p).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    · exact measurable_snd
  · filter_upwards [hfinite] with x hx
    exact L.selectedOffspringPositions_law N (update x)
      (fun p => (hupdate p).comp measurable_prodMk_left) hx

end ProbabilityTheory.BranchingRandomWalk
