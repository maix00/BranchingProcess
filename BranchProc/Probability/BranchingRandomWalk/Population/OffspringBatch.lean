/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Population.SelectedOffspring
public import Mathlib.Probability.Independence.InfinitePi

namespace BranchProc

/-!
# Independent offspring batches with inactive parent coordinates

## Public declarations

- `selectedOffspringCountingMeasure_embed_law`: embed a finite active parent
  set into a larger finite index set. If the update agrees on active indices
  and is `none` elsewhere, independent extra offspring coordinates have no
  effect on the selected position law:
  `((μ ^ NewParent).map selectedOther) = ((μ ^ Parent).map selectedActive)`.
  Updated left sublevels need only be finite μ-a.e. at active parents.
  Empty and under-capacity populations are included, with multiplicity.
- `selectedOffspringPositions_embed_law`: the same identity for the entire
  optional ordered position sequence, including missing ranks.

This integrates unused coordinates of a native product measure. It does not
replace inactive parents by zero-position particles or repair an empty batch.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.Branching.Population
open scoped _root_.ENNReal

private theorem map_batchObservation_embed
    {Parent NewParent ι Mark T : Type*} [Fintype Parent] [Fintype NewParent]
    [MeasurableSpace Mark] [MeasurableSpace T]
    (μ : Measure (Step ι Mark)) [IsProbabilityMeasure μ] (e : Parent ↪ NewParent)
    (observe : (Parent → Step ι Mark) → T) (otherObserve : (NewParent → Step ι Mark) → T)
    (hmeas : Measurable observe)
    (h : ∀ᵐ b ∂Measure.pi (fun _ : NewParent => μ), otherObserve b = observe (fun p => b (e p))) :
    (Measure.pi fun _ : NewParent => μ).map otherObserve =
      (Measure.pi fun _ : Parent => μ).map observe := by
  have hr : Measurable (fun b : NewParent → Step ι Mark => fun p => b (e p)) :=
    Measurable.of_eval fun p => measurable_pi_apply (e p)
  have hprojection : (Measure.pi fun _ : NewParent => μ).map (fun b p => b (e p)) =
      Measure.pi fun _ : Parent => μ := by
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : NewParent => μ) e.injective
  rw [← hprojection, Measure.map_map hmeas hr]
  exact Measure.map_congr h

private theorem selectedOffspring_measure_embed_ae
    {Parent NewParent ι Mark : Type*} [Fintype Parent] [Fintype NewParent]
    [Countable ι] [MeasurableSpace Mark]
    [LinearOrder (Parent × ι)] [LinearOrder (NewParent × ι)]
    (μ : Measure (Step ι Mark)) [IsProbabilityMeasure μ]
    (N : ℕ) (update : Parent → Mark → Option ℝ)
    (otherUpdate : NewParent → Mark → Option ℝ) (e : Parent ↪ NewParent)
    (hmatch : ∀ p x, otherUpdate (e p) x = update p x)
    (hinactive : ∀ q, q ∉ Set.range e → ∀ x, otherUpdate q x = none)
    (hfinite : ∀ p, ∀ᵐ ξ ∂μ, ∀ a,
      stepPointMeasure (ξ.filterMap (update p)) (Set.Iic a) < ∞) :
    ∀ᵐ b ∂Measure.pi (fun _ : NewParent => μ),
      selectedOffspringCountingMeasure N otherUpdate b =
        selectedOffspringCountingMeasure N update (fun p => b (e p)) := by
  have hgood : ∀ᵐ b ∂Measure.pi (fun _ : NewParent => μ), ∀ p a,
      stepPointMeasure ((b (e p)).filterMap (update p)) (Set.Iic a) < ∞ := by
    apply ae_all_iff.mpr
    intro p
    exact (measurePreserving_eval (fun _ : NewParent => μ) (e p)).quasiMeasurePreserving.ae
      (hfinite p)
  filter_upwards [hgood] with b hb
  apply selectedOffspringCountingMeasure_embed N update (fun p => b (e p)) otherUpdate b e
  · intro p i
    cases b (e p) i <;> simp [hmatch]
  · intro q hq i
    cases b q i <;> simp [hinactive q hq]
  · exact hb


/-- Independent unused parent coordinates integrate out of the actual first-N
selected offspring observation. The active parent embedding may change tie order. -/
theorem selectedOffspringCountingMeasure_embed_law
    {Parent NewParent ι Mark : Type*} [Fintype Parent] [Fintype NewParent]
    [Countable ι] [MeasurableSpace Mark]
    [LinearOrder (Parent × ι)] [LinearOrder (NewParent × ι)]
    (μ : Measure (Step ι Mark)) [IsProbabilityMeasure μ]
    (N : ℕ) (update : Parent → Mark → Option ℝ)
    (otherUpdate : NewParent → Mark → Option ℝ)
    (hupdate : ∀ p, Measurable (update p))
    (e : Parent ↪ NewParent)
    (hmatch : ∀ p x, otherUpdate (e p) x = update p x)
    (hinactive : ∀ q, q ∉ Set.range e → ∀ x, otherUpdate q x = none)
    (hfinite : ∀ p, ∀ᵐ ξ ∂μ, ∀ a,
      stepPointMeasure (ξ.filterMap (update p)) (Set.Iic a) < ∞) :
    (Measure.pi fun _ : NewParent => μ).map
        (selectedOffspringCountingMeasure (ι := ι) N otherUpdate) =
      (Measure.pi fun _ : Parent => μ).map
        (selectedOffspringCountingMeasure (ι := ι) N update) := by
  exact map_batchObservation_embed μ e _ _
    (measurable_selectedOffspringCountingMeasure N update hupdate)
    (selectedOffspring_measure_embed_ae μ N update otherUpdate e hmatch hinactive hfinite)

/-- Unused independent parent coordinates also integrate out of the entire
optional sequence of ordered positions, not merely its counting measure. -/
theorem selectedOffspringPositions_embed_law
    {Parent NewParent ι Mark : Type*} [Fintype Parent] [Fintype NewParent]
    [Countable ι] [MeasurableSpace Mark]
    [LinearOrder (Parent × ι)] [LinearOrder (NewParent × ι)]
    (μ : Measure (Step ι Mark)) [IsProbabilityMeasure μ]
    (N : ℕ) (update : Parent → Mark → Option ℝ)
    (otherUpdate : NewParent → Mark → Option ℝ)
    (hupdate : ∀ p, Measurable (update p))
    (e : Parent ↪ NewParent)
    (hmatch : ∀ p x, otherUpdate (e p) x = update p x)
    (hinactive : ∀ q, q ∉ Set.range e → ∀ x, otherUpdate q x = none)
    (hfinite : ∀ p, ∀ᵐ ξ ∂μ, ∀ a,
      stepPointMeasure (ξ.filterMap (update p)) (Set.Iic a) < ∞) :
    (Measure.pi fun _ : NewParent => μ).map
        (selectedOffspringPositions (ι := ι) N otherUpdate) =
      (Measure.pi fun _ : Parent => μ).map
        (selectedOffspringPositions (ι := ι) N update) := by
  apply map_batchObservation_embed μ e _ _
    (measurable_selectedOffspringPositions N update hupdate)
  filter_upwards [selectedOffspring_measure_embed_ae μ N update otherUpdate e hmatch hinactive hfinite]
    with b hb
  exact selectedOffspringPositions_eq_of_countingMeasure N N _ _ _ _ hb

end ProbabilityTheory.BranchingRandomWalk
