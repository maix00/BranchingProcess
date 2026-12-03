/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Step.Basic
public import BranchProc.Combinatorics.BranchingWalk.Step.Count
public import BranchProc.Combinatorics.BranchingWalk.Step.Measurability
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import BranchProc.MeasureTheory.Measure.Algebra.DiracSum

namespace BranchProc

/-!
# Dirac sums of a branching step

An absent slot contributes nothing and a survive slot contributes the Dirac
mass at its mark, so a step induces a counting measure on mark space. This is
the `Step` instance of `BranchProc.MeasureTheory.Measure.iOptionDiracSum`; it is
deterministic and carries no probability measure, filtration, or sample space.

Measurability of this observation under a random step lives in
`Probability/BranchingRandomWalk/Step/`.

## Public declarations

The step point measure is the sum of the atoms of its present slots. Its
evaluation counts marked slots with multiplicity, and its total mass is the
extended child count:

\[
\operatorname{stepPointMeasure}(\xi)
=\operatorname{Measure.sum}_{i\in I}\operatorname{stepAtomMeasure}(\xi,i),
\qquad
\operatorname{stepPointMeasure}(\xi)(A)
=\sum_{i\in I}\mathbf{1}_{\{\exists x,\ \xi(i)=\operatorname{some}(x)\land x\in A\}},
\]
\[
\operatorname{stepPointMeasure}(\xi)(X)
=\operatorname{childCount}(\xi)
=\operatorname{encard}(\operatorname{support}(\xi)).
\]

- `stepAtomMeasure ξ i` is the Dirac measure at the mark in slot `i`, or
  zero when that slot is absent; `stepPointMeasure ξ` is the sum of these
  measures over all slots.
- `stepPointMeasure_eq_iOptionDiracSum` identifies this sum with
  `Measure.iOptionDiracSum ξ`, and `stepPointMeasure_isIntegerValued` proves
  integer-valuedness, including coincident marks.
- `stepAtomMeasure_apply` evaluates on a measurable `s` as `1` when the slot
  has a mark in `s`, and `0` otherwise; `stepPointMeasure_apply` sums these
  values over slots. `stepAtomMeasure_univ` gives the mass of one slot.
- `stepAtomMeasure_measurable` and `stepPointMeasure_measurable` prove
  measurability of these observations, with countable slots for the latter.
- `stepPointMeasure_filterMap_apply` evaluates partial mark images;
  `stepPointMeasure_filterMap_congr` preserves equality through any measurable
  partial mark map, including the map discarding all children.
- `stepPointMeasure_map` states
  `stepPointMeasure (ξ.map f) = (stepPointMeasure ξ).map f` for measurable
  `f`; `stepPointMeasure_univ` identifies total mass with `ξ.childCount`.
-/

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open _root_.Classical
open scoped _root_.ENNReal

@[expose] public section

namespace Combinatorics

namespace Branching

/-- The Dirac mass of a survive slot, and zero for an absent slot. -/
noncomputable def stepAtomMeasure {ι X : Type*} [MeasurableSpace X]
    (ξ : Step ι X) (i : ι) : Measure X :=
  (ξ i).elim 0 Measure.dirac

/-- The point measure obtained by summing the atoms of a branching step. It is
the Dirac sum over the survive slots. -/
noncomputable def stepPointMeasure {ι X : Type*} [MeasurableSpace X]
    (ξ : Step ι X) : Measure X :=
  Measure.sum (stepAtomMeasure ξ)

theorem stepPointMeasure_eq_iOptionDiracSum {ι X : Type*} [MeasurableSpace X]
    (ξ : Step ι X) :
  stepPointMeasure ξ = Measure.iOptionDiracSum ξ :=
  rfl

/-- Every point measure obtained from a branching step is integer-valued,
including when child marks coincide. -/
theorem stepPointMeasure_isIntegerValued {ι X : Type*} [MeasurableSpace X]
    (ξ : Step ι X) : Measure.IsIntegerValued (stepPointMeasure ξ) := by
  rw [stepPointMeasure_eq_iOptionDiracSum]
  exact Measure.iOptionDiracSum_isIntegerValued ξ

theorem stepAtomMeasure_apply {ι X : Type*} [MeasurableSpace X]
    (ξ : Step ι X) (i : ι) (s : Set X) (hs : MeasurableSet s) :
    stepAtomMeasure ξ i s =
      match ξ i with
      | some x => if x ∈ s then 1 else 0
      | none => 0 := by
  cases h : ξ i <;>
    simp [stepAtomMeasure, h, Measure.dirac_apply' _ hs, Set.indicator_apply]

theorem stepAtomMeasure_univ {ι X : Type*} [MeasurableSpace X]
    (ξ : Step ι X) (i : ι) :
    stepAtomMeasure ξ i Set.univ =
      if survive ξ i then 1 else 0 := by
  cases h : ξ i <;>
    simp [stepAtomMeasure, survive, h]

theorem stepPointMeasure_apply {ι X : Type*} [MeasurableSpace X]
    (ξ : Step ι X) (s : Set X) (hs : MeasurableSet s) :
    stepPointMeasure ξ s =
      ∑' i : ι, match ξ i with
        | some x => if x ∈ s then 1 else 0
        | none => 0 := by
  rw [stepPointMeasure, Measure.sum_apply _ hs]
  exact tsum_congr (fun i => stepAtomMeasure_apply ξ i s hs)

/-- The Dirac mass of a slot is a measurable function of the step: it is the Dirac mass at the slot's value
where the slot is survive, and the zero measure where it is not. -/
theorem stepAtomMeasure_measurable {ι X : Type*} [MeasurableSpace X] (i : ι) :
    Measurable (fun ξ : Step ι X => stepAtomMeasure ξ i) :=
  (Measure.measurable_option_dirac).comp (measurable_pi_apply i)

/-- The point measure of a step is a measurable function of the step. -/
theorem stepPointMeasure_measurable {ι X : Type*} [Countable ι] [MeasurableSpace X] :
    Measurable (fun ξ : Step ι X => stepPointMeasure ξ) := by
  change Measurable (Measure.iOptionDiracSum : (Step ι X) → Measure X)
  exact Measure.iOptionDiracSum_measurable

/-- A partial mark map counts precisely the raw marks whose images lie in
`some '' s`; this includes maps which discard every child. -/
theorem stepPointMeasure_filterMap_apply {ι X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (f : X → Option Y) (hf : Measurable f) (ξ : Step ι X)
    (s : Set Y) (hs : MeasurableSet s) :
    stepPointMeasure (ξ.filterMap f) s = stepPointMeasure ξ (f ⁻¹' (some '' s)) := by
  rw [stepPointMeasure_apply _ s hs,
    stepPointMeasure_apply _ _ (hf (measurableSet_option_some_image hs))]
  apply tsum_congr
  intro i
  cases h : ξ i with
  | none => simp [Step.filterMap, h]
  | some x => cases hx : f x <;> simp [Step.filterMap, h, hx]

/-- Equal raw mark measures stay equal after any measurable partial mark map.
Repeated images retain their multiplicity, and discarded marks contribute zero. -/
theorem stepPointMeasure_filterMap_congr {ι κ X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (f : X → Option Y) (hf : Measurable f)
    {ξ : Step ι X} {ζ : Step κ X} (h : stepPointMeasure ξ = stepPointMeasure ζ) :
    stepPointMeasure (ξ.filterMap f) = stepPointMeasure (ζ.filterMap f) := by
  ext s hs
  rw [stepPointMeasure_filterMap_apply f hf ξ s hs,
    stepPointMeasure_filterMap_apply f hf ζ s hs, h]

/-- Mapping each child mark pushes the step's point measure forward through
the same map. Multiplicity and empty configurations are both preserved. -/
theorem stepPointMeasure_map {ι X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (f : X → Y) (hf : Measurable f) (ξ : Step ι X) :
    stepPointMeasure (ξ.map f) = (stepPointMeasure ξ).map f := by
  ext s hs
  have hsome : Measurable (fun x : X => some (f x)) := measurable_option_some.comp hf
  rw [Measure.map_apply hf hs, ← Step.filterMap_some f ξ,
    stepPointMeasure_filterMap_apply (fun x => some (f x)) hsome ξ s hs]
  congr 1
  ext x
  simp

/-- The total mass of the point measure is the extended number of present
slots. This equality includes both empty configurations and infinitely many
children. -/
theorem stepPointMeasure_univ {ι X : Type*} [MeasurableSpace X]
    (ξ : Step ι X) :
    stepPointMeasure ξ Set.univ = (ξ.childCount : ℝ≥0∞) := by
  rw [stepPointMeasure_eq_iOptionDiracSum,
    Measure.iOptionDiracSum_apply ξ MeasurableSet.univ]
  have hterm (i : ι) :
      (match ξ i with
        | some x => Set.univ.indicator (1 : X → ℝ≥0∞) x
        | none => 0) =
        (support ξ).indicator (fun _ => (1 : ℝ≥0∞)) i := by
    cases h : ξ i <;> simp [support, survive, h]
  calc
    _ = ∑' i, (support ξ).indicator (fun _ => (1 : ℝ≥0∞)) i :=
      tsum_congr hterm
    _ = ∑' i : support ξ, (1 : ℝ≥0∞) :=
      (tsum_subtype (support ξ) fun _ => (1 : ℝ≥0∞)).symm
    _ = (support ξ).encard := ENNReal.tsum_set_one (support ξ)
    _ = (ξ.childCount : ℝ≥0∞) := rfl

end Branching

end Combinatorics

end
