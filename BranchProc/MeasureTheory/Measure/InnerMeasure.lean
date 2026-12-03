/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.MeasureTheory.Measure.NullMeasurable

namespace BranchProc

/-!
# Inner measure and measurable-subset bounds

This file defines inner measure as the supremum over measurable subsets and
records the elementary comparison with the measure's outer-measure value.
It is independent of a particular probability or path-space application.

## Public declarations

- `Measure.innerMeasure μ s` is
  $\mu_*(s)=\sup\{\mu(t):t\subseteq s,\ t\text{ measurable}\}$.
- `innerMeasure_mono_ae` and `innerMeasure_congr`: a.e. inclusion and
  equality imply the corresponding inner-measure comparison/equality for
  arbitrary sets, without measure completeness or finiteness.
- `innerMeasure_mono` proves $s\subseteq t\Rightarrow\mu_*(s)\le\mu_*(t)$;
  `le_innerMeasure_of_measurable` and `innerMeasure_le_measure` give
  $\mu(s)\le\mu_*(s)\le\mu(s)$ when $s$ is measurable.
- `measure_le_innerMeasure_of_nullMeasurableSet_subset` gives
  $\mu(s)\le\mu_*(t)$ when $s$ is null-measurable and $s\subseteq t$;
  `innerMeasure_eq_measure_of_nullMeasurableSet` identifies $\mu_*(s)$ with
  $\mu(s)$ for null-measurable $s$.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

namespace MeasureTheory.Measure
open _root_.MeasureTheory _root_.MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The inner measure of a set, defined as the supremum of the measures of its
measurable subsets. -/
noncomputable def innerMeasure (μ : Measure Ω) (s : Set Ω) : ℝ≥0∞ :=
  ⨆ t : {u : Set Ω // MeasurableSet u ∧ u ⊆ s}, μ t.1

theorem innerMeasure_mono (μ : Measure Ω) {s t : Set Ω} (hst : s ⊆ t) :
    BranchProc.MeasureTheory.Measure.innerMeasure (μ := μ) s ≤ BranchProc.MeasureTheory.Measure.innerMeasure (μ := μ) t := by
  classical
  unfold innerMeasure
  refine iSup_le fun u => ?_
  exact le_iSup_of_le ⟨u.1, u.2.1, u.2.2.trans hst⟩ le_rfl

theorem le_innerMeasure_of_measurable (μ : Measure Ω) {s : Set Ω}
    (hs : MeasurableSet s) : μ s ≤ BranchProc.MeasureTheory.Measure.innerMeasure (μ := μ) s := by
  classical
  unfold innerMeasure
  exact le_iSup_of_le ⟨s, hs, subset_rfl⟩ le_rfl

theorem innerMeasure_le_measure (μ : Measure Ω) (s : Set Ω) :
    BranchProc.MeasureTheory.Measure.innerMeasure (μ := μ) s ≤ μ s := by
  classical
  unfold innerMeasure
  refine iSup_le fun t => ?_
  exact measure_mono t.2.2

/-- A null-measurable set has the same measure as a measurable subset, so its
measure is bounded by the inner measure of any superset. -/
theorem measure_le_innerMeasure_of_nullMeasurableSet_subset
    (μ : Measure Ω) {s t : Set Ω} (hs : NullMeasurableSet s μ) (hst : s ⊆ t) :
    μ s ≤ BranchProc.MeasureTheory.Measure.innerMeasure (μ := μ) t := by
  obtain ⟨u, hu_s, hu_measurable, hu_ae⟩ := hs.exists_measurable_subset_ae_eq
  calc
    μ s = μ u := (measure_congr hu_ae).symm
    _ ≤ BranchProc.MeasureTheory.Measure.innerMeasure (μ := μ) t :=
      (le_innerMeasure_of_measurable μ hu_measurable).trans
        (innerMeasure_mono μ (hu_s.trans hst))

/-- On a null-measurable set, inner measure agrees with measure. -/
theorem innerMeasure_eq_measure_of_nullMeasurableSet
    (μ : Measure Ω) {s : Set Ω} (hs : NullMeasurableSet s μ) :
    BranchProc.MeasureTheory.Measure.innerMeasure (μ := μ) s = μ s := by
  apply le_antisymm (innerMeasure_le_measure μ s)
  exact measure_le_innerMeasure_of_nullMeasurableSet_subset μ hs subset_rfl

/-- Almost-everywhere inclusion suffices for monotonicity of inner measure,
without completeness, finiteness or measurability of either set. -/
theorem innerMeasure_mono_ae (μ : Measure Ω) {s t : Set Ω} (hst : s ≤ᵐ[μ] t) :
    BranchProc.MeasureTheory.Measure.innerMeasure (μ := μ) s ≤ BranchProc.MeasureTheory.Measure.innerMeasure (μ := μ) t := by
  unfold innerMeasure
  refine iSup_le fun u => ?_
  have heq : u.1 =ᵐ[μ] u.1 ∩ t := by
    filter_upwards [hst] with ω hω
    simp only [Set.mem_inter_iff]
    exact ⟨fun hu => ⟨hu, hω (u.2.2 hu)⟩, fun hu => hu.1⟩
  have hnull : NullMeasurableSet (u.1 ∩ t) μ := u.2.1.nullMeasurableSet.congr heq
  have hle := measure_le_innerMeasure_of_nullMeasurableSet_subset μ hnull
    (Set.inter_subset_right : u.1 ∩ t ⊆ t)
  exact (measure_congr heq).trans_le hle

/-- Sets equal almost everywhere have equal inner measure, even if neither
set is measurable and the underlying measure is not complete. -/
theorem innerMeasure_congr (μ : Measure Ω) {s t : Set Ω} (hst : s =ᵐ[μ] t) :
    BranchProc.MeasureTheory.Measure.innerMeasure (μ := μ) s = BranchProc.MeasureTheory.Measure.innerMeasure (μ := μ) t := by
  apply le_antisymm
  · apply innerMeasure_mono_ae
    filter_upwards [hst] with ω hω
    exact hω.mp
  · apply innerMeasure_mono_ae
    filter_upwards [hst] with ω hω
    exact hω.mpr

end MeasureTheory.Measure

end
