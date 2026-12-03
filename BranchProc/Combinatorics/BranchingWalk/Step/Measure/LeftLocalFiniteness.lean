/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.ExponentialWeight
public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.PointMeasure
import Mathlib.MeasureTheory.MeasurableSpace.NCard

namespace BranchProc

/-!
# Offspring configurations locally finite on the left

## Public declarations

- `Step.IsLeftLocallyFinite` means that $\#\{i:\xi_i\le x\}<\infty$ for every
  real $x$, counting surviving child slots.
- `Step.isLeftLocallyFinite_iff_pointMeasure_Iic_lt_top` identifies this
  slot-count condition with finite point-measure mass on every left half-line.
- `Step.IsLeftLocallyFinite.map_add_left` preserves this condition under
  translation of offspring positions.
- `Step.measurableSet_isLeftLocallyFinite` makes this a measurable event on
  the space of steps with countable child slots.
- `Step.isLeftLocallyFinite_of_totalPotentialWeight_ne_top` proves that
  $\sum_i e^{-\beta\xi_i}<\infty$ for $\beta>0$ implies left local finiteness.
-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open scoped _root_.ENNReal

namespace Combinatorics.Branching

/-- Every left half-line contains only finitely many surviving child slots. -/
def Step.IsLeftLocallyFinite {ι : Type*} (ξ : Step ι ℝ) : Prop :=
  ∀ x : ℝ, {i : ι | survive ξ i ∧ value' ξ i ≤ x}.Finite

/-- Slot-count and point-measure formulations of finite left sublevels agree,
including repeated displacements and absent slots. -/
theorem Step.isLeftLocallyFinite_iff_pointMeasure_Iic_lt_top {ι : Type*} (ξ : Step ι ℝ) :
    ξ.IsLeftLocallyFinite ↔ ∀ a, stepPointMeasure ξ (Set.Iic a) < ∞ := by
  have hset a : {i | ∃ x, x ∈ Set.Iic a ∧ ξ i = some x} =
      {i | survive ξ i ∧ value' ξ i ≤ a} := by
    ext i
    cases h : ξ i <;> simp [h, survive, value']
  simp only [stepPointMeasure_eq_iOptionDiracSum,
    Measure.iOptionDiracSum_apply_eq_encard _ measurableSet_Iic, hset,
    ENat.toENNReal_lt_top, Set.encard_lt_top_iff, Step.IsLeftLocallyFinite]

/-- Translating offspring positions preserves finiteness of every left sublevel. -/
theorem Step.IsLeftLocallyFinite.map_add_left {ι : Type*} {ξ : Step ι ℝ}
    (h : ξ.IsLeftLocallyFinite) (r : ℝ) : (ξ.map (fun x => r + x)).IsLeftLocallyFinite := by
  rw [Step.isLeftLocallyFinite_iff_pointMeasure_Iic_lt_top]
  intro a
  have hm : Measurable (fun x : ℝ => r + x) := measurable_const.add measurable_id
  rw [stepPointMeasure_map _ hm, Measure.map_apply hm measurableSet_Iic]
  have heq : (fun x : ℝ => r + x) ⁻¹' Set.Iic a = Set.Iic (a - r) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro hx <;> linarith
  rw [heq]
  exact (Step.isLeftLocallyFinite_iff_pointMeasure_Iic_lt_top ξ).mp h _

theorem Step.measurableSet_isLeftLocallyFinite {ι : Type*} [Countable ι] :
    MeasurableSet {ξ : Step ι ℝ | ξ.IsLeftLocallyFinite} := by
  let lower : ℕ → Step ι ℝ → Set ι :=
    fun n ξ => {i | survive ξ i ∧ value' ξ i ≤ (n : ℝ)}
  have hset : {ξ : Step ι ℝ | ξ.IsLeftLocallyFinite} =
      ⋂ n : ℕ, {ξ | (lower n ξ).encard ≠ ⊤} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.encard_ne_top_iff]
    constructor
    · exact fun h n => h n
    · intro h x
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact (h n).subset fun i hi => ⟨hi.1, hi.2.trans hn⟩
  rw [hset]
  apply MeasurableSet.iInter
  intro n
  have h_lower : Measurable (lower n) := by
    rw [measurable_set_iff]
    intro i
    exact measurableSet_setOfPred.mp ((survive_measurableSet i).inter
      (measurableSet_le (value'_measurable i) measurable_const))
  exact ((measurable_encard.comp h_lower) (measurableSet_singleton ⊤).compl)

theorem Step.isLeftLocallyFinite_of_totalPotentialWeight_ne_top
    {ι : Type*} (ξ : Step ι ℝ) {β : ℝ} (hβ : 0 < β)
    (hweight : totalPotentialWeight realPotential (-β) ξ ≠ ∞) :
    ξ.IsLeftLocallyFinite := by
  intro x
  have hlarge : {i | ENNReal.ofReal (Real.exp (-β * x)) ≤
      realizedPotentialWeight realPotential (-β) ξ i}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top hweight
      (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  apply hlarge.subset
  intro i hi
  have hvalue : ξ.potentialValue' realPotential i = value' ξ i := by
    cases h : ξ i <;> simp [Step.potentialValue', Step.potentialAt?, realPotential, value', h]
  have hle := ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hi.2 (neg_nonpos.mpr hβ.le)))
  simpa [realizedPotentialWeight, hi.1, hvalue] using hle

end Combinatorics.Branching

end
