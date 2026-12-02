/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# A moment-free Ottaviani maximal inequality

## Public declarations

- `ProbabilityTheory.measure_finiteMaximum_mul_le_of_indep_past`: for a finite
  ordered family `Yᵢ` and terminal variable `Z` in a normed group, if each
  past vector `(Yⱼ)_{j≤i}` is independent of `Z−Yᵢ`, and
  `q ≤ P(‖Z−Yᵢ‖≤b)` for every `i`, then
  `q P(∃i, a+b<‖Yᵢ‖) ≤ P(a<‖Z‖)`.
  No moments, symmetry, identical laws or zero initial value are required.
  Thresholds are arbitrary real numbers and `q` is extended nonnegative real.

This is the first-crossing argument for Ottaviani's inequality, in the
normed-space form of R. M. Dudley, *Uniform Central Limit Theorems* (1999),
§1.3, 1.3.15, p. 17, DOI:10.1017/CBO9780511665622,
https://assets.cambridge.org/97805214/61023/sample/9780521461023wsn01.pdf.
The terminal variable need not itself belong to the finite observation family.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-- The first-crossing argument of Dudley, *Uniform Central Limit Theorems*,
1.3.15, p. 17, in a two-threshold weighted form for a finite ordered family with
independent terminal remainders. The good-remainder probabilities are kept
as lower bounds, so no division or positivity assumption is needed. -/
theorem measure_finiteMaximum_mul_le_of_indep_past
    {I Ω E : Type*} [Fintype I] [LinearOrder I] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} {Y : I → Ω → E} {Z : Ω → E}
    (hY : ∀ i, AEMeasurable (Y i) P) (hZ : AEMeasurable Z P)
    (hindep : ∀ i, (fun ω (j : Iic i) => Y j ω) ⟂ᵢ[P] (fun ω => Z ω - Y i ω))
    {a b : ℝ} {q : ℝ≥0∞}
    (hgood : ∀ i, q ≤ P {ω | ‖Z ω - Y i ω‖ ≤ b}) :
    q * P {ω | ∃ i, a + b < ‖Y i ω‖} ≤ P {ω | a < ‖Z ω‖} := by
  classical
  let A (i : I) : Set Ω := {ω | a + b < ‖Y i ω‖ ∧ ∀ j < i, ‖Y j ω‖ ≤ a + b}
  let B (i : I) : Set Ω := {ω | ‖Z ω - Y i ω‖ ≤ b}
  let C (i : I) : Set (Iic i → E) :=
    {v | a + b < ‖v ⟨i, le_rfl⟩‖ ∧ ∀ j : Iic i, j.val < i → ‖v j‖ ≤ a + b}
  have hC (i : I) : MeasurableSet (C i) := by
    change MeasurableSet ({v : Iic i → E | a + b < ‖v ⟨i, le_rfl⟩‖} ∩
      {v | ∀ j : Iic i, j.val < i → ‖v j‖ ≤ a + b})
    apply (measurableSet_lt measurable_const
      ((measurable_pi_apply (⟨i, le_rfl⟩ : Iic i)).norm)).inter
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j.val < i
    · simp only [hj, true_implies]
      exact measurableSet_le (measurable_pi_apply j |>.norm) measurable_const
    · simp only [hj, false_implies]
      exact MeasurableSet.univ
  have hpre (i : I) : (fun ω (j : Iic i) => Y j ω) ⁻¹' C i = A i := by
    ext ω
    change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr Iff.rfl
    constructor
    · intro h j hj
      exact h ⟨j, hj.le⟩ hj
    · intro h j hj
      exact h j hj
  have hAm (i : I) : NullMeasurableSet (A i) P := by
    rw [← hpre i]
    exact (AEMeasurable.of_eval (fun j : Iic i => hY j)).nullMeasurableSet_preimage (hC i)
  have hBm (i : I) : NullMeasurableSet (B i) P :=
    (hZ.sub (hY i)).norm.nullMeasurableSet_preimage measurableSet_Iic
  have hfactor (i : I) : P (A i ∩ B i) = P (A i) * P (B i) := by
    have h := (hindep i).measure_inter_preimage_eq_mul (C i)
      {x : E | ‖x‖ ≤ b} (hC i) (measurableSet_le (measurable_id.norm) measurable_const :
        MeasurableSet {x : E | ‖x‖ ≤ b})
    rw [hpre i] at h
    exact h
  have hdisjoint : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply disjoint_left.2
    intro ω hi hj
    obtain hlt | hlt := lt_or_gt_of_ne hij
    · exact (not_lt_of_ge (hj.2 i hlt)) hi.1
    · exact (not_lt_of_ge (hi.2 j hlt)) hj.1
  have hunion : (⋃ i, A i) = {ω | ∃ i, a + b < ‖Y i ω‖} := by
    ext ω
    constructor
    · intro hω
      obtain ⟨i, hi⟩ := mem_iUnion.1 hω
      exact ⟨i, hi.1⟩
    · rintro ⟨i, hi⟩
      let s := Finset.univ.filter (fun j => a + b < ‖Y j ω‖)
      have hs : s.Nonempty := ⟨i, by simp [s, hi]⟩
      refine mem_iUnion.2 ⟨s.min' hs, ?_, ?_⟩
      · exact (Finset.mem_filter.1 (Finset.min'_mem s hs)).2
      · intro j hj
        by_contra h
        have hmem : j ∈ s := by simp [s, not_le.1 h]
        exact (not_le_of_gt hj) (Finset.min'_le s j hmem)
  have hsum : P (⋃ i, A i) = ∑ i, P (A i) := by
    rw [measure_iUnion₀ hdisjoint.aedisjoint hAm, tsum_fintype]
  have hsumB : (∑ i, P (A i ∩ B i)) = P (⋃ i, A i ∩ B i) := by
    symm
    rw [measure_iUnion₀ (hdisjoint.mono fun i j h => h.mono inter_subset_left
      inter_subset_left).aedisjoint (fun i => (hAm i).inter (hBm i)), tsum_fintype]
  calc
    q * P {ω | ∃ i, a + b < ‖Y i ω‖} = ∑ i, q * P (A i) := by
      rw [← hunion, hsum, Finset.mul_sum]
    _ ≤ ∑ i, P (A i ∩ B i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hfactor i, mul_comm q]
      exact mul_le_mul_of_nonneg_left (hgood i) bot_le
    _ = P (⋃ i, A i ∩ B i) := hsumB
    _ ≤ P {ω | a < ‖Z ω‖} := by
      apply measure_mono
      intro ω hω
      obtain ⟨i, hi, hbi⟩ := mem_iUnion.1 hω
      have hnorm := norm_sub_le (Z ω) (Z ω - Y i ω)
      have htriangle : ‖Y i ω‖ ≤ ‖Z ω‖ + ‖Z ω - Y i ω‖ := by
        simpa only [sub_sub_cancel] using hnorm
      have hb : ‖Z ω - Y i ω‖ ≤ b := hbi
      exact (add_lt_add_iff_right b).1
        (hi.1.trans_le (htriangle.trans (add_le_add le_rfl hb)))

end ProbabilityTheory

end
