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
import all BranchProc.Probability.Sequence.Maximal.Lemmas.FirstCrossing

namespace BranchProc

/-!
# Two ordered excursions from independent future paths

## Public declarations

- `BranchProc.ProbabilityTheory.measure_twoExcursions_le_mul_of_indep_paths`: for a finite
  ordered family `Y`, independent past and future displacement vectors at every
  deterministic index, a bound `p` on the first maximum and a bound `q` on
  each future maximum give
  `P(∃ i≤j≤k≤l, 2a<‖Yj−Yi‖ ∧ 2a<‖Yl−Yk‖) ≤ p*q`.

The state space is a normed additive commutative group with measurable
subtraction and open sets. No moments, identical distributions, zero initial
value or probability-measure assumption are needed. The proof partitions by
first crossing on the finite observation set, then factors at deterministic
indices. It assumes no strong Markov property. This is the independent-increment
mechanism behind Billingsley's double-excursion modulus; see P. Billingsley,
*Convergence of Probability Measures*, Wiley, 1968, Chapter 3, §14,
Theorem 14.4, p. 119, https://ru.djvu.online/file/vaaIHv9IWlVeK.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.MeasureTheory _root_.Set
open scoped _root_.ENNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- A deterministic first-crossing partition gives a product bound for two
ordered excursions, using independence of complete finite future vectors. -/
theorem measure_twoExcursions_le_mul_of_indep_paths
    {I Ω E : Type*} [Fintype I] [LinearOrder I] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSub₂ E] {P : Measure Ω} {Y : I → Ω → E}
    (hY : ∀ i, AEMeasurable (Y i) P)
    (hindep : ∀ i, (fun ω (j : Iic i) => Y j ω) ⟂ᵢ[P]
      (fun ω (j : Ici i) => Y j ω - Y i ω))
    {a : ℝ} {p q : ℝ≥0∞}
    (hfirst : P {ω | ∃ i, a < ‖Y i ω‖} ≤ p)
    (hfuture : ∀ i, P {ω | ∃ j, i ≤ j ∧ a < ‖Y j ω - Y i ω‖} ≤ q) :
    P {ω | ∃ i j k l : I, i ≤ j ∧ j ≤ k ∧ k ≤ l ∧
      2 * a < ‖Y j ω - Y i ω‖ ∧ 2 * a < ‖Y l ω - Y k ω‖} ≤ p * q := by
  classical
  let A := Maximal.firstCrossingCell Y a
  let C (i : I) := Maximal.prefixCrossingSet E a i
  let D (i : I) : Set (Ici i → E) := {v | ∃ j, a < ‖v j‖}
  let B (i : I) : Set Ω := {ω | ∃ j, i ≤ j ∧ a < ‖Y j ω - Y i ω‖}
  have hC (i : I) : MeasurableSet (C i) :=
    Maximal.measurableSet_prefixCrossingSet a i
  have hD (i : I) : MeasurableSet (D i) := by
    simp only [D, ofPred_exists]
    exact MeasurableSet.iUnion fun j =>
      measurableSet_lt measurable_const (measurable_pi_apply j |>.norm)
  have hpre (i : I) : (fun ω (j : Iic i) => Y j ω) ⁻¹' C i = A i :=
    Maximal.preimage_prefixCrossingSet Y a i
  have hpreB (i : I) :
      (fun ω (j : Ici i) => Y j ω - Y i ω) ⁻¹' D i = B i := by
    ext ω
    simp [D, B, Subtype.exists]
  have hAm (i : I) : NullMeasurableSet (A i) P := by
    rw [← hpre i]
    exact (AEMeasurable.of_eval fun j : Iic i => hY j).nullMeasurableSet_preimage (hC i)
  have hBm (i : I) : NullMeasurableSet (B i) P := by
    rw [← hpreB i]
    exact (AEMeasurable.of_eval fun j : Ici i => (hY j).sub (hY i)).nullMeasurableSet_preimage
      (hD i)
  have hfactor (i : I) : P (A i ∩ B i) = P (A i) * P (B i) := by
    have h := (hindep i).measure_inter_preimage_eq_mul (C i) (D i) (hC i) (hD i)
    rwa [hpre i, hpreB i] at h
  have hdisjoint : Pairwise (fun i j => Disjoint (A i) (A j)) :=
    Maximal.pairwiseDisjoint_firstCrossingCell Y a
  have hunion : (⋃ i, A i) = {ω | ∃ i, a < ‖Y i ω‖} :=
    Maximal.iUnion_firstCrossingCell Y a
  have hsub : {ω | ∃ i j k l : I, i ≤ j ∧ j ≤ k ∧ k ≤ l ∧
      2 * a < ‖Y j ω - Y i ω‖ ∧ 2 * a < ‖Y l ω - Y k ω‖} ⊆ ⋃ i, A i ∩ B i := by
    rintro ω ⟨i, j, k, l, hij, hjk, hkl, hfirstExc, hsecondExc⟩
    have hcross : ∃ r, r ≤ j ∧ a < ‖Y r ω‖ := by
      by_cases hi : a < ‖Y i ω‖
      · exact ⟨i, hij, hi⟩
      · exact ⟨j, le_rfl, by
          have ht := norm_sub_le (Y j ω) (Y i ω)
          have hi' := le_of_not_gt hi
          linarith⟩
    obtain ⟨r, hrj, hr⟩ := hcross
    obtain ⟨v, hv⟩ := mem_iUnion.1 (hunion ▸ (show ω ∈ {ω | ∃ i, a < ‖Y i ω‖}
      from ⟨r, hr⟩))
    have hvj : v ≤ j := by
      by_contra h
      have hrv : r < v := lt_of_le_of_lt hrj (lt_of_not_ge h)
      exact (not_lt_of_ge (hv.2 r hrv)) hr
    refine mem_iUnion.2 ⟨v, hv, ?_⟩
    by_cases hk : a < ‖Y k ω - Y v ω‖
    · exact ⟨k, hvj.trans hjk, hk⟩
    · refine ⟨l, (hvj.trans hjk).trans hkl, ?_⟩
      have ht := norm_sub_le (Y l ω - Y v ω) (Y k ω - Y v ω)
      have heq : (Y l ω - Y v ω) - (Y k ω - Y v ω) = Y l ω - Y k ω := by abel
      rw [heq] at ht
      have hk' := le_of_not_gt hk
      linarith
  calc
    _ ≤ P (⋃ i, A i ∩ B i) := measure_mono hsub
    _ = ∑ i, P (A i ∩ B i) := by
      rw [measure_iUnion₀ (hdisjoint.mono fun i j h => h.mono inter_subset_left
        inter_subset_left).aedisjoint (fun i => (hAm i).inter (hBm i)), tsum_fintype]
    _ ≤ ∑ i, P (A i) * q := by
      apply Finset.sum_le_sum
      intro i _
      rw [hfactor i]
      exact mul_le_mul_of_nonneg_left (hfuture i) bot_le
    _ = P {ω | ∃ i, a < ‖Y i ω‖} * q := by
      rw [← hunion, measure_iUnion₀ hdisjoint.aedisjoint hAm, tsum_fintype, Finset.sum_mul]
    _ ≤ p * q := mul_le_mul_of_nonneg_right hfirst bot_le

end ProbabilityTheory

end
