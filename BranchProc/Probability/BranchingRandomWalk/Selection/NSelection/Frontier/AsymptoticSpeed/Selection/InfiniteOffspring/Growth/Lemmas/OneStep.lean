/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Threshold
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Environment.Basic
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Repair
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Envelope
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# One-step growth of the selected threshold count

## Internal proof declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.belowThresholdCount`:
  the actual finite coordinate count #{i:x_i≤a}.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.measurable_belowThresholdCount`:
  joint measurability in (x,a).
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.belowThresholdCount_le`:
  the count is at most N, including N=0.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.reciprocalCountDeficit`:
  1/max(1,z)−1/N, totalized at z=0 only for measurability and integration.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.measurable_reciprocalCountDeficit`:
  joint measurability of this bounded statistic.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.reciprocalCountDeficit_bounds`:
  0≤deficit≤1 for N>0.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.repaired_run_one_eq_of_good`:
  the totalized one-step observation equals the actual selected transition on
  a good batch, by the existing repaired-run identity.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.integral_reciprocalCountDeficit_oneStep_le`:
  from z>0, the actual repaired transition with threshold increment max(R,D)
  contracts the mean deficit by 1−μ{ξ:ξ_1 exists and ξ_1≤R}/2.
  Goodness and a surviving slot zero are required only almost everywhere.

These are proof support for the bounded-family growth step in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 4.3, pp.13–14. They concern the threshold count of the actual selected
population, not an additional branching process.
-/

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory

private lemma reciprocal_count_gap_le {N z b t : ℝ} (hz : 0 < z) (hzN : z ≤ N)
    (hb : 0 ≤ b) (hbz : b ≤ z) (ht : min N (z+b) ≤ t) (htN : t ≤ N) :
    1/t - 1/N ≤ (1-b/(2*z))*(1/z-1/N) := by
  have hN : 0 < N := hz.trans_le hzN
  have hzb : 0 < z+b := by positivity
  have hgap : 0 ≤ 1/z-1/N := sub_nonneg.mpr (one_div_le_one_div_of_le hz hzN)
  have hfactor : 0 ≤ 1-b/(2*z) := by
    have : b/(2*z) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  by_cases hcap : N ≤ z+b
  · have htt : t = N := le_antisymm htN (by simpa only [min_eq_left hcap] using ht)
    rw [htt, sub_self]
    exact mul_nonneg hfactor hgap
  · have hsmall : z+b ≤ N := le_of_not_ge hcap
    have hzt : z+b ≤ t := by simpa only [min_eq_right hsmall] using ht
    have hfirst : 1/(z+b)-1/N ≤ z/(z+b)*(1/z-1/N) := by
      have hid : z/(z+b)*(1/z-1/N) - (1/(z+b)-1/N) = b/(N*(z+b)) := by
        field_simp
        ring
      have : 0 ≤ b/(N*(z+b)) := by positivity
      linarith
    have hsecond : z/(z+b) ≤ 1-b/(2*z) := by
      have hid : (1-b/(2*z))-z/(z+b) = b*(z-b)/(2*z*(z+b)) := by
        field_simp
        ring
      have : 0 ≤ b*(z-b)/(2*z*(z+b)) := by positivity
      linarith
    calc
      1/t - 1/N ≤ 1/(z+b)-1/N := sub_le_sub_right (one_div_le_one_div_of_le hzb hzt) _
      _ ≤ z/(z+b)*(1/z-1/N) := hfirst
      _ ≤ (1-b/(2*z))*(1/z-1/N) := mul_le_mul_of_nonneg_right hsecond hgap

private lemma integral_reciprocal_count_gap_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N z p : ℝ}
    {b t : Ω → ℝ} (hz : 0 < z) (hzN : z ≤ N)
    (hb : ∀ᵐ ω ∂P, 0 ≤ b ω ∧ b ω ≤ z)
    (ht : ∀ᵐ ω ∂P, min N (z+b ω) ≤ t ω ∧ t ω ≤ N)
    (hbint : Integrable b P) (htint : Integrable (fun ω => 1/t ω - 1/N) P)
    (hmean : ∫ ω, b ω ∂P = p*z) :
    (∫ ω, (1/t ω - 1/N) ∂P) ≤ (1-p/2)*(1/z-1/N) := by
  have hbound : Integrable (fun ω => (1-b ω/(2*z))*(1/z-1/N)) P :=
    ((integrable_const _).sub (hbint.div_const _)).mul_const _
  calc
    _ ≤ ∫ ω, (1-b ω/(2*z))*(1/z-1/N) ∂P := by
      apply integral_mono_ae htint hbound
      filter_upwards [hb, ht] with ω hb ht
      exact reciprocal_count_gap_le hz hzN hb.1 hb.2 ht.1 ht.2
    _ = (1-p/2)*(1/z-1/N) := by
      rw [integral_mul_const, integral_sub (integrable_const _) (hbint.div_const _),
        integral_const, integral_div, hmean]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      congr 1
      field_simp

open _root_.BranchProc.Combinatorics.Branching
attribute [local instance] Classical.propDecidable

private lemma integral_count_parent_event {N : ℕ} (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (s : Finset (Fin N)) (S : Set (Step ℕ ℝ))
    (hS : MeasurableSet S) :
    (∫ batch : GenerationBatch N,
      ((s.filter fun i => batch i ∈ S).card : ℝ) ∂generationBatchLaw μ N) =
      s.card * μ.real S := by
  have hcoord (i : Fin N) : Integrable
      (fun batch : GenerationBatch N => S.indicator (fun _ => (1 : ℝ)) (batch i))
      (generationBatchLaw μ N) := by
    have hm := generationBatchLaw_parent_marginal μ i
    have hi : Integrable (S.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const _).indicator hS
    rw [← hm] at hi
    exact (integrable_map_measure
      (stronglyMeasurable_const.indicator hS).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp hi
  have hcount (batch : GenerationBatch N) :
      ((s.filter fun i => batch i ∈ S).card : ℝ) =
        ∑ i ∈ s, S.indicator (fun _ => (1 : ℝ)) (batch i) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : batch i ∈ S <;>
      simp only [Set.indicator, hi, ite_true, ite_false, Nat.cast_one, Nat.cast_zero]
  simp_rw [hcount]
  rw [integral_finsetSum s (fun i _ => hcoord i)]
  have he (i : Fin N) :
      (∫ batch : GenerationBatch N,
        S.indicator (fun _ => (1 : ℝ)) (batch i) ∂generationBatchLaw μ N) = μ.real S := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      (stronglyMeasurable_const.indicator hS).aestronglyMeasurable,
      generationBatchLaw_parent_marginal μ i, integral_indicator_const (1 : ℝ) hS,
      smul_eq_mul, mul_one]
  simp_rw [he]
  simp

/-- The finite threshold count used in the diameter growth argument. -/
noncomputable def belowThresholdCount {N : ℕ} (x : Fin N → ℝ) (a : ℝ) : ℕ :=
  (Finset.univ.filter fun i => x i ≤ a).card

lemma measurable_belowThresholdCount {N : ℕ} :
    Measurable (fun xa : (Fin N → ℝ) × ℝ => belowThresholdCount xa.1 xa.2) := by
  classical
  simp only [belowThresholdCount, Finset.card_filter]
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.ite
    (measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd)
    measurable_const

lemma belowThresholdCount_le {N : ℕ} (x : Fin N → ℝ) (a : ℝ) :
    belowThresholdCount x a ≤ N := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin N)

/-- The bounded reciprocal deficit; max(1,z) only totalizes the zero count. -/
noncomputable def reciprocalCountDeficit {N : ℕ} (x : Fin N → ℝ) (a : ℝ) : ℝ :=
  1 / (max 1 (belowThresholdCount x a) : ℕ) - 1 / (N : ℝ)

lemma measurable_reciprocalCountDeficit {N : ℕ} :
    Measurable (fun xa : (Fin N → ℝ) × ℝ => reciprocalCountDeficit xa.1 xa.2) := by
  have hc : Measurable (fun n : ℕ => (n : ℝ)) := Measurable.of_discrete
  exact (measurable_const.div
    (hc.comp (measurable_const.max measurable_belowThresholdCount))).sub measurable_const

lemma reciprocalCountDeficit_bounds {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (a : ℝ) :
    0 ≤ reciprocalCountDeficit x a ∧ reciprocalCountDeficit x a ≤ 1 := by
  have hm : 1 ≤ max 1 (belowThresholdCount x a) := le_max_left _ _
  have hmN : max 1 (belowThresholdCount x a) ≤ N :=
    max_le (by omega) (belowThresholdCount_le x a)
  have hmR : (1 : ℝ) ≤ (max 1 (belowThresholdCount x a) : ℕ) := by exact_mod_cast hm
  have hmNR : ((max 1 (belowThresholdCount x a) : ℕ) : ℝ) ≤ N := by exact_mod_cast hmN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  unfold reciprocalCountDeficit
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hmNR)
  · have : 1 / ((max 1 (belowThresholdCount x a) : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by linarith)).mpr hmR
    have : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith

lemma repaired_run_one_eq_of_good {N : ℕ} (x : Fin N → ℝ) (b : GenerationBatch N)
    (hb : IsGoodInfiniteOffspringBatch b) :
    measurableRepairedInfiniteOffspringRun 1 (x, fun _ => b) =
      infiniteOffspringTransition x b hb := by
  calc
    _ = infiniteOffspringRun (fun _ => repairGenerationBatch b)
        (fun _ => repairGenerationBatch_isGood b) x 1 :=
      measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun 1 (x,fun _ => b)
    _ = infiniteOffspringRun (fun _ => b) (fun _ => hb) x 1 :=
      infiniteOffspringRun_congr (fun _ => repairGenerationBatch b) (fun _ => b)
        (funext fun _ => repairGenerationBatch_eq_of_isGood b hb)
        (fun _ => repairGenerationBatch_isGood b) (fun _ => hb) x 1
    _ = _ := rfl

lemma integral_reciprocalCountDeficit_oneStep_le {N : ℕ} (hN : 0 < N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hgood : ∀ᵐ batch ∂generationBatchLaw μ N, IsGoodInfiniteOffspringBatch batch)
    (hfirst : ∀ᵐ batch ∂generationBatchLaw μ N, ∀ i, survive (batch i) 0)
    (x : Fin N → ℝ) (a R : ℝ) (hz : 0 < belowThresholdCount x a) :
    (∫ batch : GenerationBatch N,
      reciprocalCountDeficit
        (measurableRepairedInfiniteOffspringRun 1 (x, fun _ => batch))
        (a + max R (infiniteOffspringBatchSlotZeroNorm hN batch))
      ∂generationBatchLaw μ N) ≤
      (1 - μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ R} / 2) *
        reciprocalCountDeficit x a := by
  classical
  let z := belowThresholdCount x a
  let S : Set (Step ℕ ℝ) := {ξ | survive ξ 1 ∧ value' ξ 1 ≤ R}
  have hS : MeasurableSet S :=
    (survive_measurableSet 1).inter (measurableSet_le (value'_measurable 1) measurable_const)
  let b : GenerationBatch N → ℝ := fun batch =>
    (((Finset.univ.filter fun i => x i ≤ a).filter fun i => batch i ∈ S).card : ℝ)
  let next := fun batch : GenerationBatch N =>
    measurableRepairedInfiniteOffspringRun 1 (x, fun _ => batch)
  let threshold := fun batch : GenerationBatch N =>
    a + max R (infiniteOffspringBatchSlotZeroNorm hN batch)
  let t : GenerationBatch N → ℝ := fun batch =>
    (max 1 (belowThresholdCount (next batch) (threshold batch)) : ℕ)
  have hnext : Measurable next :=
    (measurable_measurableRepairedInfiniteOffspringRun 1).comp
      (measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id))
  have hthreshold : Measurable threshold :=
    measurable_const.add (measurable_const.max (measurable_infiniteOffspringBatchSlotZeroNorm hN))
  have hp : Measurable (fun batch : GenerationBatch N => (next batch, threshold batch)) :=
    hnext.prodMk hthreshold
  have hdeficit' := (measurable_reciprocalCountDeficit (N := N)).comp hp
  have hdeficit : Measurable (fun batch => 1/t batch - 1/(N : ℝ)) := by
    simpa only [Function.comp_def, reciprocalCountDeficit, t] using hdeficit' 
  have htint : Integrable (fun batch => 1/t batch - 1/(N : ℝ)) (generationBatchLaw μ N) := by
    apply (integrable_const (c := (1 : ℝ))).mono' hdeficit.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun batch => by
      change ‖reciprocalCountDeficit (next batch) (threshold batch)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (reciprocalCountDeficit_bounds hN _ _).1]
      exact (reciprocalCountDeficit_bounds hN _ _).2
  have hbint : Integrable b (generationBatchLaw μ N) := by
    have heq : b = fun batch =>
        ∑ i ∈ (Finset.univ.filter fun i => x i ≤ a), S.indicator (fun _ => (1 : ℝ)) (batch i) := by
      funext batch
      dsimp [b]
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : batch i ∈ S <;>
        simp only [Set.indicator, hi, ite_true, ite_false, Nat.cast_one, Nat.cast_zero]
    rw [heq]
    apply integrable_finsetSum
    intro i _
    have hi : Integrable (S.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const _).indicator hS
    rw [← generationBatchLaw_parent_marginal μ i] at hi
    exact (integrable_map_measure
      (stronglyMeasurable_const.indicator hS).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp hi
  have hb : ∀ batch, 0 ≤ b batch ∧ b batch ≤ (z : ℝ) := by
    intro batch
    constructor
    · exact Nat.cast_nonneg _
    · dsimp [b, z, belowThresholdCount]
      exact_mod_cast (Finset.card_filter_le (Finset.univ.filter fun i => x i ≤ a)
        (fun i => batch i ∈ S))
  have hmean : (∫ batch, b batch ∂generationBatchLaw μ N) = μ.real S * (z : ℝ) := by
    calc
      _ = ∫ batch : GenerationBatch N,
          (((Finset.univ.filter fun i => x i ≤ a).filter fun i => batch i ∈ S).card : ℝ)
          ∂generationBatchLaw μ N := by rfl
      _ = (Finset.univ.filter fun i => x i ≤ a).card * μ.real S :=
        by
          convert integral_count_parent_event (N := N) μ
            (Finset.univ.filter fun i => x i ≤ a) S hS using 1
          apply integral_congr_ae
          filter_upwards [] with batch
          apply congrArg (fun s : Finset (Fin N) => (s.card : ℝ))
          ext i
          simp only [Finset.mem_filter]
      _ = μ.real S * (z : ℝ) := by rw [mul_comm]; rfl
  have ht : ∀ᵐ batch ∂generationBatchLaw μ N,
      min (N : ℝ) ((z : ℝ)+b batch) ≤ t batch ∧ t batch ≤ N := by
    filter_upwards [hgood, hfirst] with batch hg hf
    have hrun : next batch = infiniteOffspringTransition x batch hg :=
      repaired_run_one_eq_of_good x batch hg
    have hgrowth := infiniteOffspringTransition_count_below_growth hN x batch hg hf a R
    have hlow : min N (z + ((Finset.univ.filter fun i => x i ≤ a).filter fun i => batch i ∈ S).card) ≤
        belowThresholdCount (next batch) (threshold batch) := by
      simpa only [belowThresholdCount, z, Finset.filter_filter, S, Set.mem_ofPred_eq, hrun] using hgrowth
    constructor
    · have hreal : min (N : ℝ) ((z : ℝ)+b batch) ≤
          (belowThresholdCount (next batch) (threshold batch) : ℝ) := by
        dsimp only [b]
        exact_mod_cast hlow
      apply hreal.trans
      dsimp only [t]
      exact_mod_cast (le_max_right 1 (belowThresholdCount (next batch) (threshold batch)))
    · dsimp only [t]
      exact_mod_cast (max_le (show 1 ≤ N by omega) (belowThresholdCount_le (next batch) (threshold batch)))
  have hh := integral_reciprocal_count_gap_le (generationBatchLaw μ N)
    (show (0 : ℝ) < z by exact_mod_cast hz)
    (show (z : ℝ) ≤ N by exact_mod_cast (belowThresholdCount_le x a))
    (Filter.Eventually.of_forall hb) ht hbint htint hmean
  have hz1 : max 1 z = z := max_eq_right hz
  simpa only [reciprocalCountDeficit, hz1, z, next, threshold, t, S] using hh

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
