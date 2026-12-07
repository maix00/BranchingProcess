/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Growth.Lemmas.OneStep
import BranchProc.Probability.Sequence.IID.Blocks.Consecutive
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-time growth to capacity

## Internal proof declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.measurable_run_count_deficit`:
  joint measurability in the initial positions, initial threshold and environment.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.integral_run_count_deficit_le_pow`:
  E[deficit at generation n]≤(1−p_R/2)^n deficit at generation zero.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.measure_run_above_growth_threshold_le`:
  from at least one particle below a, P(∃i:X_n(i)>a+Σmax(R,D_t))≤N²(1−p_R/2)^n,
  where p_R=μ{slot 1 exists and its displacement is at most R}, for N≥2.

The first-batch/tail product law follows from the existing IID block independence;
Fubini iterates the one-step count contraction. The last estimate uses Mathlib's
`Integrable.measure_le_integral`. This implements the growth-to-capacity component
of B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 4.3, pp.13–14, without a separate Galton–Watson process or a moment assumption.
-/

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.Combinatorics.Branching

private lemma repairedRun_head_split {N : ℕ} (n : ℕ) (x : Fin N → ℝ)
    (ω : GenerationEnvironment N) :
    measurableRepairedInfiniteOffspringRun (n+1) (x, ω) =
      measurableRepairedInfiniteOffspringRun n
        (measurableRepairedInfiniteOffspringRun 1 (x, fun _ => ω 0),
          generationEnvironmentShift ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change totalizedInfiniteOffspringTransition
      (measurableRepairedInfiniteOffspringRun (n+1) (x, ω), repairGenerationBatch (ω (n+1))) = _
    rw [ih]
    rfl

private lemma head_shift_map {N : ℕ} (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ] :
    (generationEnvironmentLaw μ N).map (fun ω => (ω 0, generationEnvironmentShift ω)) =
      (generationBatchLaw μ N).prod (generationEnvironmentLaw μ N) := by
  have := generationEnvironmentLaw_isProbability μ N
  have hi := (BranchProc.ProbabilityTheory.indepFun_blockCoordinates_natAdd
    (generationBatchLaw μ N) 0 1).comp
      (measurable_pi_apply (0 : Fin 1)) measurable_id
  have hi' : IndepFun (fun ω : GenerationEnvironment N => ω 0)
      generationEnvironmentShift (generationEnvironmentLaw μ N) := by
    change IndepFun (fun ω : GenerationEnvironment N => ω 0)
      (fun ω n => ω (n+1)) (generationEnvironmentLaw μ N)
    simpa only [Function.comp_def, Combinatorics.Sequence.blockCoordinates,
      Nat.zero_add, Fin.val_zero, Nat.one_add, Nat.add_comm, id_eq, generationEnvironmentShift,
      generationEnvironmentLaw, BranchProc.ProbabilityTheory.iidSequenceLaw] using hi
  have hshift : Measurable (generationEnvironmentShift : GenerationEnvironment N → _) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [hi'.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable hshift.aemeasurable,
    (generationEnvironmentLaw_shift_measurePreserving μ N).map_eq]
  rw [generationEnvironmentLaw, Measure.infinitePi_map_eval]

lemma measurable_run_count_deficit {N : ℕ} (hN : 0 < N) (R : ℝ) (n : ℕ) :
    Measurable (fun y : ((Fin N → ℝ) × ℝ) × GenerationEnvironment N =>
      reciprocalCountDeficit (measurableRepairedInfiniteOffspringRun n (y.1.1,y.2))
        (y.1.2 + ∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN (y.2 t)))) := by
  have hsrc : Measurable (fun y : ((Fin N → ℝ) × ℝ) × GenerationEnvironment N =>
      (y.1.1,y.2)) := measurable_fst.fst.prodMk measurable_snd
  have hr := (measurable_measurableRepairedInfiniteOffspringRun (N := N) n).comp hsrc
  have ht : Measurable (fun y : ((Fin N → ℝ) × ℝ) × GenerationEnvironment N =>
      y.1.2 + ∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN (y.2 t))) := by
    apply measurable_fst.snd.add
    apply Finset.measurable_sum
    intro t _
    exact measurable_const.max ((measurable_infiniteOffspringBatchSlotZeroNorm hN).comp
      ((measurable_pi_apply t).comp measurable_snd))
  have hp : Measurable (fun y : ((Fin N → ℝ) × ℝ) × GenerationEnvironment N =>
      (measurableRepairedInfiniteOffspringRun n (y.1.1,y.2),
        y.1.2 + ∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN (y.2 t)))) :=
    hr.prodMk ht
  have hh := (measurable_reciprocalCountDeficit (N := N)).comp hp
  simpa only [Function.comp_def] using hh

lemma integral_run_count_deficit_le_pow {N : ℕ} (hN : 0 < N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hgood : ∀ᵐ batch ∂generationBatchLaw μ N, IsGoodInfiniteOffspringBatch batch)
    (hfirst : ∀ᵐ batch ∂generationBatchLaw μ N, ∀ i, survive (batch i) 0)
    (R : ℝ) (n : ℕ) (x : Fin N → ℝ) (a : ℝ) (hz : 0 < belowThresholdCount x a) :
    (∫ ω : GenerationEnvironment N,
      reciprocalCountDeficit (measurableRepairedInfiniteOffspringRun n (x,ω))
        (a + ∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN (ω t)))
      ∂generationEnvironmentLaw μ N) ≤
      (1 - μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ R} / 2)^n * reciprocalCountDeficit x a := by
  classical
  have := generationEnvironmentLaw_isProbability μ N
  let r : ℝ := 1 - μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ R} / 2
  have hr : 0 ≤ r := by
    have h : μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ R} ≤ 1 := measureReal_le_one
    dsimp [r]
    linarith
  induction n generalizing x a with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, one_mul,
      measurableRepairedInfiniteOffspringRun, integral_const, probReal_univ, smul_eq_mul]
    exact le_rfl
  | succ n ih =>
    let after : GenerationBatch N → Fin N → ℝ := fun b =>
      measurableRepairedInfiniteOffspringRun 1 (x,fun _ => b)
    let start : GenerationBatch N → ℝ := fun b =>
      a + max R (infiniteOffspringBatchSlotZeroNorm hN b)
    let F : GenerationBatch N × GenerationEnvironment N → ℝ := fun y =>
      reciprocalCountDeficit (measurableRepairedInfiniteOffspringRun n (after y.1,y.2))
        (start y.1 + ∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN (y.2 t)))
    have ha : Measurable after :=
      (measurable_measurableRepairedInfiniteOffspringRun (N := N) 1).comp
        (measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id))
    have hs : Measurable start :=
      measurable_const.add (measurable_const.max (measurable_infiniteOffspringBatchSlotZeroNorm hN))
    have hsource : Measurable (fun y : GenerationBatch N × GenerationEnvironment N =>
        ((after y.1,start y.1),y.2)) :=
      ((ha.comp measurable_fst).prodMk (hs.comp measurable_fst)).prodMk measurable_snd
    have hF0 := (measurable_run_count_deficit hN R n).comp hsource
    have hF : Measurable F := by simpa only [Function.comp_def,F] using hF0
    have hiF : Integrable F ((generationBatchLaw μ N).prod (generationEnvironmentLaw μ N)) := by
      apply (integrable_const (c := (1 : ℝ))).mono' hF.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun y => by
        change ‖reciprocalCountDeficit _ _‖ ≤ 1
        rw [Real.norm_eq_abs,abs_of_nonneg (reciprocalCountDeficit_bounds hN _ _).1]
        exact (reciprocalCountDeficit_bounds hN _ _).2
    have hgmeas0 := (measurable_reciprocalCountDeficit (N := N)).comp (ha.prodMk hs)
    simp only [Function.comp_def] at hgmeas0
    have hgint : Integrable (fun b => reciprocalCountDeficit (after b) (start b)) (generationBatchLaw μ N) := by
      apply (integrable_const (c := (1 : ℝ))).mono' hgmeas0.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun b => by
        rw [Real.norm_eq_abs,abs_of_nonneg (reciprocalCountDeficit_bounds hN _ _).1]
        exact (reciprocalCountDeficit_bounds hN _ _).2
    have hpoint : ∀ᵐ b ∂generationBatchLaw μ N,
        (∫ ω, F (b,ω) ∂generationEnvironmentLaw μ N) ≤
          r^n * reciprocalCountDeficit (after b) (start b) := by
      filter_upwards [hgood,hfirst] with b hb hf
      have hnew : 0 < belowThresholdCount (after b) (start b) := by
        have hh := infiniteOffspringTransition_count_below_growth hN x b hb hf a R
        have hpos : 0 < min N ((Finset.univ.filter fun i => x i ≤ a).card +
            (Finset.univ.filter fun i => x i ≤ a ∧ survive (b i) 1 ∧ value' (b i) 1 ≤ R).card) := by
          exact lt_min hN (Nat.add_pos_left hz _)
        have he : after b = infiniteOffspringTransition x b hb := repaired_run_one_eq_of_good x b hb
        simpa only [belowThresholdCount,after,start,he] using hpos.trans_le hh
      have hh := ih (after b) (start b) hnew
      simpa only [F,r] using hh
    have hid (ω : GenerationEnvironment N) : F (ω 0,generationEnvironmentShift ω) =
        reciprocalCountDeficit (measurableRepairedInfiniteOffspringRun (n+1) (x,ω))
          (a + ∑ t ∈ Finset.range (n+1), max R (infiniteOffspringBatchSlotZeroNorm hN (ω t))) := by
      dsimp only [F,after,start]
      rw [repairedRun_head_split n x ω]
      congr 1
      rw [Finset.sum_range_succ']
      simp only [generationEnvironmentShift]
      ring
    have hpair : Measurable (fun ω : GenerationEnvironment N => (ω 0,generationEnvironmentShift ω)) :=
      (measurable_pi_apply 0).prodMk (Measurable.of_eval fun _ => measurable_pi_apply _)
    have htransport : (∫ ω : GenerationEnvironment N,
        reciprocalCountDeficit (measurableRepairedInfiniteOffspringRun (n+1) (x,ω))
          (a + ∑ t ∈ Finset.range (n+1), max R (infiniteOffspringBatchSlotZeroNorm hN (ω t)))
        ∂generationEnvironmentLaw μ N) =
        ∫ b, ∫ ω, F (b,ω) ∂generationEnvironmentLaw μ N ∂generationBatchLaw μ N := by
      calc
        _ = ∫ ω, F (ω 0,generationEnvironmentShift ω) ∂generationEnvironmentLaw μ N :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω => (hid ω).symm)
        _ = ∫ y, F y ∂(generationEnvironmentLaw μ N).map
            (fun ω => (ω 0,generationEnvironmentShift ω)) :=
          (integral_map hpair.aemeasurable hF.aestronglyMeasurable).symm
        _ = ∫ y, F y ∂(generationBatchLaw μ N).prod (generationEnvironmentLaw μ N) := by
          rw [head_shift_map μ]
        _ = _ := integral_prod F hiF
    rw [htransport]
    calc
      _ ≤ ∫ b, r^n * reciprocalCountDeficit (after b) (start b) ∂generationBatchLaw μ N :=
        integral_mono_ae hiF.integral_prod_left (hgint.const_mul _) hpoint
      _ = r^n * ∫ b, reciprocalCountDeficit (after b) (start b) ∂generationBatchLaw μ N := integral_const_mul _ _
      _ ≤ r^n * (r * reciprocalCountDeficit x a) :=
        mul_le_mul_of_nonneg_left (integral_reciprocalCountDeficit_oneStep_le hN μ hgood hfirst x a R hz)
          (pow_nonneg hr n)
      _ = _ := by simp only [pow_succ]; ring

private lemma scaled_count_deficit_ge_one {N : ℕ} (hN : 2 ≤ N)
    (x : Fin N → ℝ) (a : ℝ) (hz : belowThresholdCount x a < N) :
    1 ≤ (N : ℝ)^2 * reciprocalCountDeficit x a := by
  let m := max 1 (belowThresholdCount x a)
  have hm : 0 < m := by dsimp [m]; omega
  have hmN : m < N := max_lt (by omega) hz
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsep : (m : ℝ)+1 ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hmN)
  have hratio : 1 ≤ (N : ℝ)/(m : ℝ) := (le_div_iff₀ hmR).mpr (by linarith)
  have hid : (N : ℝ)^2 * (1/(m : ℝ)-1/(N : ℝ)) =
      ((N : ℝ)/(m : ℝ)) * ((N : ℝ)-(m : ℝ)) := by
    field_simp
  change 1 ≤ (N : ℝ)^2 * (1/(m : ℝ)-1/(N : ℝ))
  rw [hid]
  have hd : 1 ≤ (N : ℝ)-(m : ℝ) := by linarith
  simpa only [one_mul] using (mul_le_mul hratio hd (by norm_num) (by linarith : (0 : ℝ) ≤ (N : ℝ)/(m : ℝ)))

lemma measure_run_above_growth_threshold_le {N : ℕ} (hN : 2 ≤ N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hgood : ∀ᵐ batch ∂generationBatchLaw μ N, IsGoodInfiniteOffspringBatch batch)
    (hfirst : ∀ᵐ batch ∂generationBatchLaw μ N, ∀ i, survive (batch i) 0)
    (R : ℝ) (n : ℕ) (x : Fin N → ℝ) (a : ℝ) (hz : 0 < belowThresholdCount x a) :
    generationEnvironmentLaw μ N {ω | ∃ i,
      a + ∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm (by omega : 0 < N) (ω t)) <
        measurableRepairedInfiniteOffspringRun n (x,ω) i} ≤
      ENNReal.ofReal ((N : ℝ)^2 * (1-μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ R}/2)^n) := by
  classical
  have := generationEnvironmentLaw_isProbability μ N
  have hN0 : 0 < N := by omega
  let g : GenerationEnvironment N → ℝ := fun ω =>
    reciprocalCountDeficit (measurableRepairedInfiniteOffspringRun n (x,ω))
      (a + ∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN0 (ω t)))
  have hsrc : Measurable (fun ω : GenerationEnvironment N => ((x,a),ω)) :=
    measurable_const.prodMk measurable_id
  have hg0 := (measurable_run_count_deficit hN0 R n).comp hsrc
  have hg : Measurable g := by simpa only [Function.comp_def,g] using hg0
  have hig : Integrable g (generationEnvironmentLaw μ N) := by
    apply (integrable_const (c := (1 : ℝ))).mono' hg.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => by
      change ‖reciprocalCountDeficit _ _‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (reciprocalCountDeficit_bounds hN0 _ _).1]
      exact (reciprocalCountDeficit_bounds hN0 _ _).2
  have hnonneg : ∀ ω, 0 ≤ g ω := fun ω => (reciprocalCountDeficit_bounds hN0 _ _).1
  have hm := (hig.const_mul ((N : ℝ)^2)).measure_le_integral
    (Filter.Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hnonneg ω))
    (s := {ω | ∃ i,
      a + ∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN0 (ω t)) <
        measurableRepairedInfiniteOffspringRun n (x,ω) i})
    (by
      intro ω hω
      obtain ⟨i,hi⟩ := hω
      apply scaled_count_deficit_ge_one hN
      apply lt_of_le_of_ne (belowThresholdCount_le _ _)
      intro heq
      have hall : (Finset.univ.filter fun j => measurableRepairedInfiniteOffspringRun n (x,ω) j ≤
          a + ∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN0 (ω t))) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        simpa only [belowThresholdCount,Finset.card_univ,Fintype.card_fin] using heq.ge
      have hmem := (Finset.mem_filter.mp (hall.symm ▸ Finset.mem_univ i)).2
      exact (not_lt_of_ge hmem) hi)
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_const_mul]
  have hpow : 0 ≤ (1-μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ R}/2)^n := by
    apply pow_nonneg
    have h : μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ R} ≤ 1 := measureReal_le_one
    linarith
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (integral_run_count_deficit_le_pow hN0 μ hgood hfirst R n x a hz).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (reciprocalCountDeficit_bounds hN0 x a).2 hpow)

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
