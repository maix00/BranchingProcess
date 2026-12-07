/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Environment.Basic
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Transition
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Run
public import BranchProc.Combinatorics.BranchingWalk.Step.Selection.Finite
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Selection cost when the other parents supply too few bounded children

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart`:

* `insufficientOffspringCost S b` is sum_i (Xi_i(0))_+ 1_{G_i}, where
  G_i means the S-children of all parents except i number less than N.
* `insufficientOffspringCost_nonneg` and `measurable_insufficientOffspringCost`
  give nonnegativity and measurability for measurable finite step selections.
* `transition_le_add_insufficientOffspringCost`: if all parents are at most R
  and S-child displacements are at most M >= 0, the actual selected population
  is at most R+M+insufficientOffspringCost. No finite bound on other offspring
  and no ordering of their displacements is needed.
* `integrable_insufficientOffspringCost`: a first moment of the positive
  slot-zero displacement suffices for this cost to be integrable.
* `integral_insufficientOffspringCost_eq`: under the canonical independent
  batch law, E[cost] = sum_i E[(Xi_0)_+] P(G_i). Dependence between a parent's
  displacement and its own retained-child count is allowed.
* `eventually_integral_insufficientOffspringCost_le_exp`: if S has bounded
  child count with mean greater than one, then for some c > 0,
  E[cost] <= N E[(Xi_0)_+] exp(-c N) eventually. No second moment is used.
* `run_le_add_insufficientOffspringCost`: the zero-initial actual run obeys
  X_n(i) <= n M + sum_{t<n} cost(batch_t), on every lawful batch sequence.

This is a first-moment cost refinement for the restart argument of B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2 §4.4,
pp.18–19. The omitted-parent event is distinct from the cycle's failure event;
it does not assert independence between the latter and its displacement.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.NNReal

noncomputable def insufficientOffspringCost (S : Step.FiniteSelection ℕ ℝ)
    {N : ℕ} (batch : GenerationBatch N) : ℝ :=
  ∑ i : Fin N, if (∑ j ∈ Finset.univ.erase i, ((S (batch j)).card : ℝ)) < N
    then max (value' (batch i) 0) 0 else 0

theorem insufficientOffspringCost_nonneg (S : Step.FiniteSelection ℕ ℝ)
    {N : ℕ} (batch : GenerationBatch N) : 0 ≤ insufficientOffspringCost S batch := by
  classical
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

theorem measurable_insufficientOffspringCost (S : Step.FiniteSelection ℕ ℝ)
    (hS : Measurable S.select) (N : ℕ) :
    Measurable (insufficientOffspringCost S (N := N)) := by
  classical
  have hc : Measurable (fun ξ : Step ℕ ℝ => ((S ξ).card : ℝ)) :=
    (measurable_of_countable fun s : Finset ℕ => (s.card : ℝ)).comp hS
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_lt
    (Finset.measurable_sum _ (fun j _ => hc.comp (measurable_pi_apply j))) measurable_const)
    (((value'_measurable 0).comp (measurable_pi_apply i)).max measurable_const) measurable_const

theorem transition_le_add_insufficientOffspringCost
    (S : Step.FiniteSelection ℕ ℝ) {N : ℕ}
    (position : Fin N → ℝ) (batch : GenerationBatch N)
    (hgood : IsGoodInfiniteOffspringBatch batch)
    (hfirst : ∀ i, survive (batch i) 0) (R M : ℝ) (hM : 0 ≤ M)
    (hposition : ∀ i, position i ≤ R)
    (hbounded : ∀ ξ j, j ∈ S ξ → value' ξ j ≤ M) (i : Fin N) :
    infiniteOffspringTransition position batch hgood i ≤
      R + M + insufficientOffspringCost S batch := by
  classical
  by_cases henough : N ≤ ∑ j : Fin N, (S (batch j)).card
  · have h := infiniteOffspringTransition_le_of_bounded_children position batch hgood
      (fun j => S (batch j)) R M hposition
      (fun j k hk => S.mem_support (batch j) hk) (fun j k hk => hbounded _ k hk) henough i
    exact h.trans (le_add_of_nonneg_right (insufficientOffspringCost_nonneg S batch))
  · have hsmall : (∑ j : Fin N, (S (batch j)).card) < N := Nat.lt_of_not_ge henough
    have hothers (j : Fin N) :
        (∑ k ∈ Finset.univ.erase j, ((S (batch k)).card : ℝ)) < N := by
      have hle : (∑ k ∈ Finset.univ.erase j, (S (batch k)).card) ≤
          ∑ k : Fin N, (S (batch k)).card :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset j Finset.univ)
      exact_mod_cast hle.trans_lt hsmall
    have hcost : insufficientOffspringCost S batch =
        ∑ j : Fin N, max (value' (batch j) 0) 0 := by
      unfold insufficientOffspringCost
      apply Finset.sum_congr rfl
      intro j _
      simp only [hothers j, ite_true]
    have hdisp (j : Fin N) : value' (batch j) 0 ≤
        ∑ k : Fin N, max (value' (batch k) 0) 0 :=
      (le_max_left (value' (batch j) 0) 0).trans (Finset.single_le_sum
        (fun k _ => show 0 ≤ max (value' (batch k) 0) 0 from le_max_right _ _)
        (Finset.mem_univ j))
    have h := infiniteOffspringTransition_le_of_bounded_children position batch hgood
      (fun _ => {0}) R (∑ j : Fin N, max (value' (batch j) 0) 0) hposition
      (fun j k hk => by simpa only [Finset.mem_singleton.mp hk] using hfirst j)
      (fun j k hk => by simpa only [Finset.mem_singleton.mp hk] using hdisp j)
      (by simp) i
    rw [hcost]
    linarith

theorem run_le_add_insufficientOffspringCost
    (S : Step.FiniteSelection ℕ ℝ) {N : ℕ} (rows : GenerationEnvironment N)
    (hgood : ∀ t, IsGoodInfiniteOffspringBatch (rows t))
    (hfirst : ∀ t i, survive (rows t i) 0) (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ ξ j, j ∈ S ξ → value' ξ j ≤ M) (n : ℕ) (i : Fin N) :
    infiniteOffspringRun rows hgood (fun _ => 0) n i ≤
      (n : ℝ)*M + ∑ t ∈ Finset.range n, insufficientOffspringCost S (rows t) := by
  induction n generalizing i with
  | zero => simp [infiniteOffspringRun]
  | succ n ih =>
    rw [infiniteOffspringRun_succ]
    have h := transition_le_add_insufficientOffspringCost S
      (infiniteOffspringRun rows hgood (fun _ => 0) n) (rows n) (hgood n)
      (hfirst n) _ M hM (fun j => ih j) hbounded i
    apply h.trans_eq
    rw [Finset.sum_range_succ]
    push_cast
    ring

theorem integrable_insufficientOffspringCost (S : Step.FiniteSelection ℕ ℝ)
    (hS : Measurable S.select) (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hZ : Integrable (fun ξ : Step ℕ ℝ => max (value' ξ 0) 0) μ) (N : ℕ) :
    Integrable (insufficientOffspringCost S (N := N)) (generationBatchLaw μ N) := by
  classical
  have hcoord (i : Fin N) : HasLaw (fun batch : GenerationBatch N => batch i) μ
      (generationBatchLaw μ N) :=
    ⟨(measurable_pi_apply i).aemeasurable, generationBatchLaw_parent_marginal μ i⟩
  have hi (i : Fin N) : Integrable (fun batch : GenerationBatch N =>
      max (value' (batch i) 0) 0) (generationBatchLaw μ N) :=
    (hcoord i).integrable_comp hZ
  apply (integrable_finsetSum Finset.univ (fun i _ => hi i)).mono'
    (measurable_insufficientOffspringCost S hS N).aestronglyMeasurable
  filter_upwards [] with batch
  rw [Real.norm_eq_abs, abs_of_nonneg (insufficientOffspringCost_nonneg S batch)]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> simp only [le_refl, le_max_iff, le_refl, or_true]

/-- The cost of one family factors against the insufficient count of the
other families. No independence inside a single family is assumed. -/
theorem integral_insufficientOffspringCost_eq (S : Step.FiniteSelection ℕ ℝ)
    (hS : Measurable S.select) (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hZ : Integrable (fun ξ : Step ℕ ℝ => max (value' ξ 0) 0) μ) (N : ℕ) :
    (∫ batch, insufficientOffspringCost S batch ∂generationBatchLaw μ N) =
      ∑ i : Fin N, (∫ ξ, max (value' ξ 0) 0 ∂μ) * (generationBatchLaw μ N).real
        {batch | (∑ j ∈ Finset.univ.erase i, ((S (batch j)).card : ℝ)) < N} := by
  classical
  let Z := fun ξ : Step ℕ ℝ => max (value' ξ 0) 0
  let K := fun ξ : Step ℕ ℝ => ((S ξ).card : ℝ)
  let P := generationBatchLaw μ N
  have hZm : Measurable Z := (value'_measurable 0).max measurable_const
  have hKm : Measurable K :=
    (measurable_of_countable fun s : Finset ℕ => (s.card : ℝ)).comp hS
  have hcoord (i : Fin N) : HasLaw (fun batch : GenerationBatch N => batch i) μ P :=
    ⟨(measurable_pi_apply i).aemeasurable, generationBatchLaw_parent_marginal μ i⟩
  have hZi (i : Fin N) : Integrable (fun batch : GenerationBatch N => Z (batch i)) P :=
    (hcoord i).integrable_comp hZ
  have hG (i : Fin N) : MeasurableSet
      {batch : GenerationBatch N | (∑ j ∈ Finset.univ.erase i, K (batch j)) < N} :=
    measurableSet_lt (Finset.measurable_sum _
      (fun j _ => hKm.comp (measurable_pi_apply j))) measurable_const
  unfold insufficientOffspringCost
  rw [integral_finsetSum Finset.univ]
  · apply Finset.sum_congr rfl
    intro i _
    let F := fun j (batch : GenerationBatch N) =>
      if j = i then Z (batch j) else K (batch j)
    have hFm (j : Fin N) : Measurable (F j) := by
      by_cases h : j = i
      · subst j
        simpa only [F, ite_true, Function.comp_def] using hZm.comp (measurable_pi_apply i)
      · simpa only [F, h, ite_false, Function.comp_def] using hKm.comp (measurable_pi_apply j)
    have hFi : iIndepFun F P :=
      (generationBatchLaw_parent_independent μ N).comp
        (fun j ξ => if j = i then Z ξ else K ξ)
        (fun j => by by_cases h : j = i <;> simp only [h, ite_true, ite_false]
                     <;> first | exact hZm | exact hKm)
    have hi := hFi.indepFun_finsetSum_of_notMem hFm (Finset.notMem_erase i Finset.univ)
    have hsum : (∑ j ∈ Finset.univ.erase i, F j) =
        (fun batch => ∑ j ∈ Finset.univ.erase i, K (batch j)) := by
      ext batch
      simp only [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j hj
      simp [F, (Finset.mem_erase.mp hj).1]
    rw [hsum] at hi
    have hi' : IndepFun (fun batch : GenerationBatch N => Z (batch i))
        (fun batch => (Set.Iio (N : ℝ)).indicator (fun _ => (1 : ℝ))
          (∑ j ∈ Finset.univ.erase i, K (batch j))) P := by
      simpa only [F, ite_true, Function.comp_def, id_eq] using
        hi.symm.comp measurable_id (measurable_const.indicator measurableSet_Iio)
    have hfac := hi'.integral_fun_mul_eq_mul_integral (hZi i).aestronglyMeasurable
      ((measurable_const.indicator measurableSet_Iio).comp
        (Finset.measurable_sum _ (fun j _ => hKm.comp (measurable_pi_apply j)))).aestronglyMeasurable
    have hm := (hcoord i).integral_comp hZm.aestronglyMeasurable
    change (∫ batch, Z (batch i) ∂P) = ∫ ξ, Z ξ ∂μ at hm
    have heq : (fun batch : GenerationBatch N =>
        if (∑ j ∈ Finset.univ.erase i, K (batch j)) < N then Z (batch i) else 0) =
        (fun batch => Z (batch i) *
          (Set.Iio (N : ℝ)).indicator (fun _ => (1 : ℝ))
            (∑ j ∈ Finset.univ.erase i, K (batch j))) := by
      ext batch
      by_cases h : (∑ j ∈ Finset.univ.erase i, K (batch j)) < N <;>
        simp only [Set.indicator, Set.mem_Iio, h, ite_true, ite_false, mul_one, mul_zero]
    change (∫ batch, (if (∑ j ∈ Finset.univ.erase i, K (batch j)) < N
      then Z (batch i) else 0) ∂P) = _
    rw [heq, hfac, hm]
    congr 1
    change (∫ batch, {batch : GenerationBatch N |
      (∑ j ∈ Finset.univ.erase i, K (batch j)) < N}.indicator
        (fun _ => (1 : ℝ)) batch ∂P) = _
    simpa only [smul_eq_mul, mul_one, P, K] using integral_indicator_const (1 : ℝ) (hG i)
  · intro i _
    convert (hZi i).indicator (hG i) using 1
    ext batch
    rfl

private lemma eventually_measure_other_count_lt_exp
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (L : ℕ) (hcap : S.IsBoundedBy L)
    (hmean : 1 < ∫ ξ, ((S ξ).card : ℝ) ∂μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ i : Fin N,
      (generationBatchLaw μ N).real
        {batch | (∑ j ∈ Finset.univ.erase i, ((S (batch j)).card : ℝ)) < N} ≤
      Real.exp (-c*N) := by
  classical
  let K := fun ξ : Step ℕ ℝ => ((S ξ).card : ℝ)
  let m := ∫ ξ, K ξ ∂μ
  have hKm : Measurable K :=
    (measurable_of_countable fun s : Finset ℕ => (s.card : ℝ)).comp hS
  have hKb : ∀ ξ, K ξ ∈ Set.Icc 0 (L : ℝ) := fun ξ =>
    ⟨Nat.cast_nonneg _, by change ((S ξ).card : ℝ) ≤ L; exact_mod_cast hcap ξ⟩
  have hKI : Integrable K μ := Integrable.of_mem_Icc 0 L hKm.aemeasurable
    (Filter.Eventually.of_forall hKb)
  have hm : 1 < m := hmean
  have hmL : m ≤ L := by
    calc
      m ≤ ∫ _ : Step ℕ ℝ, (L : ℝ) ∂μ :=
        integral_mono_ae hKI (integrable_const _) (Filter.Eventually.of_forall fun ξ => (hKb ξ).2)
      _ = L := by simp
  have hL : 0 < L := by exact_mod_cast ((zero_lt_one.trans hm).trans_le hmL)
  let v : ℝ≥0 := ((L : ℝ≥0)/2)^2
  have hv : (0 : ℝ) < v := by dsimp [v]; positivity
  let c := (m-1)^2/(8*(v : ℝ))
  have hc : 0 < c := div_pos (sq_pos_of_pos (sub_pos.mpr hm)) (by positivity)
  refine ⟨c,hc,?_⟩
  have hmargin : ∀ᶠ N : ℕ in Filter.atTop, m ≤ ((m-1)/2)*(N : ℝ) :=
    ((_root_.tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (show 0 < (m-1)/2 by positivity)).eventually (Filter.eventually_ge_atTop m)
  filter_upwards [hmargin,Filter.eventually_ge_atTop (2 : ℕ)] with N hmargin hN
  intro i
  let P := generationBatchLaw μ N
  let _ : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (generationBatchLaw μ N))
  let ε := ((m-1)/2)*(N : ℝ)
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNm : (0 : ℝ) < (N : ℝ)-1 := by
    have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    linarith
  have hN1 : 1 ≤ N := by omega
  have hcoord (j : Fin N) : HasLaw (fun batch : GenerationBatch N => batch j) μ P :=
    ⟨(measurable_pi_apply j).aemeasurable, generationBatchLaw_parent_marginal μ j⟩
  have hmeanj (j : Fin N) : (∫ batch, K (batch j) ∂P) = m := by
    exact (hcoord j).integral_comp hKm.aestronglyMeasurable
  have hsg (j : Fin N) : HasSubgaussianMGF (fun batch : GenerationBatch N => m-K (batch j)) v P := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P)
      (hKm.comp (measurable_pi_apply j)).aemeasurable
      (Filter.Eventually.of_forall fun batch : GenerationBatch N => hKb (batch j))
    simp only [Function.comp_def] at h
    rw [hmeanj] at h
    have hn : HasSubgaussianMGF (-(fun batch : GenerationBatch N => K (batch j)-m)) v P := by
      simpa only [sub_zero,Real.nnNorm_natCast,v] using h.neg
    apply hn.congr
    filter_upwards [] with batch
    change -(K (batch j)-m) = m-K (batch j)
    ring
  have hind : iIndepFun (fun j (batch : GenerationBatch N) => m-K (batch j)) P :=
    (generationBatchLaw_parent_independent μ N).comp
      (fun _ ξ => m-K ξ) (fun _ => measurable_const.sub hKm)
  have hcenter (batch : GenerationBatch N) :
      (∑ j ∈ Finset.univ.erase i, (m-K (batch j))) =
        ((N : ℝ)-1)*m-(∑ j ∈ Finset.univ.erase i, K (batch j)) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i),Nat.cast_sub hN1,nsmul_eq_mul]
  have hincl : {batch : GenerationBatch N | (∑ j ∈ Finset.univ.erase i, K (batch j)) < N} ⊆
      {batch | ε ≤ ∑ j ∈ Finset.univ.erase i, (m-K (batch j))} := by
    intro batch hb
    change ε ≤ ∑ j ∈ Finset.univ.erase i, (m-K (batch j))
    rw [hcenter]
    change (∑ j ∈ Finset.univ.erase i, K (batch j)) < N at hb
    dsimp [ε]
    nlinarith
  have hH : P.real {batch : GenerationBatch N | ε ≤
        ∑ j ∈ Finset.univ.erase i, (m-K (batch j))} ≤
      Real.exp (-ε^2/(2*((N : ℝ)-1)*(v : ℝ))) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
      (s := Finset.univ.erase i) (c := fun _ => v) (fun j _ => hsg j)
      (show 0 ≤ ε by dsimp [ε]; positivity)
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast] at h
    rw [Nat.cast_sub hN1] at h
    simpa only [Nat.cast_one, mul_assoc] using h
  have hden : 0 < 2*((N : ℝ)-1)*(v : ℝ) := by positivity
  have hrate : c*(N : ℝ) ≤ ε^2/(2*((N : ℝ)-1)*(v : ℝ)) := by
    calc
      c*(N : ℝ) = ε^2/(2*(N : ℝ)*(v : ℝ)) := by
        dsimp [c,ε]
        field_simp [ne_of_gt hv, ne_of_gt hNp]
        ring
      _ ≤ ε^2/(2*((N : ℝ)-1)*(v : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden (by nlinarith)
  exact (measureReal_mono hincl).trans (hH.trans
    (Real.exp_le_exp.mpr (by rw [neg_div]; simpa only [neg_mul] using neg_le_neg hrate)))

/-- Bounded supercritical subfamilies make the omitted-parent cost exponentially
small in capacity, even when the extreme displacement has no second moment. -/
theorem eventually_integral_insufficientOffspringCost_le_exp
    (S : Step.FiniteSelection ℕ ℝ) (hS : Measurable S.select)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hZ : Integrable (fun ξ : Step ℕ ℝ => max (value' ξ 0) 0) μ)
    (L : ℕ) (hcap : S.IsBoundedBy L)
    (hmean : 1 < ∫ ξ, ((S ξ).card : ℝ) ∂μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
      (∫ batch, insufficientOffspringCost S batch ∂generationBatchLaw μ N) ≤
        (N : ℝ)*(∫ ξ, max (value' ξ 0) 0 ∂μ)*Real.exp (-c*N) := by
  obtain ⟨c,hc,hprob⟩ := eventually_measure_other_count_lt_exp S hS μ L hcap hmean
  refine ⟨c,hc,hprob.mono ?_⟩
  intro N hN
  rw [integral_insufficientOffspringCost_eq S hS μ hZ N]
  have hm : 0 ≤ ∫ ξ, max (value' ξ 0) 0 ∂μ :=
    integral_nonneg fun ξ => le_max_right _ _
  calc
    _ ≤ ∑ _i : Fin N, (∫ ξ, max (value' ξ 0) 0 ∂μ)*Real.exp (-c*N) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hN i) hm
    _ = _ := by simp [mul_assoc]

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart
