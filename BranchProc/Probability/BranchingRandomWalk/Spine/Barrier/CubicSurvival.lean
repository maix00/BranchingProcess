/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.StableLower
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tube.Corridor.Concentration

/-!
# Constant-barrier survival at the cubic scale

## Public declarations

* `markedCount_probability_le_survival_of_support`: A marked count supported on H is positive only on true survival in H.
* `markedCount_survival_ge_of_moments`: Cauchy--Schwarz transfers first and second moments to a survival lower bound.
* `eventually_constantBarrier_survival_ge_exp_cubic`: Under centered finite spine variance and marked tail, survival below n^(1/3) is bounded below exponentially.
* `eventually_log_nat_add_one_le_cubic`: Eventually log(n+1) ≤ n^(1/3).
* `eventually_constantBarrier_survival_ge_exp_cubic_simple`: Survival below n^(1/3) ≥ exp(−C n^(1/3)) for some C>0.

B. Mallein, *Branching random walk with selection at critical rate*,
arXiv:1502.07390v3, proof of Lemma 4.5 (p. 23), reflected potential
convention. The corrected endpoint uses f_t, and after the grid the
argument needs only the single killing boundary. The weaker cubic
survival bound, rather than uniform positive survival, suffices here.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open scoped _root_.ENNReal _root_.Topology _root_.Classical
set_option backward.isDefEq.respectTransparency false

theorem markedCount_probability_le_survival_of_support {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (n : ℕ) (H : Set (Fin (n+1) → ℝ))
    (F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞)
    (hF : Measurable F) (hunit : ∀ p, F p ≤ 1)
    (hsupp : ∀ p, F p ≠ 0 → p.1 ∈ H) :
    State.treeKernel (offspringKernel φ μ) (some 0)
      {t | State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
        n F t ≠ 0} ≤
      offspringFieldLaw μ (hasPathHistoryIn φ n 0
        H) := by
  let C := State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n F
  have hC : Measurable C :=
    (State.markedPathCount_measurable 0 _ (relativeSpinalWeight_measurable_fixedSlot realPotential)
      n hF).mono (State.treeFiltration.le n) le_rfl
  have ht : Measurable (stateTree (fun (x : ℝ) (e : E) => x+φ e) 0 :
      StepField ι E → List ι → Option ℝ) :=
    (stateTree_measurable (fun (x : ℝ) (e : E) => x+φ e)
      (measurable_fst.add (φ.measurable_toFun.comp measurable_snd))).comp
        (measurable_const.prodMk measurable_id)
  have hset : MeasurableSet {t | State.markedPathCount 0
      (relativeSpinalWeight (ι := ι) realPotential) n F t ≠ 0} :=
    by
      convert (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage hC using 1
      ext t
      simp only [Set.mem_preimage,Set.mem_compl_iff,Set.mem_singleton_iff,Set.mem_ofPred_eq]
      rfl
  rw [← map_stateTree_law φ μ 0,Measure.map_apply ht hset]
  apply measure_mono
  intro field hf
  let G : (Fin (n+1) → ℝ) → ℝ≥0∞ :=
    H.indicator (fun _ => 1)
  have hFG (h : Fin (n+1) → ℝ) (m : Fin n → ℝ) : F (h,m) ≤ G h := by
    by_cases hp : F (h,m)=0
    · rw [hp]; exact bot_le
    · simpa only [G, Set.indicator_of_mem (hsupp (h,m) hp)] using hunit (h,m)
  have hle : C (stateTree (fun (x : ℝ) (e : E) => x+φ e) 0 field) ≤ pathGeneration φ n G 0 field := by
    rw [← markedPathCount_statePayoff φ 0 0 (relativeSpinalWeight (ι := ι) realPotential) n G field]
    unfold C State.markedPathCount
    apply tsum_le_tsum
    intro z
    dsimp only
    split_ifs
    · exact hFG _ _
    · exact le_rfl
  have hnonzero : pathGeneration φ n G 0 field ≠ 0 := by
    intro hz
    exact hf (le_antisymm (hle.trans_eq hz) bot_le)
  exact (pathGeneration_ne_zero_iff_hasPathHistoryIn φ n 0 _ field).mp hnonzero

theorem markedCount_survival_ge_of_moments {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (n : ℕ) (H : Set (Fin (n+1) → ℝ))
    (F : (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞)
    (hF : Measurable F) (hunit : ∀ p, F p ≤ 1)
    (hsupp : ∀ p, F p ≠ 0 → p.1 ∈ H) (A B : ℝ)
    (hm : ENNReal.ofReal (Real.exp A) ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
        n F t ∂State.treeKernel (offspringKernel φ μ) (some 0))
    (hs : (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
        n F t)^2 ∂State.treeKernel (offspringKernel φ μ) (some 0)) ≤
        ENNReal.ofReal (Real.exp B)) :
    ENNReal.ofReal (Real.exp (2*A-B)) ≤
      offspringFieldLaw μ (hasPathHistoryIn φ n 0 H) := by
  let C := State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
    n F
  have hC : Measurable C :=
    (State.markedPathCount_measurable 0 _ (relativeSpinalWeight_measurable_fixedSlot realPotential)
      n hF).mono (State.treeFiltration.le n) le_rfl
  have hpz := measure_ne_zero_ge_lintegral_sq_div_lintegral_sq
    (State.treeKernel (offspringKernel φ μ) (some 0)) C hC _
    (ENNReal.ofReal (Real.exp B)) rfl hs (by positivity) ENNReal.ofReal_ne_top
  apply le_trans ?_ (hpz.trans (markedCount_probability_le_survival_of_support φ μ n H F hF hunit hsupp))
  have hpow := pow_le_pow_left' hm 2
  apply le_trans ?_ (ENNReal.div_le_div_right hpow (ENNReal.ofReal (Real.exp B)))
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg A),← ENNReal.ofReal_div_of_pos (Real.exp_pos B)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_nat_mul,← Real.exp_sub]
  norm_num only [Nat.cast_ofNat]
  exact le_rfl


open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor
open BranchProc.Skorokhod.PathClass.StepCorridor

theorem eventually_constantBarrier_survival_ge_exp_cubic
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw φ (-1) μ) = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂(tiltedPotentialLaw φ (-1) μ))
    (htail : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
        {z | Real.log (1 + Real.exp ((n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      ENNReal.ofReal (Real.exp (-C*a - Real.log ((n:ℝ)+1))) ≤
        offspringFieldLaw μ (hasPathHistoryIn φ n 0
          {h | ∀ j : Fin (n+1), h j ≤ a}) := by
  let lower := ContinuousMap.const unitInterval (-1 : ℝ)
  let upper := ContinuousMap.const unitInterval (1 : ℝ)
  let B := -(1/2:ℝ) - Real.pi^2/2 *
    continuousBoundaryRealEnergy 2 lower upper *
    (∫ x, x^2 ∂tiltedPotentialLaw φ (-1) μ) - 1
  refine ⟨4+2*|B|, by positivity, ?_⟩
  have hratio : Tendsto (fun n : ℕ => (n:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (div_self (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)).symm
  have hf := eventually_movingCorridor_endpoint_firstMoment_lower_at_cubic_scale φ μ hb
    hcenter hvar lower upper 0 (1/2) (by intro t; norm_num [lower,upper])
    (by norm_num [lower]) (by norm_num [upper]) (by norm_num [lower])
    (by norm_num [upper]) (by norm_num) id id tendsto_id (t := 1) (by norm_num)
    (by simpa using hratio) (fun n => (n:ℝ)^(1/3:ℝ)) (by simpa using htail)
    (η := 1) (by norm_num)
  filter_upwards [hf,eventually_gt_atTop (0:ℕ)] with n hfn hn
  dsimp only
  let a := (n:ℝ)^(1/3:ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let F : ((Fin (n+1) → ℝ) × (Fin n → ℝ)) → ℝ≥0∞ :=
    {p | (∀ j : Fin (n+1),
        (if j.val=n then max (-a) (-(1/2:ℝ)*a) else -a) ≤ p.1 j ∧
        p.1 j ≤ (if j.val=n then min a ((1/2:ℝ)*a) else a)) ∧
      ∀ j, p.2 j ≤ Real.log (1+Real.exp a)}.indicator (fun _ => 1)
  have hm : ENNReal.ofReal (Real.exp (B*a)) ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n F t
        ∂State.treeKernel (offspringKernel φ μ) (some 0) := by
    simpa [B,F,a,lower,upper] using hfn
  have hF : Measurable F := by
    apply measurable_const.indicator
    exact measurableSet_markedGridCorridor
      (fun k => if k=n then max (-a) (-(1/2:ℝ)*a) else -a)
      (fun k => if k=n then min a ((1/2:ℝ)*a) else a) (Real.log (1+Real.exp a)) n
  have hu (p) : F p ≤ 1 := by
    simp only [F,Set.indicator_apply]
    split_ifs <;> simp
  have hsupp (p) (hp : F p ≠ 0) : ∀ j : Fin (n+1), -a ≤ p.1 j ∧ p.1 j ≤ a := by
    intro j
    unfold F at hp
    simp only [Set.indicator_apply] at hp
    split at hp
    · rename_i h
      have hj := h.1 j
      split_ifs at hj with hc
      · exact ⟨(le_max_left _ _).trans hj.1,hj.2.trans (min_le_left _ _)⟩
      · exact hj
    · exact (hp rfl).elim
  have hmark (p) (hp : F p ≠ 0) : ∀ j : Fin n, p.2 j ≤ Real.log (1+Real.exp a) := by
    unfold F at hp
    simp only [Set.indicator_apply] at hp
    split at hp
    · rename_i h
      exact h.2
    · exact (hp rfl).elim
  let := tiltedIncrementFieldLaw_isProbability φ μ hb
  have hs := markedCount_secondMoment_le_of_suffix_exponentialEnvelope φ μ hb n
    (fun _ => -a) (fun _ => a) a hF hu hsupp hmark (fun _ => 0)
    (by intro k hk y; simp only [Real.exp_zero, ENNReal.ofReal_one]; exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    (3*a) (Real.log ((n:ℝ)+1)) (by positivity)
    (by intro k hk; linarith)
    (by rw [Real.exp_log (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one])
  have hp := markedCount_survival_ge_of_moments φ μ n {h | ∀ j : Fin (n+1), h j ≤ a}
    F hF hu (fun p hp j => (hsupp p hp j).2) (B*a) (a+0+3*a+Real.log ((n:ℝ)+1)) hm hs
  apply le_trans ?_ hp
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hB := neg_abs_le B
  nlinarith [mul_nonneg (sub_nonneg.mpr hB) ha]


theorem eventually_log_nat_add_one_le_cubic :
    ∀ᶠ n : ℕ in atTop, Real.log ((n:ℝ)+1) ≤ (n:ℝ)^(1/3:ℝ) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [h,eventually_ge_atTop (8:ℕ)] with n hn hn8
  have hnR : (8:ℝ) ≤ n := by exact_mod_cast hn8
  have hp : (0:ℝ)<n := by linarith
  change ‖Real.log (n:ℝ)‖ ≤ (1/2:ℝ)*‖(n:ℝ)^(1/3:ℝ)‖ at hn
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at hn
  have hlog := Real.log_le_log (by positivity : 0 < (n:ℝ)+1)
    (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

theorem eventually_constantBarrier_survival_ge_exp_cubic_simple
    {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace E] (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    (hcenter : ∫ x, x ∂(tiltedPotentialLaw φ (-1) μ) = 0)
    (hvar : 0 < ∫ x, x ^ 2 ∂(tiltedPotentialLaw φ (-1) μ))
    (htail : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
        {z | Real.log (1 + Real.exp ((n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let a := (n:ℝ)^(1/3:ℝ)
      ENNReal.ofReal (Real.exp (-C*a)) ≤
        offspringFieldLaw μ (hasPathHistoryIn φ n 0
          {h | ∀ j : Fin (n+1), h j ≤ a}) := by
  obtain ⟨C,hC,h⟩ := eventually_constantBarrier_survival_ge_exp_cubic φ μ hb hcenter hvar htail
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h,eventually_log_nat_add_one_le_cubic] with n hn hl
  dsimp only at *
  refine le_trans ?_ hn
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith

end ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
end BranchProc
