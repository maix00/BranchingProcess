/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tube.Corridor.MarkedRate
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.StableTail

/-!
# The original-law stable barrier survival lower bound

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier.eventually_measure_survival_ge_exp_of_critical_scale`:
  original stable attraction, the original weighted reproductive tail and
  critical balance give P(survival below θa_n j/n)≥
  exp(−(((−d C 2^α)/θ)^(1/α)+ε)a_n) eventually for every θ,ε>0.
  d and C come from the original scalar clock and stable reference law.

The actual first and second moments are combined by Cauchy–Schwarz, then
count positivity is transferred through the existing state-tree law to the
original raw BRW surviving-path event. B. Mallein, *N-branching random walk
with α-stable spine*, arXiv:1503.03762v2, Lemma 3.4, pp.10–11.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Barrier
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter BranchProc.MeasureTheory
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open scoped _root_.ENNReal _root_.Topology _root_.Classical
set_option backward.isDefEq.respectTransparency false

private noncomputable def payoff (θ width δ a : ℝ) (n : ℕ) :
    (Fin (n+1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞ :=
  {p : (Fin (n+1) → ℝ) × (Fin n → ℝ) | (∀ j : Fin (n+1), -(width*a)+(θ*a/n)*j ≤ p.1 j ∧ p.1 j ≤ (θ*a/n)*j) ∧
    ∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*a))}.indicator (fun _ => 1)

private theorem payoff_measurable (θ width δ a : ℝ) (n : ℕ) :
    Measurable (payoff θ width δ a n) := by
  apply measurable_const.indicator
  change MeasurableSet
    ({p : (Fin (n+1) → ℝ) × (Fin n → ℝ) | ∀ j : Fin (n+1),
        -(width*a)+(θ*a/n)*j ≤ p.1 j ∧ p.1 j ≤ (θ*a/n)*j} ∩
      {p : (Fin (n+1) → ℝ) × (Fin n → ℝ) | ∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*a))})
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    have hp : Measurable (fun p : (Fin (n+1) → ℝ) × (Fin n → ℝ) => p.1 j) := by fun_prop
    exact (measurableSet_le measurable_const hp).inter (measurableSet_le hp measurable_const)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le
      (show Measurable (fun p : (Fin (n+1) → ℝ) × (Fin n → ℝ) => p.2 j) by fun_prop)
      measurable_const

private theorem payoff_support (θ width δ a : ℝ) (n : ℕ)
    (p : (Fin (n+1) → ℝ) × (Fin n → ℝ)) (hp : payoff θ width δ a n p ≠ 0) :
    (∀ j : Fin (n+1), -(width*a)+(θ*a/n)*j ≤ p.1 j ∧ p.1 j ≤ (θ*a/n)*j) ∧
      ∀ j, p.2 j ≤ Real.log (1+Real.exp (δ*a)) := by
  by_contra h
  exact hp (Set.indicator_of_notMem h _)

private theorem count_probability_le_survival {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (n : ℕ) (θ width δ a : ℝ) :
    State.treeKernel (offspringKernel φ μ) (some 0)
      {t | State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
        n (payoff θ width δ a n) t ≠ 0} ≤
      offspringFieldLaw μ (hasPathHistoryIn φ n 0
        {h | ∀ j : Fin (n+1), h j ≤ (θ*a/n)*j}) := by
  let F := payoff θ width δ a n
  let C := State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential) n F
  have hC : Measurable C :=
    (State.markedPathCount_measurable 0 _ (relativeSpinalWeight_measurable_fixedSlot realPotential)
      n (payoff_measurable θ width δ a n)).mono (State.treeFiltration.le n) le_rfl
  have ht : Measurable (stateTree (fun (x : ℝ) (e : E) => x+φ e) 0 :
      StepField ι E → List ι → Option ℝ) :=
    (stateTree_measurable (fun (x : ℝ) (e : E) => x+φ e)
      (measurable_fst.add (φ.measurable_toFun.comp measurable_snd))).comp
        (measurable_const.prodMk measurable_id)
  have hset : MeasurableSet {t | State.markedPathCount 0
      (relativeSpinalWeight (ι := ι) realPotential) n (payoff θ width δ a n) t ≠ 0} :=
    by
      convert (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage hC using 1
      ext t
      simp only [Set.mem_preimage,Set.mem_compl_iff,Set.mem_singleton_iff,Set.mem_ofPred_eq]
      rfl
  rw [← map_stateTree_law φ μ 0,Measure.map_apply ht hset]
  apply measure_mono
  intro field hf
  let G : (Fin (n+1) → ℝ) → ℝ≥0∞ :=
    {h | ∀ j : Fin (n+1), h j ≤ (θ*a/n)*j}.indicator (fun _ => 1)
  have hFG (h : Fin (n+1) → ℝ) (m : Fin n → ℝ) : F (h,m) ≤ G h := by
    by_cases hp : F (h,m)=0
    · rw [hp]; exact bot_le
    · have hu := (payoff_support θ width δ a n (h,m) hp).1
      have hgood : ∀ j : Fin (n+1), h j ≤ (θ*a/n)*j := fun j => (hu j).2
      have hunit : F (h,m) ≤ 1 := by
        simp only [F,payoff,Set.indicator_apply]
        split_ifs <;> simp
      simpa only [G,Set.indicator_of_mem (show h ∈
        {h | ∀ j : Fin (n+1), h j ≤ (θ*a/n)*j} from hgood)] using hunit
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

private theorem measure_survival_ge_of_moments {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (n : ℕ) (θ width δ a A B : ℝ)
    (hm : ENNReal.ofReal (Real.exp A) ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
        n (payoff θ width δ a n) t ∂State.treeKernel (offspringKernel φ μ) (some 0))
    (hs : (∫⁻ t, (State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
        n (payoff θ width δ a n) t)^2 ∂State.treeKernel (offspringKernel φ μ) (some 0)) ≤
        ENNReal.ofReal (Real.exp B)) :
    ENNReal.ofReal (Real.exp (2*A-B)) ≤
      offspringFieldLaw μ (hasPathHistoryIn φ n 0 {h | ∀ j : Fin (n+1), h j ≤ (θ*a/n)*j}) := by
  let C := State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
    n (payoff θ width δ a n)
  have hC : Measurable C :=
    (State.markedPathCount_measurable 0 _ (relativeSpinalWeight_measurable_fixedSlot realPotential)
      n (payoff_measurable θ width δ a n)).mono (State.treeFiltration.le n) le_rfl
  have hpz := measure_ne_zero_ge_lintegral_sq_div_lintegral_sq
    (State.treeKernel (offspringKernel φ μ) (some 0)) C hC _
    (ENNReal.ofReal (Real.exp B)) rfl hs (by positivity) ENNReal.ofReal_ne_top
  apply le_trans ?_ (hpz.trans (count_probability_le_survival φ μ n θ width δ a))
  have hpow := pow_le_pow_left' hm 2
  apply le_trans ?_ (ENNReal.div_le_div_right hpow (ENNReal.ofReal (Real.exp B)))
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg A),← ENNReal.ofReal_div_of_pos (Real.exp_pos B)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_nat_mul,← Real.exp_sub]
  norm_num only [Nat.cast_ofNat]
  exact le_rfl

/-- Mallein v2 Lemma 3.4, pp.10–11, at the original increment clock.
The original weighted reproductive tail supplies every cutoff; the actual
BRW survival event receives the first/second-moment probability ratio.
The printed limiting-law clock calibration is not silently assumed. -/
theorem eventually_measure_survival_ge_exp_of_critical_scale
    {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability φ μ hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw φ (-1) μ) limit B (fun _ => 0))
    (hStable : IsAlphaStable α limit) (hcdf : 0 < cdf limit 0 ∧ cdf limit 0 < 1)
    (htail : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight φ (-1) ξ i *
        (if R < relativeSpinalWeight φ (ξ,i) then 1 else 0) ∂μ).toReal) atTop (𝓝 0)) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) (B n)/(n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧
          ∀ θ : ℝ, 0 < θ → ∀ (scale : ℕ → ℝ), Tendsto scale atTop atTop →
          Tendsto (fun n => scale n*stableScaleTime α (tiltedPotentialLaw φ (-1) μ)
            (scale n)/n) atTop (𝓝 1) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
            ENNReal.ofReal (Real.exp
              (-(((-d*C*2^α)/θ)^(1/α)+ε)*scale n)) ≤
              offspringFieldLaw μ (hasPathHistoryIn φ n 0
                {h | ∀ j : Fin (n+1), h j ≤ (θ*scale n/n)*j}) := by
  obtain ⟨d,hd,hclock,P,hP,C,hEscape,hFirst⟩ :=
    BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedRate.exists_eventually_firstMoment_lower φ μ hb hDOA hStable hcdf
  refine ⟨d,hd,hclock,P,hP,C,hEscape,?_⟩
  intro θ hθ scale hscale hbalance ε hε
  let K := -d*C*2^α
  have hK : 0 < K := by
    have h := mul_pos (mul_pos hd (neg_pos.mpr hEscape.negative))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) α)
    simpa only [K,neg_mul,mul_neg] using h
  let r := (K/θ)^(1/α)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hK hθ) _
  have hrpow : r^α=K/θ := by
    dsimp [r]
    rw [← Real.rpow_mul (div_pos hK hθ).le,one_div_mul_cancel hStable.alpha_pos.ne',Real.rpow_one]
  let width := r+ε/4
  let δ := ε/8
  let η := ε/8
  have hw : 0 < width := by dsimp [width]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  let c := K*width^(-α)
  have hcθ : c ≤ θ := by
    have hpow : K/θ ≤ width^α := by
      rw [← hrpow]
      apply Real.rpow_le_rpow hr.le _ hStable.alpha_pos.le
      dsimp [width]
      linarith
    have hh := (div_le_iff₀ hθ).mp hpow
    have hwα : 0 < width^α := Real.rpow_pos_of_pos hw α
    dsimp [c]
    rw [Real.rpow_neg hw.le]
    change K/(width^α) ≤ θ
    apply (div_le_iff₀ hwα).2
    nlinarith
  have hrare := BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.MarkedTail.marked_cutoff_of_weighted_family_tail φ μ hb hDOA hStable
    htail hδ hscale
  let q := θ-c-η
  have hq : q < θ+d*C*2^α*width^(-α) := by
    dsimp [q,c,K]
    nlinarith
  have hfirst := hFirst θ width δ hθ.le hw hδ scale hscale hbalance hrare q hq
  let F := fun n => payoff θ width δ (scale n) n
  have hF : ∀ n, Measurable (F n) := fun n => payoff_measurable _ _ _ _ _
  have hunit : ∀ n p, F n p ≤ 1 := by
    intro n p
    simp only [F,payoff,Set.indicator_apply]
    split_ifs <;> simp
  have hpath : ∀ n p, F n p ≠ 0 → ∀ j : Fin (n+1),
      (θ*((j : ℝ)/n)-width)*scale n ≤ p.1 j ∧ p.1 j ≤ θ*((j : ℝ)/n)*scale n := by
    intro n p hp j
    have h := (payoff_support θ width δ (scale n) n p hp).1 j
    constructor
    · convert h.1 using 1; ring
    · convert h.2 using 1; ring
  have hmark : ∀ n p, F n p ≠ 0 → ∀ j : Fin n,
      p.2 j ≤ Real.log (1+Real.exp (δ*scale n)) := by
    intro n p hp
    exact (payoff_support θ width δ (scale n) n p hp).2
  have hsecond := BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedRate.eventually_secondMoment_le_exp φ μ hb hDOA hEscape hd hclock
    θ width δ hw hδ.le hcθ scale hscale hbalance F hF hunit hpath hmark η hη
  filter_upwards [hfirst,hsecond,hscale.eventually_gt_atTop 0] with n hf hs ha
  have hmean : ENNReal.ofReal (Real.exp (q*scale n)) ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ι) realPotential)
        n (payoff θ width δ (scale n) n) t
        ∂State.treeKernel (offspringKernel φ μ) (some 0) := hf
  have hh := measure_survival_ge_of_moments φ μ n θ width δ (scale n)
    (q*scale n) ((2*θ+width+δ-2*c+η)*scale n) hmean hs
  apply (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans hh
  dsimp [q,width,δ,η]
  nlinarith

end ProbabilityTheory.BranchingRandomWalk.Spine.Barrier

end BranchProc
