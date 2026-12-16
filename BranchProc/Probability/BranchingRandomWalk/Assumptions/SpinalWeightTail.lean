/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.Marked
public import BranchProc.MeasureTheory.Measure.Tails.Quadratic
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.CrossWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace BranchProc

/-!
# Weak reproductive tails under the original spinal measure

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.HasFiniteCrossWeight.hasSpinalWeightTail`:
  `∫C dμ<∞`, `∫W dμ=1` and finite spinal second moment imply
  `x² μ̂{log W+X>x}→0`. No centering or nonzero variance is needed.

In `ProbabilityTheory.BranchingRandomWalk`:

* `HasSpinalWeightTail φ μ` means `x² μ̂{log W + X > x} → 0`.
* `hasSpinalWeightTail_iff_totalWeightTail` proves that this is equivalent to
  `x² (μ.withDensity W){log W > x} → 0` under boundary normalization and
  finite spinal second moment. No logarithmic second moment is assumed.

The relative observable is owned by `Spine/Tilted/RelativeWeight.lean`.
The deterministic `logTotalPotentialWeight` observation is imported from
`Combinatorics/BranchingWalk/Step/Measure/ExponentialWeight.lean`.
Here `μ̂ = Spine.tiltedFamilyChildLaw φ (-1) μ` is the existing joint family/child
bias and `X = φ(ξᵢ)` has the original scalar law `Spine.tiltedPotentialLaw`.
This is condition (1.9) in B. Mallein, *N-branching random walk with α-stable
spine* (2015), Theorem 1.1, arXiv:1503.03762, reflected to leftmost selection
and specialized to finite variance. The total-weight version is condition (1.4)
in B. Mallein, *Necessary and sufficient conditions for the convergence of the
consistent maximal displacement of the branching random walk*, arXiv:1510.00602v2.

The real logarithm is totalized using `ENNReal.toReal`; under boundary
normalization the infinite-weight set is null. The zero-weight set has zero
spinal measure. Dependence between the displacement and the family weight is
retained throughout, and no independence premise is introduced.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open scoped _root_.ENNReal _root_.Classical

variable {ι X : Type*} [Countable ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace X]

/-- Mallein's weak tail condition on the relative reproductive mark. -/
def HasSpinalWeightTail (φ : Potential X) (μ : Measure (Step ι X)) : Prop :=
  HasVanishingQuadraticTail (tiltedFamilyChildLaw φ (-1) μ) (relativeSpinalWeight φ)

/-- Finite spinal variance makes the relative-mark and total-log-weight
conditions equivalent, by two half-threshold union bounds.
This compares Mallein (2015), arXiv:1503.03762, condition (1.9), with
Mallein, arXiv:1510.00602v2, condition (1.4), in the finite-variance case. -/
theorem hasSpinalWeightTail_iff_totalWeightTail
    (φ : Potential X) (μ : Measure (Step ι X))
    (hboundary : HasBoundaryNormalization φ μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) (tiltedPotentialLaw φ (-1) μ)) :
    HasSpinalWeightTail φ μ ↔
      HasVanishingQuadraticTail (μ.withDensity (totalPotentialWeight φ (-1)))
        (logTotalPotentialWeight φ) := by
  let P := tiltedFamilyChildLaw φ (-1) μ
  have : IsProbabilityMeasure P := tiltedFamilyChildLaw_isProbability φ μ hboundary
  have hX : Measurable (fun p : Step ι X × ι => p.1.potentialValue' φ p.2) :=
    measurable_from_prod_countable_left (fun i => Step.potentialValue'_measurable φ i)
  have hsq' : Integrable (fun p : Step ι X × ι => (p.1.potentialValue' φ p.2) ^ 2) P := by
    have hi : Integrable (fun x : ℝ => x ^ 2) (P.map
        (fun p => p.1.potentialValue' φ p.2)) := by
      simpa only [P, tiltedFamilyChildLaw_map_potential] using hsq
    exact hi.comp_measurable hX
  have he := hasVanishingQuadraticTail_add_iff_of_integrable_sq
    (f := fun p : Step ι X × ι => logTotalPotentialWeight φ p.1) hX hsq'
  have hf := hasVanishingQuadraticTail_map_iff (μ := P)
    Prod.fst measurable_fst (logTotalPotentialWeight φ)
    (logTotalPotentialWeight_measurable φ)
  rw [show P.map Prod.fst = μ.withDensity (totalPotentialWeight φ (-1)) from
    tiltedFamilyChildLaw_fst φ (-1) μ] at hf
  exact he.trans hf.symm

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma relativeSpinalWeight_sq_le_otherWeight
    (φ : Potential X) (ξ : Step ι X) (i : ι)
    (hO : (∑' j : ι, if j ≠ i then realizedPotentialWeight φ (-1) ξ j else 0) ≠ ∞)
    (hs : survive ξ i) :
    relativeSpinalWeight φ (ξ, i) ^ 2 ≤ 8 * (ξ.potentialValue' φ i) ^ 2 +
      8 * (1 + (∑' j : ι, if j ≠ i then realizedPotentialWeight φ (-1) ξ j else 0).toReal) := by
  classical
  let O := ∑' j : ι, if j ≠ i then realizedPotentialWeight φ (-1) ξ j else 0
  let x := ξ.potentialValue' φ i
  let o := O.toReal
  let g := Real.log (1 + o)
  have hwi : realizedPotentialWeight φ (-1) ξ i ≠ ∞ := by
    unfold realizedPotentialWeight
    split <;> finiteness
  have hW : totalPotentialWeight φ (-1) ξ = realizedPotentialWeight φ (-1) ξ i + O := by
    calc
      _ = realizedPotentialWeight φ (-1) ξ i +
          ∑' j, if j = i then 0 else realizedPotentialWeight φ (-1) ξ j :=
        by simpa only [totalPotentialWeight] using
          (tsum_eq_add_tsum_ite (f := fun j => realizedPotentialWeight φ (-1) ξ j) i)
      _ = _ := by
        congr 1
        apply tsum_congr
        intro j
        by_cases hj : j = i <;> simp [hj]
  have hWfinite : totalPotentialWeight φ (-1) ξ ≠ ∞ := by
    rw [hW]
    exact ENNReal.add_ne_top.mpr ⟨hwi, hO⟩
  have hWeq : (totalPotentialWeight φ (-1) ξ).toReal = Real.exp (-x) + o := by
    rw [hW, ENNReal.toReal_add hwi hO]
    change (realizedPotentialWeight φ (-1) ξ i).toReal + o = _
    rw [show realizedPotentialWeight φ (-1) ξ i = ENNReal.ofReal (Real.exp (-x)) by
      simp [realizedPotentialWeight, hs, x], ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have ho : 0 ≤ o := ENNReal.toReal_nonneg
  have hg : 0 ≤ g := Real.log_nonneg (by linarith)
  have hWpos : 0 < (totalPotentialWeight φ (-1) ξ).toReal := by
    rw [hWeq]
    positivity
  have hexp : 1 ≤ Real.exp |x| := Real.one_le_exp_iff.mpr (abs_nonneg x)
  have hWle : (totalPotentialWeight φ (-1) ξ).toReal ≤ Real.exp |x| * (1 + o) := by
    rw [hWeq]
    have hx := Real.exp_le_exp.mpr (neg_le_abs x)
    have ho' : o ≤ Real.exp |x| * o := by nlinarith only [hexp, ho]
    nlinarith only [hx, ho']
  have hlog : Real.log (totalPotentialWeight φ (-1) ξ).toReal ≤ |x| + g := by
    have h := Real.log_le_log hWpos hWle
    rwa [Real.log_mul (Real.exp_ne_zero _) (by positivity : (1 + o : ℝ) ≠ 0), Real.log_exp] at h
  have hM : relativeSpinalWeight φ (ξ, i) ≤ 2 * |x| + g := by
    change Real.log (totalPotentialWeight φ (-1) ξ).toReal + x ≤ _
    linarith [le_abs_self x]
  have hMpos := relativeSpinalWeight_nonneg φ (ξ, i) hWfinite hs
  have hR : 0 ≤ (1 + o) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hR2 : ((1 + o) ^ (1 / 2 : ℝ)) ^ 2 = 1 + o := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hgR : g ≤ 2 * (1 + o) ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 1 + o)
      (by norm_num : (0 : ℝ) < 1 / 2)
    dsimp [g]
    linarith
  have hg2 : g ^ 2 ≤ 4 * (1 + o) := by
    have h := pow_le_pow_left₀ hg hgR 2
    nlinarith only [h, hR2]
  have hM2 := pow_le_pow_left₀ hMpos hM 2
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  change _ ≤ 8 * x ^ 2 + 8 * (1 + o)
  nlinarith [sq_nonneg (2 * |x| - g)]

/-- A finite cross-child weight implies Mallein's weak reproductive tail
when the scalar spine has finite second moment. The proof bounds the squared
relative mark by the spinal squared displacement and the other-child weight.
This compares Wang Yiyang, *Asymptotic Speed of the N-Branching Random Walk
with Infinite Offspring* (Fudan University, 2026), Chapter 4, Theorem 1.1,
with condition (1.9) of B. Mallein, *N-branching random walk with α-stable
spine*, arXiv:1503.03762v2. -/
theorem HasFiniteCrossWeight.hasSpinalWeightTail
    (φ : Potential X) (μ : Measure (Step ι X))
    (hcross : HasFiniteCrossWeight φ μ) (hboundary : HasBoundaryNormalization φ μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) (tiltedPotentialLaw φ (-1) μ)) :
    HasSpinalWeightTail φ μ := by
  classical
  let P := tiltedFamilyChildLaw φ (-1) μ
  let : IsProbabilityMeasure P := tiltedFamilyChildLaw_isProbability φ μ hboundary
  let O := fun p : Step ι X × ι => ∑' j : ι,
    if j ≠ p.2 then realizedPotentialWeight φ (-1) p.1 j else 0
  have hOm : Measurable O := by
    apply Measurable.tsum
    intro j
    exact Measurable.ite (by
      convert (measurable_snd (measurableSet_singleton j)).compl using 1
      ext p
      simp [ne_comm])
      ((realizedPotentialWeight_measurable φ (-1) j).comp measurable_fst) measurable_const
  have hOi : (∫⁻ p, O p ∂P) ≠ ∞ := by
    rw [lintegral_tiltedFamilyChildLaw_otherWeight φ (-1) μ]
    exact hcross
  have hOae : ∀ᵐ p ∂P, O p ≠ ∞ := (ae_lt_top hOm hOi).mono fun _ hp => hp.ne
  have hOr : Integrable (fun p => (O p).toReal) P :=
    (integrable_toReal_iff hOm.aemeasurable hOae).2 hOi
  have hX : Measurable (fun p : Step ι X × ι => p.1.potentialValue' φ p.2) :=
    measurable_from_prod_countable_left (fun i => Step.potentialValue'_measurable φ i)
  have hXs : Integrable (fun p : Step ι X × ι => (p.1.potentialValue' φ p.2) ^ 2) P := by
    have h : Integrable (fun x : ℝ => x ^ 2) (P.map (fun p => p.1.potentialValue' φ p.2)) := by
      simpa only [P, tiltedFamilyChildLaw_map_potential] using hsq
    exact h.comp_measurable hX
  have hbound : Integrable (fun p : Step ι X × ι =>
      8 * (p.1.potentialValue' φ p.2) ^ 2 + 8 * (1 + (O p).toReal)) P :=
    (hXs.const_mul 8).add (((integrable_const 1).add hOr).const_mul 8)
  have hM := relativeSpinalWeight_measurable (ι := ι) φ
  have hMsq : Integrable (fun p => relativeSpinalWeight φ p ^ 2) P := by
    apply hbound.mono' (hM.pow_const 2).aestronglyMeasurable
    filter_upwards [hOae, ae_tiltedFamilyChildLaw_survive φ (-1) μ] with p hp hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact relativeSpinalWeight_sq_le_otherWeight φ p.1 p.2 hp hs
  exact (hasVanishingQuadraticTail_abs_of_integrable_sq hM hMsq).mono (fun _ => le_abs_self _)

open _root_.Filter
open scoped _root_.Topology

namespace Spine
/-- The vanishing quadratic upper tail gives the logarithmic cubic-scale cutoff. -/
theorem tendsto_cubic_mark_tail_of_quadraticTail
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    (htail : HasVanishingQuadraticTail ν Prod.snd) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      ν.real {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0) := by
  let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  have ha : Tendsto a atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  apply squeeze_zero (fun n => mul_nonneg (sq_nonneg _) measureReal_nonneg) _ ((htail.scale_threshold hδ).comp ha)
  intro n
  apply mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)
  intro z hz
  change Real.log (1+Real.exp (δ*a n)) < z.2 at hz
  have hl : δ*a n ≤ Real.log (1+Real.exp (δ*a n)) := by
    calc
      δ*a n = Real.log (Real.exp (δ*a n)) := (Real.log_exp _).symm
      _ ≤ Real.log (1+Real.exp (δ*a n)) := Real.log_le_log (Real.exp_pos _) (by linarith)
  exact hl.trans_lt hz

/-- A finite second moment of the relative mark implies the cubic-scale marked-tail condition. -/
theorem tendsto_cubic_mark_tail_of_secondMoment
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    (hsq : Integrable (fun z : ℝ × ℝ => z.2^2) ν) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      ν.real {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0) := by
  exact tendsto_cubic_mark_tail_of_quadraticTail ν
    ((hasVanishingQuadraticTail_abs_of_integrable_sq measurable_snd hsq).mono (fun _ => le_abs_self _)) δ hδ

end Spine

theorem HasSpinalWeightTail.tendsto_cubic_marked_tail
    {ι X : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) (hb : HasBoundaryNormalization φ μ)
    (htail : HasSpinalWeightTail φ μ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2 *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
      {z | Real.log (1+Real.exp (δ * (n:ℝ)^(1/3:ℝ))) < z.2}) atTop (𝓝 0) := by
  let ν := tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)
  let : IsProbabilityMeasure ν :=
    tiltedMarkedPotentialLaw_isProbability φ μ hb (relativeSpinalWeight_measurable φ)
  have hm : Measurable (fun p : Step ι X × ι =>
    (p.1.potentialValue' φ p.2, relativeSpinalWeight φ p)) :=
    (measurable_from_prod_countable_left
      (fun i => Step.potentialValue'_measurable φ i)).prodMk (relativeSpinalWeight_measurable φ)
  have hν : HasVanishingQuadraticTail ν Prod.snd :=
    (hasVanishingQuadraticTail_map_iff _ hm Prod.snd measurable_snd).2 htail
  exact tendsto_cubic_mark_tail_of_quadraticTail ν hν δ hδ

/-- The relative mark square under the tilted joint law is precisely the
weighted reproductive logarithmic second moment in Mallein (1.3). -/
theorem integrable_relative_mark_sq_iff_weighted_family_integral
    {ι X : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) :
    Integrable (fun z : ℝ × ℝ => z.2^2)
        (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) ↔
      (∫⁻ ξ, ∑' i, realizedPotentialWeight φ (-1) ξ i *
        ENNReal.ofReal ((relativeSpinalWeight φ (ξ,i))^2) ∂μ) < ∞ := by
  have hm : Measurable (fun z : ℝ × ℝ => z.2^2) := measurable_snd.pow_const 2
  rw [Integrable, hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z : ℝ × ℝ => sq_nonneg z.2)]
  rw [lintegral_tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight_measurable φ)
    (F := fun z : ℝ × ℝ => ENNReal.ofReal (z.2^2)) (by fun_prop)]
  exact and_iff_right hm.aestronglyMeasurable

end ProbabilityTheory.BranchingRandomWalk
