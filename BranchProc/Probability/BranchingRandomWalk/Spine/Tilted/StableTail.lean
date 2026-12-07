/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.Structural
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.Marked
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse

/-!
# From the source reproductive tail to the siblings-only cutoff

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.MarkedTail.marked_cutoff_of_weighted_family_tail`
  derives the rare-mark condition at log(1+exp(δa_n)) from source (1.9),
  deriving its clock ratio from stable attraction rather than assuming it.
* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.MarkedTail.sibling_tail_of_weighted_family_tail`
  transfers the original weighted all-family tail to the siblings-only tail
  under the actual joint spinal law, for any eventually nonnegative prefactor.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, (1.9), (3.7) and the proof of Lemma 3.4, pp.10–11.
In the reflected convention, B=log W+X_i, S=Σ_(j≠i) exp(X_i−X_j)
and 1+S=exp B. The source uses log S, including −∞ if S=0.
The non-strict source tail is bounded by the strict (1.9) tail. The implication
uses S<exp B, not equality of the two marks or tails.
The arbitrary prefactor includes the source x^α/L*(x); no cross moment,
finite variance, or extra integrability hypothesis is used. The weighted
probability is reconstructed from the one-generation spinal law below.
-/
@[expose] public section
namespace BranchProc

namespace ProbabilityTheory.BranchingRandomWalk.Spine.MarkedTail
open BranchProc BranchProc.ProbabilityTheory
open _root_.MeasureTheory Filter
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open scoped _root_.ENNReal _root_.Classical Topology

private theorem weighted_tail_eq {ι X : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) (R : ℝ) :
    (∫⁻ ξ, ∑' i, realizedPotentialWeight φ (-1) ξ i *
      (if R < relativeSpinalWeight φ (ξ, i) then 1 else 0) ∂μ) =
      (tiltedFamilyChildLaw φ (-1) μ) {p | R < relativeSpinalWeight φ p} := by
  have hm : MeasurableSet {p : Step ι X × ι | R < relativeSpinalWeight φ p} :=
    measurableSet_lt measurable_const (relativeSpinalWeight_measurable φ)
  rw [← lintegral_indicator_one hm]
  have h := lintegral_tiltedFamilyChildLaw φ (-1) μ
    (F := {p | R < relativeSpinalWeight φ p}.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hm)
  simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply] using h.symm

theorem sibling_tail_of_weighted_family_tail {ι X : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X))
    (hb : HasBoundaryNormalization φ μ) (c : ℝ → ℝ)
    (hc : ∀ᶠ R in atTop, 0 ≤ c R)
    (ht : Tendsto (fun R => c R * (∫⁻ ξ, ∑' i,
      realizedPotentialWeight φ (-1) ξ i *
        (if R < relativeSpinalWeight φ (ξ, i) then 1 else 0) ∂μ).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun R => c R * ((tiltedFamilyChildLaw φ (-1) μ)
      {p | (R : EReal) ≤ ENNReal.log (relativeSiblingWeight φ p)}).toReal)
      atTop (𝓝 0) := by
  let := tiltedFamilyChildLaw_isProbability φ μ hb
  have ht' : Tendsto (fun R => c R * ((tiltedFamilyChildLaw φ (-1) μ)
      {p | R < relativeSpinalWeight φ p}).toReal) atTop (𝓝 0) := by
    simpa only [weighted_tail_eq] using ht
  have he (R : ℝ) : {p : Step ι X × ι |
      (R : EReal) ≤ ENNReal.log (relativeSiblingWeight φ p)} =
      {p | ENNReal.ofReal (Real.exp R) ≤ relativeSiblingWeight φ p} := by
    ext p
    have hlog : ENNReal.log (ENNReal.ofReal (Real.exp R)) = (R : EReal) := by
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos R), Real.log_exp]
    simp only [Set.mem_ofPred_eq, ← hlog, ENNReal.log_le_log_iff]
  simp_rw [he]
  apply squeeze_zero' _ _ ht'
  · filter_upwards [hc] with R hR
    exact mul_nonneg hR ENNReal.toReal_nonneg
  · filter_upwards [hc] with R hR
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_relativeSiblingWeight_tail_le φ μ
        (hb.ae_totalPotentialWeight_ne_top φ μ) R)) hR

/-- Source (1.9) supplies the global-n rare-mark condition used in the
actual entrance estimate of Mallein v2 Lemma 3.4. Fixed positive multiples
of a_n and the exact log(1+exp(δa_n)) cutoff are handled under the original
joint law; regular variation is derived from the original stable attraction. -/
theorem marked_cutoff_of_weighted_family_tail {ι E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ι E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability φ μ hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw φ (-1) μ) limit B (fun _ => 0))
    (hStable : IsAlphaStable α limit)
    (ht : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight φ (-1) ξ i *
        (if R < relativeSpinalWeight φ (ξ,i) then 1 else 0) ∂μ).toReal)
      atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop) :
    Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) (scale n) *
      (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)).real
        {z | Real.log (1+Real.exp (δ*scale n)) < z.2}) atTop (𝓝 0) := by
  let ν := tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)
  let ρ := tiltedPotentialLaw φ (-1) μ
  let : IsProbabilityMeasure ρ := tiltedPotentialLaw_isProbability φ μ hb
  let : IsProbabilityMeasure ν :=
    tiltedMarkedPotentialLaw_isProbability φ μ hb (relativeSpinalWeight_measurable φ)
  let κ := stableScaleTime α ρ
  have hjoint (R : ℝ) : ν {z | R < z.2} =
      (tiltedFamilyChildLaw φ (-1) μ) {p | R < relativeSpinalWeight φ p} := by
    change (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) {z | R < z.2} = _
    rw [tiltedMarkedPotentialLaw, Measure.map_apply
      ((measurable_from_prod_countable_left
        (fun i => Step.potentialValue'_measurable φ i)).prodMk
        (relativeSpinalWeight_measurable φ))
      (measurableSet_lt measurable_const measurable_snd)]
    rfl
  have htail : Tendsto (fun R => κ R*ν.real {z | R < z.2}) atTop (𝓝 0) := by
    change Tendsto (fun R => κ R*(ν {z | R < z.2}).toReal) atTop (𝓝 0)
    simpa only [weighted_tail_eq,hjoint,κ,ρ] using ht
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
    (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable)
  have hκ := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hStable.alpha_pos hStable.alpha_le_two hslow
  have hδscale : Tendsto (fun n => δ*scale n) atTop atTop := hscale.const_mul_atTop hδ
  have hratio : Tendsto (fun n => κ (scale n)/κ (δ*scale n)) atTop
      (𝓝 ((1/δ)^α)) := by
    have h := ((stableScaleTime_isRegularlyVaryingAtTop hslow).ratio_tendsto
      (one_div_pos.mpr hδ)).comp hδscale
    apply h.congr'
    filter_upwards [] with n
    have he : (1/δ)*(δ*scale n)=scale n := by field_simp
    dsimp only [Function.comp_apply]
    rw [he]
  have hsmall : Tendsto (fun n => κ (scale n)*ν.real {z | δ*scale n < z.2})
      atTop (𝓝 0) := by
    have h := hratio.mul (htail.comp hδscale)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [(hκ.comp hδscale).eventually_gt_atTop 0] with n hn
    change (κ (scale n)/κ (δ*scale n))*(κ (δ*scale n)*ν.real {z | δ*scale n<z.2}) = _
    change 0 < κ (δ*scale n) at hn
    field_simp [hn.ne']
  apply squeeze_zero' ?_ ?_ hsmall
  · filter_upwards [(hκ.comp hscale).eventually_gt_atTop 0] with n hn
    exact mul_nonneg hn.le measureReal_nonneg
  · filter_upwards [(hκ.comp hscale).eventually_gt_atTop 0] with n hn
    apply mul_le_mul_of_nonneg_left _ hn.le
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro z hz
    have hlog : δ*scale n ≤ Real.log (1+Real.exp (δ*scale n)) := by
      conv_lhs => rw [← Real.log_exp (δ*scale n)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_nonneg (δ*scale n)])
    exact hlog.trans_lt hz

end ProbabilityTheory.BranchingRandomWalk.Spine.MarkedTail

end BranchProc
