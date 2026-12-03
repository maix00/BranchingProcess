/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Analysis.Fourier.CosineTauberian.Mellin
public import BranchProc.Probability.Distributions.Stable.Attraction.CharacteristicFunction
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Basic
public import BranchProc.Probability.Distributions.Stable.Attraction.NormingRatios.SlowVariation
public import BranchProc.Probability.Distributions.Stable.Operations.Scaling

import BranchProc.Probability.Distributions.DomainOfAttraction.Normalization
import BranchProc.Probability.Distributions.Stable.Attraction.Normal.Norming
import BranchProc.Probability.Distributions.Stable.Attraction.Normal.Normalization
public import BranchProc.Probability.Distributions.Stable.Attraction.Strictness
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse

namespace BranchProc

/-!
# Compatibility of stable norming constants

This file connects the one-step characteristic-function defect and truncated
second-moment asymptotics to the normalization sequence used in a stable
domain-of-attraction limit.

For `J(α)` the cosine Tauberian moment and `c>0` the coefficient in the
characteristic-function defect, define

\[
d(α,c)=\frac{(2-α)J(α)}{c},\qquad
q(α,c)=d(α,c)^{-1/α}.
\]

The rescaled normalization `B_n=q(α,c)a_n` then has unit stable time scale:

\[
\frac{κ_ν(a_n)}{n}\longrightarrow d(α,c),\qquad
\frac{κ_ν(B_n)}{n}\longrightarrow1.
\]

## Public declarations

- The constants are `d(α,c) = (2-α) J(α)/c` and `q(α,c) = d(α,c)^(-1/α)`, where `J(α)` is the cosine Tauberian moment.
- Stable attraction for `α<2` supplies `c > 0` such that `κν(aₙ)/n → d(α,c)`.
- `BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.tendsto_stableScaleTime_div_of_gaussian`:
  attraction to `N(0,v)` gives `κν(Bₙ)/n → 1/v`, with no finite variance premise.
- `BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.exists_pos_tendsto_stableScaleTime_div_of_zeroCenter`:
  zero-center attraction gives a positive finite raw-clock constant for every
  `0<α≤2`, without finite increment variance or finite-prefix positivity.
- The normalization can be rescaled to `Bₙ ∼ q(α,c)aₙ` with `κν(Bₙ)/n → 1`, while the limiting stable law is rescaled consistently.
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open scoped _root_.Topology _root_.NNReal
open _root_.BranchProc.Analysis.Fourier.CosineTauberian

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- The time-scale compatibility constant determined by the stable limit's
characteristic-function coefficient. -/
noncomputable def stableNormingTimeConstant (α c : ℝ) : ℝ :=
  (2 - α) * cosineTauberianCosineMoment α / c

/-- The spatial factor that changes a domain-of-attraction normalization to
the convention `κν (B n) / n → 1`. -/
noncomputable def stableNormingSpatialFactor (α c : ℝ) : ℝ :=
  Real.rpow (stableNormingTimeConstant α c)⁻¹ α⁻¹

private lemma stableNormingTimeConstant_pos {α c : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hc : 0 < c) :
    0 < stableNormingTimeConstant α c := by
  unfold stableNormingTimeConstant
  exact div_pos (mul_pos (by linarith)
    (cosineTauberianCosineMoment_pos hα₀ hα₂)) hc

private lemma stableNormingSpatialFactor_pos {α c : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hc : 0 < c) :
    0 < stableNormingSpatialFactor α c := by
  exact Real.rpow_pos_of_pos
    (inv_pos.mpr (stableNormingTimeConstant_pos hα₀ hα₂ hc)) _

private lemma stableNormingSpatialFactor_rpow {α c : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hc : 0 < c) :
    (stableNormingSpatialFactor α c) ^ α =
      (stableNormingTimeConstant α c)⁻¹ := by
  have hα : α ≠ 0 := hα₀.ne'
  have hd : 0 < stableNormingTimeConstant α c :=
    stableNormingTimeConstant_pos hα₀ hα₂ hc
  unfold stableNormingSpatialFactor
  calc
    Real.rpow (Real.rpow (stableNormingTimeConstant α c)⁻¹ α⁻¹) α =
        Real.rpow (stableNormingTimeConstant α c)⁻¹ (α⁻¹ * α) := by
          exact (Real.rpow_mul (inv_pos.mpr hd).le α⁻¹ α).symm
    _ = Real.rpow (stableNormingTimeConstant α c)⁻¹ 1 := by
          rw [inv_mul_cancel₀ hα]
    _ = (stableNormingTimeConstant α c)⁻¹ := Real.rpow_one _

/-- The inverse stable scale evaluated on a domain-of-attraction normalization
has a finite, strictly positive asymptotic constant. The proof combines the
truncated-second-moment/characteristic-defect ratio with the one-step defect
limit supplied by stable attraction. -/
theorem IsInDomainOfAttractionAlong.exists_pos_tendsto_stableScaleTime_div
    {α : ℝ} {ν limit : Measure ℝ} [IsProbabilityMeasure ν]
    (hlimit : IsAlphaStable α limit)
    {scale center : ℕ → ℝ}
    (h : @IsInDomainOfAttractionAlong ν limit inferInstance
      hlimit.isProbabilityMeasure scale center)
    (hα₂ : α < 2) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => stableScaleTime α ν (scale n) / (n : ℝ)) atTop
        (nhds ((2 - α) * cosineTauberianCosineMoment α / c)) := by
  haveI : IsProbabilityMeasure limit := hlimit.isProbabilityMeasure
  obtain ⟨c, hc, _, hdefect⟩ :=
    h.exists_pos_tendsto_log_norm_charFun_and_norm_defect hlimit
  let J : ℝ := cosineTauberianCosineMoment α
  let ψ : ℝ → ℝ := fun x => 1 - ‖charFun ν x⁻¹‖ ^ 2
  let V : ℝ → ℝ := truncatedSecondMoment ν
  let q : ℕ → ℝ := fun n => (n : ℝ) * V (scale n) / (scale n) ^ 2
  have hα₀ : 0 < α := hlimit.alpha_pos
  have hJ : 0 < J := by
    dsimp [J]
    exact cosineTauberianCosineMoment_pos hα₀ hα₂
  have htimeDefect : Tendsto (fun x : ℝ => V x / (x ^ 2 * ψ x)) atTop
      (nhds (1 / (2 * (2 - α) * J))) := by
    simpa [V, ψ, J] using
      h.tendsto_truncatedSecondMoment_div_scaledCosineDefect
        hlimit hα₀ hα₂
  have htimeDefectSeq : Tendsto
      (fun n : ℕ => V (scale n) / ((scale n) ^ 2 * ψ (scale n))) atTop
      (nhds (1 / (2 * (2 - α) * J)) ) := by
    exact htimeDefect.comp (h.tendsto_scale_atTop hlimit)
  have hdefectSeq : Tendsto (fun n : ℕ => (n : ℝ) * ψ (scale n)) atTop
      (nhds (2 * c)) := by
    have h' := hdefect 1
    simpa [ψ, abs_one] using h'
  have hproduct := htimeDefectSeq.mul hdefectSeq
  have hconst : (1 / (2 * (2 - α) * J)) * (2 * c) =
      c / ((2 - α) * J) := by
    have hden : 0 < (2 - α) * J := mul_pos (by linarith) hJ
    field_simp [ne_of_gt hden]
  have hq : Tendsto q atTop (nhds (c / ((2 - α) * J))) := by
    have heq : (fun n : ℕ =>
        V (scale n) / ((scale n) ^ 2 * ψ (scale n)) *
          ((n : ℝ) * ψ (scale n))) =ᶠ[atTop] q := by
      have hscalePos := h.eventually_scale_pos
      have hnPos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
        exact (eventually_gt_atTop 0).mono fun n hn => by exact_mod_cast hn
      have hpsiPos : ∀ᶠ n : ℕ in atTop, 0 < ψ (scale n) := by
        filter_upwards [hdefectSeq.eventually (Ioi_mem_nhds (by positivity)), hnPos]
          with n hprod hn
        exact (mul_pos_iff_of_pos_left hn).mp hprod
      filter_upwards [hscalePos, hnPos, hpsiPos] with n hscale hn hψ
      dsimp [q]
      field_simp [ne_of_gt hscale, ne_of_gt hψ]
    have hprod' := hproduct.congr' heq
    rw [hconst] at hprod'
    simpa [q] using hprod'
  have hqLimitPos : 0 < c / ((2 - α) * J) :=
    div_pos hc (mul_pos (by linarith) hJ)
  have hqPos : ∀ᶠ n : ℕ in atTop, 0 < q n :=
    hq.eventually (Ioi_mem_nhds hqLimitPos)
  have hscalePos : ∀ᶠ n : ℕ in atTop, 0 < scale n := h.eventually_scale_pos
  have hnPos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    exact (eventually_gt_atTop 0).mono fun n hn => by exact_mod_cast hn
  have hVne : ∀ᶠ n : ℕ in atTop, V (scale n) ≠ 0 := by
    filter_upwards [hqPos] with n hn
    intro hzero
    have : q n = 0 := by simp [q, V, hzero]
    rw [this] at hn
    exact (lt_irrefl 0 hn)
  have htimeEq : (fun n : ℕ => stableScaleTime α ν (scale n) / (n : ℝ)) =ᶠ[atTop]
      fun n => (q n)⁻¹ := by
    filter_upwards [hscalePos, hnPos, hVne] with n hscale hn hV
    have hpow : (scale n) ^ (α - 2) = (scale n) ^ α / (scale n) ^ 2 := by
      calc
        (scale n) ^ (α - 2) = (scale n) ^ α / (scale n) ^ (2 : ℝ) :=
          Real.rpow_sub hscale α 2
        _ = (scale n) ^ α / (scale n) ^ 2 :=
          congrArg (fun z : ℝ => (scale n) ^ α / z)
            (Real.rpow_natCast (scale n) 2)
    have hκ : stableScaleTime α ν (scale n) =
        (scale n) ^ 2 / V (scale n) := by
      rw [stableScaleTime, stableSlowVariation, hpow]
      have hpowPos : 0 < (scale n) ^ α := Real.rpow_pos_of_pos hscale α
      field_simp [ne_of_gt hpowPos, hV, hscale.ne', V]
      rfl
    rw [hκ]
    dsimp [q]
    have hnNe : (n : ℝ) ≠ 0 := ne_of_gt hn
    field_simp [hnNe, hscale.ne', hV]
  have hinv := hq.inv₀ (ne_of_gt hqLimitPos)
  have hresult : Tendsto
      (fun n : ℕ => stableScaleTime α ν (scale n) / (n : ℝ)) atTop
      (nhds (((c / ((2 - α) * J))⁻¹))) := by
    exact hinv.congr' htimeEq.symm
  have hfinal : (c / ((2 - α) * J))⁻¹ = (2 - α) * J / c := by
    field_simp [ne_of_gt hc, ne_of_gt hJ, ne_of_gt (show 0 < 2 - α by linarith)]
  exact ⟨c, hc, by simpa [J, hfinal] using hresult⟩

/-- A stable domain-of-attraction normalization can be rescaled so that the
inverse stable scale satisfies `κν (B n) / n → 1`. The limiting stable law is
rescaled at the same time. A finite prefix is repaired to keep the resulting
norming positive at every positive index, as required by `IsStableNorming`. -/
theorem IsInDomainOfAttractionAlong.exists_stableNorming_rescaling
    {α : ℝ} {ν limit : Measure ℝ} [IsProbabilityMeasure ν]
    (hlimit : IsAlphaStable α limit)
    {scale center : ℕ → ℝ}
    (h : @IsInDomainOfAttractionAlong ν limit inferInstance
      hlimit.isProbabilityMeasure scale center)
    (hα₂ : α < 2) :
    ∃ c : ℝ, 0 < c ∧
      ∃ normalizedScale : ℕ → ℝ,
        IsStableNorming α ν normalizedScale ∧
        normalizedScale =ᶠ[atTop]
          (fun n => stableNormingSpatialFactor α c * scale n) ∧
        ∃ hmap : IsProbabilityMeasure
          (limit.map fun x => (stableNormingSpatialFactor α c)⁻¹ * x),
          IsAlphaStable α
            (limit.map fun x => (stableNormingSpatialFactor α c)⁻¹ * x) ∧
          @IsInDomainOfAttractionAlong ν
            (limit.map fun x => (stableNormingSpatialFactor α c)⁻¹ * x)
            inferInstance hmap normalizedScale center := by
  haveI : IsProbabilityMeasure limit := hlimit.isProbabilityMeasure
  obtain ⟨c, hc, htime⟩ :=
    h.exists_pos_tendsto_stableScaleTime_div hlimit hα₂
  let J : ℝ := cosineTauberianCosineMoment α
  let d : ℝ := stableNormingTimeConstant α c
  let factor : ℝ := stableNormingSpatialFactor α c
  have hα₀ : 0 < α := hlimit.alpha_pos
  have hJ : 0 < J := by
    dsimp [J]
    exact cosineTauberianCosineMoment_pos hα₀ hα₂
  have hd : 0 < d := stableNormingTimeConstant_pos hα₀ hα₂ hc
  have hfactor : 0 < factor := stableNormingSpatialFactor_pos hα₀ hα₂ hc
  have hfactorpow : factor ^ α = d⁻¹ := by
    simpa [factor, d] using stableNormingSpatialFactor_rpow hα₀ hα₂ hc
  have hslow : Asymptotics.IsSlowlyVaryingAtTop
      (stableSlowVariation α ν) :=
    h.isSlowlyVarying_stableSlowVariation hlimit hα₀ hα₂
  have hκreg : Asymptotics.IsRegularlyVaryingAtTop
      (stableScaleTime α ν) α :=
    stableScaleTime_isRegularlyVaryingAtTop hslow
  have hκseqPos : ∀ᶠ n : ℕ in atTop,
      0 < stableScaleTime α ν (scale n) :=
    (h.tendsto_scale_atTop hlimit).eventually hκreg.eventually_pos
  have hκratio : Tendsto
      (fun n : ℕ => stableScaleTime α ν (factor * scale n) /
        stableScaleTime α ν (scale n)) atTop (nhds (factor ^ α)) := by
    exact (hκreg.ratio_tendsto hfactor).comp (h.tendsto_scale_atTop hlimit)
  have htimeD : Tendsto
      (fun n : ℕ => stableScaleTime α ν (scale n) / (n : ℝ)) atTop
      (nhds d) := by
    simpa [d, stableNormingTimeConstant] using htime
  have htime' : Tendsto
      (fun n : ℕ => stableScaleTime α ν (factor * scale n) / (n : ℝ)) atTop
      (nhds 1) := by
    have hprod := hκratio.mul htimeD
    have hconst : factor ^ α * d = 1 := by
      rw [hfactorpow]
      exact inv_mul_cancel₀ hd.ne'
    have heq : (fun n : ℕ =>
        stableScaleTime α ν (factor * scale n) /
          stableScaleTime α ν (scale n) *
          (stableScaleTime α ν (scale n) / (n : ℝ))) =ᶠ[atTop]
        fun n => stableScaleTime α ν (factor * scale n) / (n : ℝ) := by
      filter_upwards [hκseqPos, eventually_gt_atTop 0] with n hκpos hn
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp [hκpos.ne', hnR]
    have hprod' := hprod.congr' heq
    rw [hconst] at hprod'
    simpa [d] using hprod'
  obtain ⟨N, hN⟩ := (eventually_atTop.1 h.eventually_scale_pos)
  let normalizedScale : ℕ → ℝ := fun n =>
    if N ≤ n then factor * scale n else 1
  have hnormalizedPos : ∀ n, 0 < n → 0 < normalizedScale n := by
    intro n hn
    dsimp [normalizedScale]
    split_ifs with hNn
    · exact mul_pos hfactor (hN n hNn)
    · norm_num
  have hnormalizedEq : (fun n => normalizedScale n) =ᶠ[atTop]
      fun n => factor * scale n := by
    filter_upwards [eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
    simp [normalizedScale, hn]
  have hnormalizedTop : Tendsto normalizedScale atTop atTop := by
    have hscaledTop : Tendsto (fun n => factor * scale n) atTop atTop :=
      (h.tendsto_scale_atTop hlimit).const_mul_atTop hfactor
    exact hscaledTop.congr' hnormalizedEq.symm
  have hnormalizedTime : Tendsto
      (fun n => stableScaleTime α ν (normalizedScale n) / (n : ℝ)) atTop
      (nhds 1) := by
    exact htime'.congr' (by
      filter_upwards [hnormalizedEq] with n hn
      rw [hn])
  have hnorming : IsStableNorming α ν normalizedScale := by
    refine ⟨hnormalizedPos, hnormalizedTop, ?_⟩
    simpa [stableScaleTime] using hnormalizedTime
  have hlimit' : IsAlphaStable α
      (limit.map fun x => factor⁻¹ * x) :=
    hlimit.map_mul factor⁻¹ (ne_of_gt (inv_pos.mpr hfactor))
  haveI : IsProbabilityMeasure (limit.map fun x => factor⁻¹ * x) :=
    hlimit'.isProbabilityMeasure
  have hrescaled := h.rescale factor⁻¹ (inv_pos.mpr hfactor)
  have hrescaledScaleEq : (fun n => (factor⁻¹)⁻¹ * scale n) =ᶠ[atTop]
      fun n => factor * scale n := by
    filter_upwards [] with n
    simp
  have hrescaledScale : TendstoInDistribution
      (fun n => normalizedIidSum (fun k => (factor⁻¹)⁻¹ * scale k) center n)
      atTop id (fun _ => iidSequenceLaw ν)
      (limit.map fun x => factor⁻¹ * x) := by
    exact hrescaled.2
  have hnormalizedAemeasurable : ∀ n,
      AEMeasurable (normalizedIidSum normalizedScale center n)
        (iidSequenceLaw ν) := by
    intro n
    exact (normalizedIidSum_measurable normalizedScale center n).aemeasurable
  have hnormalizedConvergence : TendstoInDistribution
      (normalizedIidSum normalizedScale center) atTop id
      (fun _ => iidSequenceLaw ν) (limit.map fun x => factor⁻¹ * x) := by
    apply BranchProc.MeasureTheory.TendstoInDistribution.congr_eventually (h := hrescaledScale) ?_ hnormalizedAemeasurable
    filter_upwards [hnormalizedEq, hrescaledScaleEq] with n hnorm hrescale
    filter_upwards [] with ω
    simp only [normalizedIidSum]
    rw [hnorm, hrescale]
  have hmap : IsProbabilityMeasure (limit.map fun x => factor⁻¹ * x) :=
    hlimit'.isProbabilityMeasure
  have hdomain : @IsInDomainOfAttractionAlong ν
      (limit.map fun x => factor⁻¹ * x) inferInstance hmap normalizedScale center :=
    ⟨by
      filter_upwards [eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
      simpa [normalizedScale, hn] using mul_pos hfactor (hN n hn),
      hnormalizedConvergence⟩
  exact ⟨c, hc, normalizedScale, hnorming, hnormalizedEq,
    hmap, hlimit', hdomain⟩

/-- The original Gaussian attraction variance identifies the raw-clock
constant, also for increment laws of infinite variance. -/
theorem IsInDomainOfAttractionAlong.tendsto_stableScaleTime_div_of_gaussian
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {v : ℝ≥0}
    {B : ℕ → ℝ}
    (h : IsInDomainOfAttractionAlong ν (gaussianReal 0 v) B (fun _ => 0))
    (hv : v ≠ 0) :
    Tendsto (fun n : ℕ => stableScaleTime 2 ν (B n) / (n : ℝ))
      atTop (nhds (v : ℝ)⁻¹) := by
  let σ := Real.sqrt (v : ℝ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by exact_mod_cast pos_iff_ne_zero.mpr hv)
  have hs := h.standardize_gaussian_limit hv
  have hslow := hs.stableSlowVariation_two_isSlowlyVarying_of_gaussian
  let U (n : ℕ) := if 0 < σ * B n then σ * B n else 1
  have hU : ∀ n : ℕ, 0 < n → 0 < U n := by
    intro n _
    simp only [U]
    split_ifs <;> positivity
  have heq : (fun n => σ * B n) =ᶠ[atTop] U := by
    filter_upwards [hs.eventually_scale_pos] with n hn
    change 0 < σ * B n at hn
    simp only [U, ite_eq_left hn]
  have hnorm := (hs.congr_normalization heq).isStableNorming_two_of_gaussian hU
  have htimeU : Tendsto (fun n : ℕ => stableScaleTime 2 ν (σ * B n) / (n : ℝ))
      atTop (𝓝 1) := by
    have heq' : (fun n : ℕ => stableScaleTime 2 ν (U n) / (n : ℝ)) =ᶠ[atTop]
        (fun n => stableScaleTime 2 ν (σ * B n) / (n : ℝ)) :=
      heq.symm.mono fun n hn => by
        simpa only [Function.comp_apply] using
          congrArg (fun x => stableScaleTime 2 ν x / (n : ℝ)) hn
    exact hnorm.2.2.congr' heq'
  have hr := ((stableScaleTime_isRegularlyVaryingAtTop hslow).ratio_tendsto hσ).comp
    (h.tendsto_scale_atTop (isStrictlyAlphaStable_gaussianReal_zero hv).isAlphaStable)
  have hr' : Tendsto (fun n : ℕ => stableScaleTime 2 ν (σ * B n) /
      stableScaleTime 2 ν (B n)) atTop (𝓝 (σ ^ 2)) := by
    simpa only [Function.comp_def, Real.rpow_two] using hr
  have heq' : (fun n : ℕ => (stableScaleTime 2 ν (σ * B n) / (n : ℝ)) /
      (stableScaleTime 2 ν (σ * B n) / stableScaleTime 2 ν (B n))) =ᶠ[atTop]
      (fun n => stableScaleTime 2 ν (B n) / (n : ℝ)) := by
    filter_upwards [htimeU.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with n hn
    have hk : stableScaleTime 2 ν (σ * B n) ≠ 0 := by
      intro hz
      simp only [hz, zero_div] at hn
      exact lt_irrefl _ hn
    field_simp [hk]
  have hσsq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt v.2
  simpa only [one_div, hσsq] using
    (htimeU.div hr' (pow_ne_zero 2 hσ.ne')).congr' heq'

/-- Zero-center scalar attraction gives a positive finite raw-clock constant
for every stable index, including Gaussian domains of infinite variance.
No positivity of the finitely many initial normalizers is required. -/
theorem IsInDomainOfAttractionAlong.exists_pos_tendsto_stableScaleTime_div_of_zeroCenter
    {α : ℝ} {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {scale : ℕ → ℝ}
    (h : IsInDomainOfAttractionAlong ν μ scale (fun _ => 0))
    (hlimit : IsAlphaStable α μ) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n : ℕ => stableScaleTime α ν (scale n) / (n : ℝ))
        atTop (nhds d) := by
  rcases lt_or_eq_of_le hlimit.alpha_le_two with hα₂ | heq
  · obtain ⟨c, hc, ht⟩ := h.exists_pos_tendsto_stableScaleTime_div hlimit hα₂
    refine ⟨(2 - α) * cosineTauberianCosineMoment α / c, ?_, ht⟩
    exact div_pos (mul_pos (sub_pos.mpr hα₂)
      (cosineTauberianCosineMoment_pos hlimit.alpha_pos hα₂)) hc
  · subst α
    obtain ⟨v, hv, hμ⟩ :=
      (h.isStrictlyAlphaStable_of_zeroCenter hlimit).exists_gaussianReal_zero
    have hg : IsInDomainOfAttractionAlong ν (gaussianReal 0 v) scale (fun _ => 0) := hμ ▸ h
    exact ⟨(v : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast pos_iff_ne_zero.mpr hv),
      hg.tendsto_stableScaleTime_div_of_gaussian hv⟩

end ProbabilityTheory

end
