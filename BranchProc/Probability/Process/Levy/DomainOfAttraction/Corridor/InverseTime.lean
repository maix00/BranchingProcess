/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.FixedWidth
public import BranchProc.Probability.Distributions.Stable.Attraction.NormingRatios.SlowVariation
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse

namespace BranchProc

/-!
# Corridors on the rounded inverse stable time scale

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.tendsto_scaledPathLaw_of_timeRatio`:
  the actual laws scaled by `xₙ` converge to the stable law scaled by `a`,
  whenever `mₙ/κ(xₙ)→a^α>0`; no event-boundary hypothesis is needed.
- `BranchProc.ProbabilityTheory.IsLevyProcess.corridor_probability_bounds_of_timeRatio`:
  if deterministic integer times satisfy `mₙ/κ(xₙ)→a^α>0`, the source
  corridor probabilities have the limiting stable open/closed bounds at
  radius `1/a`; the block norming and functional limits are derived.
- `BranchProc.ProbabilityTheory.IsLevyProcess.corridor_probability_bounds_on_inverseScale`:
  for scalar stable attraction along `Bₙ`, the source inverse relation
  `κ(Bₙ)/n → 1`, `xₙ → ∞`, and fixed `a>0`, put `mₙ=⌊κ(a xₙ)⌋`.
  Then the probabilities of the physical corridor `(-xₙ,xₙ)` up to `mₙ`
  have liminf at least `Q(O(-1/a,1/a))` and limsup at most
  `Q(C(-1/a,1/a))`.

Here `κ(u)=u^α/L*(u)` is computed from the time-one law, and `Q` is the
specified strictly stable unit-interval path law. Its slow variation, the
rounded inverse limit `B(mₙ)/xₙ → a`, and functional convergence are derived.
The inverse relation is the one explicitly required in A. A. Mogul'skii,
“Small deviations in the sample function space”, Theorem 4, §5, reusing
(39)--(41), p. 762 of *Teoriya Veroyatnostei i ee Primeneniya* 19(4)
(1974), 755--765; English translation, *Theory of Probability and Its
Applications* 19(4) (1975), 726--736, DOI:10.1137/1119081. It is not
silently inferred for an arbitrary normalization of the limiting stable law.
No finite variance, full-prefix positivity, boundary-nullity or smallness
condition `xₙ/Bₙ → 0` is needed for this fixed-multiplier step. The source's
right-continuous-to-càdlàg packaging and later slow-multiplier limit are
separate obligations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod
open scoped _root_.Topology _root_.NNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- At any integer block times with `mₙ/κ(xₙ)→a^α`, the actual path laws
scaled by `xₙ` converge to the stable path law scaled by `a`. This keeps range
and endpoint events on the same source path law. -/
theorem tendsto_scaledPathLaw_of_timeRatio
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    {a : ℝ} (ha : 0 < a) {time : ℕ → ℕ}
    (ht : Tendsto time atTop atTop)
    (htime : Tendsto (fun n => (time n : ℝ) /
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (a ^ α))) :
    Tendsto (fun n => (h.unitIntervalPathLaw (time n : ℝ≥0)).map (scalePath (scale n)⁻¹))
      atTop (nhds ((hY.toIsLevyProcess.unitIntervalPathLaw 1).map (scalePath a))) := by
  have hs := hY.increments.strictlyStable
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hs
  have hα₀ := hs.isAlphaStable.alpha_pos
  have hα₂ := hs.isAlphaStable.alpha_le_two
  have hnormTop := hDOA.tendsto_scale_atTop hs.isAlphaStable
  have hratio0 := tendsto_normalization_div_scale_of_blockLengthRatio hnormTop hinverse
    hα₀ hα₂ hslow hscale (Real.rpow_pos_of_pos ha α) ht htime
  have hroot : (a ^ α) ^ (1 / α) = a := by
    rw [← Real.rpow_mul ha.le]
    have hm : α * (1 / α) = 1 := by field_simp [hα₀.ne']
    rw [hm, Real.rpow_one]
  have hratio : Tendsto (fun n => normalization (time n) / scale n) atTop (nhds a) := by
    simpa only [hroot] using hratio0
  have hpath := (h.tendsto_normalizedPathLaw_of_stable_attraction ν μ hν hY hDOA hcenter).comp ht
  have hmapped := ProbabilityMeasure.tendsto_map_scalePath hpath hratio
  apply hmapped.congr'
  filter_upwards [ht.eventually hDOA.eventually_scale_pos, hscale.eventually_gt_atTop 0]
    with n hB hx
  apply Subtype.ext
  change Measure.map (scalePath (normalization (time n) / scale n))
      (Measure.map (scalePath (normalization (time n))⁻¹)
        (h.unitIntervalPathLaw (time n : ℝ≥0) : Measure _)) =
        Measure.map (scalePath (scale n)⁻¹)
          (h.unitIntervalPathLaw (time n : ℝ≥0) : Measure _)
  have hm (c : ℝ) : Measurable (scalePath c : CadlagPath unitInterval ℝ → _) :=
    (continuous_scalePath.comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.map_map (hm _) (hm _)]
  congr 1
  funext f
  apply CadlagPath.ext
  intro t
  simp only [Function.comp_def, scalePath_apply]
  field_simp [hB.ne', hx.ne']

/-- A deterministic block time asymptotic to `a^α κ(xₙ)` has the stable
open/closed corridor probability bounds at radius `1/a`. This is the general
time-ratio transfer behind Mogul'skii (1974), Theorem 4, (39)--(44). -/
theorem corridor_probability_bounds_of_timeRatio
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    {a : ℝ} (ha : 0 < a) {time : ℕ → ℕ}
    (ht : Tendsto time atTop atTop)
    (htime : Tendsto (fun n => (time n : ℝ) /
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (a ^ α))) :
    (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval (-1 / a) (1 / a)) ≤
      atTop.liminf (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
        (-(scale n)) (scale n))) ∧
    atTop.limsup (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
        (-(scale n)) (scale n))) ≤
      (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeInClosedInterval (-1 / a) (1 / a)) := by
  have hpath := h.tendsto_scaledPathLaw_of_timeRatio ν μ hν hY hDOA hcenter
    hinverse hscale ha ht htime
  have hb := ProbabilityMeasure.corridor_probability_bounds_of_tendsto_scale hpath
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1))
    (by norm_num : (0 : ℝ) < 1) (-1) 1
  simp only [div_one] at hb
  have hmapOpen :
      (((hY.toIsLevyProcess.unitIntervalPathLaw 1).map (scalePath a)) : Measure _)
          (rangeInOpenInterval (-1) 1) =
        (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure _)
          (rangeInOpenInterval (-1 / a) (1 / a)) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply
      (show Measurable (scalePath a : CadlagPath unitInterval ℝ → _) from
        (continuous_scalePath.comp (continuous_const.prodMk continuous_id)).measurable)
      (measurableSet_rangeInOpenInterval _ _)]
    congr 1
    ext f
    exact mem_rangeInOpenInterval_scalePath_iff ha f
  have hmapClosed :
      (((hY.toIsLevyProcess.unitIntervalPathLaw 1).map (scalePath a)) : Measure _)
          (rangeInClosedInterval (-1) 1) =
        (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure _)
          (rangeInClosedInterval (-1 / a) (1 / a)) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply
      (show Measurable (scalePath a : CadlagPath unitInterval ℝ → _) from
        (continuous_scalePath.comp (continuous_const.prodMk continuous_id)).measurable)
      (measurableSet_rangeInClosedInterval _ _)]
    congr 1
    ext f
    exact mem_rangeInClosedInterval_scalePath_iff ha f
  have heq : (fun n : ℕ =>
      (((h.unitIntervalPathLaw (time n : ℝ≥0)).map (scalePath (scale n)⁻¹)) : Measure _)
        (rangeInOpenInterval (-1) 1)) =ᶠ[atTop]
      (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
        (-(scale n)) (scale n))) := by
    filter_upwards [hscale.eventually_gt_atTop 0] with n hx
    rw [h.unitIntervalPathLaw_measure_scaled_rangeInOpenInterval _ (inv_pos.2 hx)]
    simp only [div_inv_eq_mul, neg_one_mul, one_mul]
  simpa only [hmapOpen, hmapClosed, liminf_congr heq, limsup_congr heq] using hb


/-- The rounded-time probability comparison in Mogul'skii (1974), Theorem 4,
§5, equations (39)--(41), with open and closed limiting events kept distinct. -/
theorem corridor_probability_bounds_on_inverseScale
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    {a : ℝ} (ha : 0 < a) :
    let time := Asymptotics.floorBlockLength
      (fun n => stableScaleTime α (ν : Measure ℝ) (a * scale n))
    (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval (-1 / a) (1 / a)) ≤
      atTop.liminf (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
        (-(scale n)) (scale n))) ∧
    atTop.limsup (fun n : ℕ => P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
        (-(scale n)) (scale n))) ≤
      (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeInClosedInterval (-1 / a) (1 / a)) := by
  let time := Asymptotics.floorBlockLength
    (fun n => stableScaleTime α (ν : Measure ℝ) (a * scale n))
  have hs := hY.increments.strictlyStable
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hs
  have hκ := stableScaleTime_isRegularlyVaryingAtTop hslow
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hs.isAlphaStable.alpha_pos hs.isAlphaStable.alpha_le_two hslow
  have harg := hκtop.comp (hscale.const_mul_atTop ha)
  have htimeTop : Tendsto time atTop atTop := Asymptotics.tendsto_floorBlockLength_atTop harg
  have htimeRatio : Tendsto (fun n => (time n : ℝ) /
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (a ^ α)) := by
    have hmul := (Asymptotics.tendsto_floorBlockLength_div_argument harg).mul
      ((hκ.ratio_tendsto ha).comp hscale)
    have hm : Tendsto (fun n =>
        (time n : ℝ) / stableScaleTime α (ν : Measure ℝ) (a * scale n) *
          (stableScaleTime α (ν : Measure ℝ) (a * scale n) /
            stableScaleTime α (ν : Measure ℝ) (scale n))) atTop (nhds (a ^ α)) := by
      simpa only [one_mul, Function.comp_def, time, Asymptotics.floorBlockLength] using hmul
    apply hm.congr'
    filter_upwards [harg.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_def] at hn
    field_simp [hn.ne']
  exact h.corridor_probability_bounds_of_timeRatio ν μ hν hY hDOA hcenter
    hinverse hscale ha htimeTop htimeRatio

end ProbabilityTheory.IsLevyProcess

end
