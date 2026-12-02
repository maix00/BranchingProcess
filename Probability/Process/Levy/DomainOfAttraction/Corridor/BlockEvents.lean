/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.Process.Levy.DomainOfAttraction.Corridor.InverseTime
public import Probability.Process.Levy.PathLaw.Range
public import Probability.Process.Stable.PathLaw.UnitInterval
public import Probability.ConvergenceInDistribution.CadlagPath.RangeOscillation

/-!
# Range and endpoint probabilities on inverse stable time scales

## Public declarations

- `ProbabilityTheory.IsLevyProcess.endpoint_probability_liminf_of_timeRatio`:
  for `mₙ/κ(xₙ)→a^α`, the open corridor with an open terminal window has
  liminf at least the corresponding stable path-law mass divided spatially
  by `a`.
- `ProbabilityTheory.IsLevyProcess.range_probability_limsup_of_timeRatio`:
  the source range event of width `w xₙ` has limsup at most the stable range
  event of width `(w+δ)/a`, for every `δ>0`.

These are the event-specific probability comparisons used in A. A. Mogul'skii,
“Small deviations in the sample function space”, Theorem 4, §5, through
Lemma 3 (31)--(34), *Teoriya Veroyatnostei i ee Primeneniya* 19(4)
(1974), 755--765; English translation, *Theory of Probability and Its
Applications* 19(4) (1975), 726--736, DOI:10.1137/1119081.
Both use the same inverse-time path-law convergence. Open endpoint windows
and the arbitrary positive range margin avoid a boundary-nullity assumption.
No two-sided stable mass, finite moment or `xₙ/Bₙ→0` assumption is needed
for these fixed-multiplier comparisons. The later slow diagonal and
full-horizon logarithmic rate remain separate steps.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Skorokhod
open scoped Topology NNReal

namespace ProbabilityTheory.IsLevyProcess

/-- The open endpoint-window transfer used with Lemma 3 (33)--(34) in
Mogul'skii (1974), Theorem 4, §5, DOI:10.1137/1119081. -/
theorem endpoint_probability_liminf_of_timeRatio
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
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (a ^ α)))
    (lower upper l u : ℝ) :
    (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenIntervalEndsIn (lower / a) (upper / a) (l / a) (u / a)) ≤
      atTop.liminf (fun n : ℕ => P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
        (lower * scale n) (upper * scale n) (l * scale n) (u * scale n))) := by
  have hpath := h.tendsto_scaledPathLaw_of_timeRatio ν μ hν hY hDOA hcenter
    hinverse hscale ha ht htime
  have hb := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hpath
    (isOpen_rangeInOpenIntervalEndsIn lower upper l u)
  have hm (c : ℝ) : Measurable (scalePath c : CadlagPath unitInterval ℝ → _) :=
    (continuous_scalePath.comp (continuous_const.prodMk continuous_id)).measurable
  have hmap :
      (((hY.toIsLevyProcess.unitIntervalPathLaw 1).map (scalePath a)) : Measure _)
          (rangeInOpenIntervalEndsIn lower upper l u) =
        (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure _)
          (rangeInOpenIntervalEndsIn (lower / a) (upper / a) (l / a) (u / a)) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hm a)
      (measurableSet_rangeInOpenIntervalEndsIn _ _ _ _)]
    congr 1
    ext f
    exact mem_rangeInOpenIntervalEndsIn_scalePath_iff ha f
  have heq : (fun n : ℕ =>
      (((h.unitIntervalPathLaw (time n : ℝ≥0)).map (scalePath (scale n)⁻¹)) : Measure _)
        (rangeInOpenIntervalEndsIn lower upper l u)) =ᶠ[atTop]
      (fun n : ℕ => P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
        (lower * scale n) (upper * scale n) (l * scale n) (u * scale n))) := by
    filter_upwards [hscale.eventually_gt_atTop 0] with n hx
    rw [h.unitIntervalPathLaw_measure_scaled_rangeInOpenIntervalEndsIn _ (inv_pos.2 hx)]
    simp only [div_inv_eq_mul]
  simpa only [hmap, liminf_congr heq] using hb

/-- The range transfer used with Lemma 3 (31)--(32) in Mogul'skii (1974),
Theorem 4, §5, DOI:10.1137/1119081. The positive width margin avoids a
boundary-nullity assumption. -/
theorem range_probability_limsup_of_timeRatio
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
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (a ^ α)))
    (width : ℝ) {margin : ℝ} (hmargin : 0 < margin) :
    atTop.limsup (fun n : ℕ =>
      P (rationalHorizonTubeEvent X (time n : ℝ≥0) (width * scale n))) ≤
      (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeTubeStartingAtZero ((width + margin) / (2 * a))) := by
  let laws (n : ℕ) := (h.unitIntervalPathLaw (time n : ℝ≥0)).map (scalePath (scale n)⁻¹)
  let Q := hY.toIsLevyProcess.unitIntervalPathLaw 1
  have hpath := h.tendsto_scaledPathLaw_of_timeRatio ν μ hν hY hDOA hcenter
    hinverse hscale ha ht htime
  have hdist : TendstoInDistribution (fun _ : ℕ => id) atTop id
      (fun n => (laws n : Measure _)) ((Q : Measure _).map (scalePath a)) := by
    refine ⟨fun _ => measurable_id.aemeasurable, measurable_id.aemeasurable, ?_⟩
    simp only [Measure.map_id]
    have htarg : (⟨Measure.map (scalePath a) (Q : Measure _), inferInstance⟩ :
        ProbabilityMeasure (CadlagPath unitInterval ℝ)) = Q.map (scalePath a) := by
      apply Subtype.ext
      change Measure.map (scalePath a) (Q : Measure _) = (Q.map (scalePath a) : Measure _)
      exact (ProbabilityMeasure.toMeasure_map Q).symm
    rw [htarg]
    exact hpath
  have hb := hdist.limsup_measure_rangeOscillationLe_le_of_scalePath (width := width)
    (hY.isStableClockProcessLaw_unitIntervalPathLaw.ae_start_eq_zero) ha hmargin
  simp only [Measure.map_id] at hb
  have hsource : (fun n => (laws n : Measure _) (oscillationInOpenTube width)) =ᶠ[atTop]
      (fun n => P (rationalHorizonTubeEvent X (time n : ℝ≥0) (width * scale n))) := by
    filter_upwards [hscale.eventually_gt_atTop 0] with n hx
    rw [h.unitIntervalPathLaw_measure_scaled_oscillationInOpenTube _ (inv_pos.2 hx)]
    simp only [div_inv_eq_mul]
  apply le_trans (b := atTop.limsup (fun n =>
    (laws n : Measure _) (rangeOscillationLe width))) _ hb
  rw [← limsup_congr hsource]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [] with n
  apply measure_mono
  rintro f ⟨δ, hδ, hf⟩ s t
  simpa only [Real.dist_eq] using (hf s t).trans (by linarith)

end ProbabilityTheory.IsLevyProcess

end
