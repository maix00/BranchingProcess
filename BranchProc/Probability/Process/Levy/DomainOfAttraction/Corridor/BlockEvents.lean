/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.InverseTime
public import BranchProc.Probability.Process.Levy.PathLaw.Range
public import BranchProc.Probability.Process.Stable.PathLaw.UnitInterval
public import BranchProc.Probability.ConvergenceInDistribution.CadlagPath.RangeOscillation
public import BranchProc.Probability.Process.StationaryIncrements.Convergence

namespace BranchProc

/-!
# Range and endpoint probabilities on inverse stable time scales

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.endpoint_probability_liminf_of_timeRatio`:
  for `mₙ/κ(xₙ)→a^α`, the open corridor with an open terminal window has
  liminf at least the corresponding stable path-law mass divided spatially
  by `a`, for arbitrary nonnegative real horizons.
- `BranchProc.ProbabilityTheory.IsLevyProcess.range_probability_limsup_of_timeRatio`:
  the source range event of width `w xₙ` has limsup at most the stable range
  event of width `(w+δ)/a`, for every `δ>0`.

These are the event-specific probability comparisons used in A. A. Mogul'skii,
“Small deviations in the sample function space”, Theorem 4, §5, through
Lemma 3 (31)--(34), *Teoriya Veroyatnostei i ee Primeneniya* 19(4)
(1974), 755--765; English translation, *Theory of Probability and Its
Applications* 19(4) (1975), 726--736, DOI:10.1137/1119081.
The integer core uses the existing inverse-time path-law convergence.
Real horizons use a ceiling, an inner terminal window and negligible bounded
duration increments for the lower bound, and a floor/full-path inclusion for
the upper bound. The vanishing absolute error is used at fixed multiplier
before any slow diagonal, never subtracted from an exponentially small mass.
Open endpoint windows and the arbitrary positive range margin avoid a boundary-nullity assumption.
No two-sided stable mass, finite moment or `xₙ/Bₙ→0` assumption is needed
for these fixed-multiplier comparisons. The later slow diagonal and
full-horizon logarithmic rate remain separate steps.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod
open scoped _root_.Topology _root_.NNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- The open endpoint-window transfer used with Lemma 3 (33)--(34) in
Mogul'skii (1974), Theorem 4, §5, DOI:10.1137/1119081. -/
private theorem endpoint_probability_liminf_of_natTimeRatio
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

/-- Mogul'skii (1974), Theorem 4, §5, endpoint transfer at arbitrary real
physical horizons. Ceiling is used only before the fixed-multiplier limit;
the bounded terminal increment is then negligible in probability. -/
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
    {a : ℝ} (ha : 0 < a) {time : ℕ → ℝ≥0}
    (htime : Tendsto (fun n => (time n : ℝ) /
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (a ^ α)))
    (lower upper l u : ℝ) :
    (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenIntervalEndsIn (lower / a) (upper / a) (l / a) (u / a)) ≤
      atTop.liminf (fun n : ℕ => P (fullSegmentCorridorReturnEvent X 0 (time n)
        (lower * scale n) (upper * scale n) (l * scale n) (u * scale n))) := by
  let Q := (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
  let rounded (n : ℕ) := ⌈(time n : ℝ)⌉₊
  have hceil (n : ℕ) : time n ≤ (rounded n : ℝ≥0) := by
    exact_mod_cast Nat.le_ceil (time n : ℝ)
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκtop := (stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow).comp hscale
  have htR : Tendsto (fun n => (time n : ℝ)) atTop atTop := by
    have hh := htime.pos_mul_atTop (Real.rpow_pos_of_pos ha α) hκtop
    apply hh.congr'
    filter_upwards [hκtop.eventually_gt_atTop 0] with n hn
    change 0 < stableScaleTime α (ν : Measure ℝ) (scale n) at hn
    exact div_mul_cancel₀ _ hn.ne'
  have hroundedTop : Tendsto rounded atTop atTop := tendsto_nat_ceil_atTop.comp htR
  have hroundedRatio : Tendsto (fun n => (rounded n : ℝ) /
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (a ^ α)) := by
    have hprod := (tendsto_nat_ceil_div_atTop.comp htR).mul htime
    simp only [one_mul] at hprod
    apply hprod.congr'
    filter_upwards [htR.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_def, rounded]
    field_simp [hn.ne']
  let durations (n : ℕ) := (rounded n : ℝ≥0) - time n
  have hduration (n : ℕ) : durations n ≤ 1 := by
    dsimp only [durations]
    rw [tsub_le_iff_right]
    apply NNReal.coe_le_coe.mp
    change (rounded n : ℝ) ≤ 1 + (time n : ℝ)
    dsimp only [rounded]
    exact (Nat.ceil_lt_add_one (time n).property).le.trans_eq (add_comm _ _)
  have hadd (n : ℕ) : time n + durations n = (rounded n : ℝ≥0) :=
    add_tsub_cancel_of_le (hceil n)
  have hsmall := h.stationaryIncrements.tendstoInMeasure_smul_increment_of_bounded_duration
    h.ae_cadlag (fun _ => h.aemeasurable_eval _) time durations
    (Eventually.of_forall hduration) (tendsto_inv_atTop_zero.comp hscale)
  have hinner (η : ℝ) (hη : 0 < η) :
      Q (rangeInOpenIntervalEndsIn (lower / a) (upper / a) ((l + η) / a) ((u - η) / a)) ≤
        atTop.liminf (fun n => P (fullSegmentCorridorReturnEvent X 0 (time n)
          (lower * scale n) (upper * scale n) (l * scale n) (u * scale n))) := by
    let bad (n : ℕ) := {ω | η ≤ ‖(scale n)⁻¹ •
      (X (time n + durations n) ω - X (time n) ω)‖}
    have hbad : Tendsto (fun n => P (bad n)) atTop (nhds 0) := by
      simpa only [bad, Function.comp_apply, sub_zero] using (tendstoInMeasure_iff_norm.1 hsmall η hη)
    have hb := h.endpoint_probability_liminf_of_natTimeRatio ν μ hν hY hDOA hcenter
      hinverse hscale ha hroundedTop hroundedRatio lower upper (l + η) (u - η)
    apply hb.trans
    have hle : ∀ᶠ n : ℕ in atTop,
        P (fullSegmentCorridorReturnEvent X 0 (rounded n : ℝ≥0)
          (lower * scale n) (upper * scale n) ((l + η) * scale n) ((u - η) * scale n)) ≤
        P (fullSegmentCorridorReturnEvent X 0 (time n)
          (lower * scale n) (upper * scale n) (l * scale n) (u * scale n)) + P (bad n) := by
      filter_upwards [hscale.eventually_gt_atTop 0] with n hx
      apply (measure_mono ?_).trans (measure_union_le _ _)
      intro ω hω
      by_cases hbadω : ω ∈ bad n
      · exact Or.inr hbadω
      · apply Or.inl
        change ¬ η ≤ ‖(scale n)⁻¹ •
          (X (time n + durations n) ω - X (time n) ω)‖ at hbadω
        have hnorm : (scale n)⁻¹ * |X (rounded n : ℝ≥0) ω - X (time n) ω| < η := by
          simpa only [hadd, smul_eq_mul, Real.norm_eq_abs,
            abs_mul, abs_inv, abs_of_pos hx] using (not_le.1 hbadω)
        rw [← div_eq_inv_mul, div_lt_iff₀ hx] at hnorm
        apply fullReturn_inter_small_terminalIncrement_subset_prefixReturn X 0
          (time n) (rounded n : ℝ≥0) (hceil n)
          (lower * scale n) (upper * scale n) (l * scale n) (u * scale n) (η * scale n)
        constructor
        · simpa only [add_mul, sub_mul] using hω
        · change dist (X (0 + (rounded n : ℝ≥0)) ω) (X (0 + time n) ω) < η * scale n
          simpa only [zero_add, Real.dist_eq] using hnorm
    have hl := liminf_le_liminf hle
    exact hl.trans_eq (ENNReal.liminf_add_of_right_tendsto_zero hbad
      (fun n => P (fullSegmentCorridorReturnEvent X 0 (time n)
        (lower * scale n) (upper * scale n) (l * scale n) (u * scale n))))
  -- Open endpoint windows are exhausted by their inner windows; no atom assumption.
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by dsimp [ε]; positivity
  have hεmono : Antitone ε := by
    intro i j hij
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (Nat.add_le_add_right hij 1)
  let G (k : ℕ) := rangeInOpenIntervalEndsIn (lower / a) (upper / a)
    ((l + ε k) / a) ((u - ε k) / a)
  have hGmono : Monotone G := by
    intro i j hij f hf
    exact ⟨hf.1, lt_of_le_of_lt (div_le_div_of_nonneg_right
      (by linarith [hεmono hij]) ha.le) hf.2.1,
      lt_of_lt_of_le hf.2.2 (div_le_div_of_nonneg_right
        (sub_le_sub_left (hεmono hij) u) ha.le)⟩
  have hG : rangeInOpenIntervalEndsIn (lower / a) (upper / a) (l / a) (u / a) = ⋃ k, G k := by
    ext f
    constructor
    · intro hf
      have hlow : 0 < a * f ⊤ - l := by have hh := (div_lt_iff₀ ha).1 hf.2.1; linarith
      have hupp : 0 < u - a * f ⊤ := by have hh := (lt_div_iff₀ ha).1 hf.2.2; linarith
      have hzero : Tendsto ε atTop (nhds 0) := by
        simpa only [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      obtain ⟨k, hk⟩ := (hzero.eventually (Iio_mem_nhds (lt_min hlow hupp))).exists
      refine Set.mem_iUnion.2 ⟨k, ?_⟩
      refine ⟨hf.1, ?_, ?_⟩
      · apply (div_lt_iff₀ ha).2; linarith [(lt_min_iff.1 hk).1]
      · apply (lt_div_iff₀ ha).2; linarith [(lt_min_iff.1 hk).2]
    · intro hf
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hf
      exact ⟨hk.1, lt_trans ((div_lt_div_iff_of_pos_right ha).2 (by linarith [hε k])) hk.2.1,
        lt_trans hk.2.2 ((div_lt_div_iff_of_pos_right ha).2 (by linarith [hε k]))⟩
  rw [hG, hGmono.measure_iUnion]
  exact iSup_le fun k => hinner (ε k) (hε k)

/-- The range transfer used with Lemma 3 (31)--(32) in Mogul'skii (1974),
Theorem 4, §5, DOI:10.1137/1119081. The positive width margin avoids a
boundary-nullity assumption. -/
private theorem range_probability_limsup_of_natTimeRatio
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
    unfold Measure.toProbabilityMeasure
    rw [htarg]
    exact hpath
  have hb := BranchProc.MeasureTheory.TendstoInDistribution.limsup_measure_rangeOscillationLe_le_of_scalePath (hlimit := hdist) (width := width)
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

/-- Mogul'skii (1974), Theorem 4, §5, range upper comparison at arbitrary
nonnegative real horizons. The integer floor is contained in the requested
horizon at the full-path level, not merely at its rational observation times. -/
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
    {a : ℝ} (ha : 0 < a) {time : ℕ → ℝ≥0}
    (htime : Tendsto (fun n => (time n : ℝ) /
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (a ^ α)))
    (width : ℝ) {margin : ℝ} (hmargin : 0 < margin) :
    atTop.limsup (fun n : ℕ => P (rationalHorizonTubeEvent X (time n) (width * scale n))) ≤
      (hY.toIsLevyProcess.unitIntervalPathLaw 1 : Measure (CadlagPath unitInterval ℝ))
        (rangeTubeStartingAtZero ((width + margin) / (2 * a))) := by
  let rounded (n : ℕ) := ⌊(time n : ℝ)⌋₊
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκtop := (stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow).comp hscale
  have htR : Tendsto (fun n => (time n : ℝ)) atTop atTop := by
    have hh := htime.pos_mul_atTop (Real.rpow_pos_of_pos ha α) hκtop
    apply hh.congr'
    filter_upwards [hκtop.eventually_gt_atTop 0] with n hn
    change 0 < stableScaleTime α (ν : Measure ℝ) (scale n) at hn
    exact div_mul_cancel₀ _ hn.ne'
  have hroundedTop : Tendsto rounded atTop atTop := tendsto_nat_floor_atTop.comp htR
  have hroundedRatio : Tendsto (fun n => (rounded n : ℝ) /
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (a ^ α)) := by
    have hprod := (tendsto_nat_floor_div_atTop.comp htR).mul htime
    simp only [one_mul] at hprod
    apply hprod.congr'
    filter_upwards [htR.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_def, rounded]
    field_simp [hn.ne']
  have hb := h.range_probability_limsup_of_natTimeRatio ν μ hν hY hDOA hcenter
    hinverse hscale ha hroundedTop hroundedRatio width hmargin
  apply le_trans (b := atTop.limsup (fun n =>
    P (rationalHorizonTubeEvent X (rounded n : ℝ≥0) (width * scale n)))) _ hb
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [] with n
  apply measure_mono_ae
  filter_upwards [h.ae_cadlag] with ω hω hmem
  apply mem_rationalHorizonTubeEvent_mono_horizon X ω hω.isRightContinuous _ _ hmem
  exact_mod_cast Nat.floor_le (time n).property

end ProbabilityTheory.IsLevyProcess

end
