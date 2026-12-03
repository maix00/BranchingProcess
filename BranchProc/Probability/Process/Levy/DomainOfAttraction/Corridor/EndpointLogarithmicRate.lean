/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.EndpointComparison
public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.LogarithmicRate
import all BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.Lemmas.EndpointLogRate.Uniform
import all BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.Lemmas.LogarithmicRate.Horizon

namespace BranchProc

/-!
# Uniform endpoint rates for source-process corridors

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.endpoint_logRate_of_stable_attraction`:
  under scalar stable attraction, the source index-one sine centering, inverse
  normalization, `xₙ→∞`, `xₙ/Bₙ→0`, and two-sided stable mass, every real
  horizon `Tₙ/n→ℓ>0` has the corridor/endpoint log rate `ℓ*C`, uniformly over
  starting points `z xₙ` in each fixed internal interval `[-s,s]`, `0≤s<1`.
  The open endpoint window need only intersect `(-1,1)`. The actual source
  probabilities are uniformly eventually positive.

A. A. Mogul'skii, “Small deviations in the sample function space”, Theorem 4,
§5, repeating the finite-window argument of Lemma 1(II), *Teoriya Veroyatnostei
 i ee Primeneniya* 19(4) (1974), 755--765; English translation,
*Theory of Probability and Its Applications* 19(4) (1975), 726--736,
DOI:10.1137/1119081. The same source centered rate, slow entrance/terminal
steering, and finite endpoint cover are used. Spatial margins are squeezed,
not assumed to have zero boundary mass. Right continuity is regularized by
 the existing moment-free result. This is the prescribed-cell endpoint rate;
finite-partition energy and general path-class assembly are separate.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory Skorokhod _root_.Set
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- Source-process endpoint log rate, uniformly on every fixed interior
starting interval, at positive limiting real time density. Only a nonempty
intersection of the terminal window with the corridor interior is required. -/
theorem endpoint_logRate_of_stable_attraction
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hstationary : HasStationaryIncrements X P)
    (hstart : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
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
    (hsmall : Tendsto (fun n => scale n / normalization n) atTop (nhds 0))
    {horizon : ℕ → ℝ≥0} {ell : ℝ}
    (hH : Tendsto (fun n => (horizon n : ℝ) / (n : ℝ)) atTop (nhds ell))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    (hell : 0 < ell) {s l u : ℝ} (hs : 0 ≤ s) (hs1 : s < 1)
    (hwindow : max (-1) l < min 1 u) :
    ∃ C : ℝ, C < 0 ∧ HasStableProcessEscapeRate α (μ : Measure ℝ)
        (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      (∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc (-s) s,
        0 < P (fullSegmentCorridorReturnEvent X 0 (horizon n)
          ((-1 - z) * scale n) ((1 - z) * scale n)
          ((l - z) * scale n) ((u - z) * scale n))) ∧
      TendstoUniformlyOn (fun n z => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
        Real.log (P (fullSegmentCorridorReturnEvent X 0 (horizon n)
          ((-1 - z) * scale n) ((1 - z) * scale n)
          ((l - z) * scale n) ((u - z) * scale n))).toReal)
        (fun _ => ell * C) atTop (Icc (-s) s) := by
  have hL := IsLevyProcess.of_rightContinuous hstart h hstationary hright
  obtain ⟨C, hC, hEscape, hRange⟩ := hY.exists_jointCorridorEscapeRate hcdf
  obtain ⟨a, ha0, ha1⟩ := exists_between hwindow
  obtain ⟨d, had, hd1⟩ := exists_between ha1
  have ha : -1 < a := (le_max_left _ _).trans_lt ha0
  have hd : d < 1 := hd1.trans_le (min_le_left _ _)
  have hla : l ≤ a := ((le_max_right _ _).trans_lt ha0).le
  have hdu : d ≤ u := (hd1.trans_le (min_le_right _ _)).le
  let κ := stableScaleTime α (ν : Measure ℝ)
  let probability (n : ℕ) (z : ℝ) := P (fullSegmentCorridorReturnEvent X 0 (horizon n)
    ((-1 - z) * scale n) ((1 - z) * scale n) ((l - z) * scale n) ((u - z) * scale n))
  let rate (n : ℕ) (z : ℝ) := κ (scale n) / (n : ℝ) * Real.log (probability n z).toReal
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow
  have hlower (b : ℝ) (hb : b < ell * C) :
      ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc (-s) s, 0 < probability n z ∧ b < rate n z := by
    have hh := hL.eventually_uniform_endpoint_log_lower ν μ hν hY hDOA hcenter hinverse
      hscale hsmall hcdf hRange hH hell ha had hd hs hs1 hb
    filter_upwards [hh, hscale.eventually_gt_atTop 0, (hκtop.comp hscale).eventually_gt_atTop 0]
      with n hn hx hk z hz
    obtain ⟨hp, hbN⟩ := hn z hz
    have hpLE : P (fullSegmentCorridorReturnEvent X 0 (horizon n)
        ((-1 - z) * scale n) ((1 - z) * scale n) ((a - z) * scale n) ((d - z) * scale n)) ≤
        probability n z := measure_mono (fullSegmentCorridorReturnEvent_mono_bounds X 0 (horizon n)
          le_rfl le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_right hla z) hx.le)
          (mul_le_mul_of_nonneg_right (sub_le_sub_right hdu z) hx.le))
    have hlog := Real.log_le_log (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))
      (ENNReal.toReal_mono (measure_ne_top _ _) hpLE)
    exact ⟨hp.trans_le hpLE, hbN.trans_le (mul_le_mul_of_nonneg_left hlog
      (div_nonneg hk.le (Nat.cast_nonneg _)))⟩
  have hpos := (hlower (ell * C - 1) (by linarith)).mono fun n hn z hz => (hn z hz).1
  obtain ⟨_, U, _, hU, hbound⟩ := hL.exists_inverseTime_horizon_log_bounds ν μ hν hY
    hDOA hcenter hinverse hscale hsmall hcdf hEscape hRange hH
      (ε := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨C, hC, hRange, hpos, Metric.tendstoUniformlyOn_iff.2 ?_⟩
  intro ε hε
  filter_upwards [hlower (ell * C - ε) (by linarith), hbound,
    hU.eventually (Iio_mem_nhds (show ell * C < ell * C + ε by linarith)),
    (hκtop.comp hscale).eventually_gt_atTop 0]
    with n hln hbn hUn hk z hz
  obtain ⟨hp, hbN⟩ := hln z hz
  have hpLE : probability n z ≤ P (fullSegmentCorridorEvent X 0 (horizon n)
      ((-1 - z) * scale n) ((1 - z) * scale n)) := measure_mono (fun _ hh => hh.1)
  have hlog := Real.log_le_log (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))
    (ENNReal.toReal_mono (measure_ne_top _ _) hpLE)
  have hupper := (mul_le_mul_of_nonneg_left hlog (div_nonneg hk.le (Nat.cast_nonneg _))).trans
    (hbn.2.2.1 ((-1 - z) * scale n) ((1 - z) * scale n) (by ring) (hp.trans_le hpLE))
  change rate n z ≤ U n at hupper
  change dist (ell * C) (rate n z) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hupper.trans_lt hUn]

end ProbabilityTheory.HasIndepIncrements

end
