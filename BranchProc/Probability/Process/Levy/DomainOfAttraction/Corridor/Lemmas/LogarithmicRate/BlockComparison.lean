/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.BlockEvents
import BranchProc.Probability.MeasureTheory.Asymptotics.LogarithmicRate
import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Basic

namespace BranchProc

/-!
# Fixed-block comparisons retained by the slow diagonal

## Internal proof declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.eventually_inverseTime_block_comparisons`:
  for fixed `a>1` and `mₙ/κ(xₙ)→a^α`, retain the range upper comparison
  at reference radius `1/(a-1)` and any finite family of open endpoint lower log bounds.
  A reference window is only used once its mass is positive.

This is the finite-intersection step for Mogul'skii (1974), “Small deviations
in the sample function space”, Theorem 4, §5, Lemma 3 (31)--(34), pp. 761--763,
DOI:10.1137/1119081. It is proof support for the single slow selector, not a
second selector or a boundary-continuity assumption.
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.Skorokhod
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

lemma eventually_inverseTime_block_comparisons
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
    {a : ℝ} (ha : 1 < a) {time : ℕ → ℝ≥0}
    (htime : Tendsto (fun n => (time n : ℝ) /
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (a ^ α)))

    {I : Type*} [Finite I] (lower upper l u : I → ℝ) :
    let Q := (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ))
    ∀ᶠ n : ℕ in atTop,
      (0 < Q (stableProcessTube (1 / (a - 1))) →
        P (rationalHorizonTubeEvent X (time n : ℝ≥0) (2 * scale n)) ≤
          ENNReal.ofReal (2 * (Q (stableProcessTube (1 / (a - 1)))).toReal)) ∧
      ∀ i : I,
        0 < Q (rangeInOpenIntervalEndsIn (lower i / a) (upper i / a) (l i / a) (u i / a)) →
        0 < P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
          (lower i * scale n) (upper i * scale n) (l i * scale n) (u i * scale n)) ∧
        Real.log (Q (rangeInOpenIntervalEndsIn
          (lower i / a) (upper i / a) (l i / a) (u i / a))).toReal - Real.log 2 ≤
          Real.log (P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
            (lower i * scale n) (upper i * scale n) (l i * scale n) (u i * scale n))).toReal := by
  let Q := (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ))
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hrange : ∀ᶠ n : ℕ in atTop,
      0 < Q (stableProcessTube (1 / (a - 1))) →
        P (rationalHorizonTubeEvent X (time n : ℝ≥0) (2 * scale n)) ≤
          ENNReal.ofReal (2 * (Q (stableProcessTube (1 / (a - 1)))).toReal) := by
    by_cases hp : 0 < Q (stableProcessTube (1 / (a - 1)))
    · have hu := h.range_probability_limsup_of_timeRatio ν μ hν hY hDOA hcenter
        hinverse hscale ha0 htime 2 (margin := 2 / (a - 1)) (by positivity)
      have hw : (2 + 2 / (a - 1)) / (2 * a) = 1 / (a - 1) := by
        field_simp [ha0.ne', (sub_pos.2 ha).ne']; ring
      rw [hw] at hu
      have hreal : 0 < (Q (stableProcessTube (1 / (a - 1)))).toReal :=
        ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
      have hstrict : Q (stableProcessTube (1 / (a - 1))) <
          ENNReal.ofReal (2 * (Q (stableProcessTube (1 / (a - 1)))).toReal) := by
        calc
          _ = ENNReal.ofReal (Q (stableProcessTube (1 / (a - 1)))).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
      have he := eventually_lt_of_limsup_lt (hu.trans_lt hstrict)
      exact he.mono fun _ hn _ => hn.le
    · exact Eventually.of_forall fun _ hh => False.elim (hp hh)
  have hwindow (i : I) : ∀ᶠ n : ℕ in atTop,
      0 < Q (rangeInOpenIntervalEndsIn (lower i / a) (upper i / a) (l i / a) (u i / a)) →
      0 < P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
        (lower i * scale n) (upper i * scale n) (l i * scale n) (u i * scale n)) ∧
      Real.log (Q (rangeInOpenIntervalEndsIn
        (lower i / a) (upper i / a) (l i / a) (u i / a))).toReal - Real.log 2 ≤
        Real.log (P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
          (lower i * scale n) (upper i * scale n) (l i * scale n) (u i * scale n))).toReal := by
    by_cases hp : 0 < Q (rangeInOpenIntervalEndsIn
        (lower i / a) (upper i / a) (l i / a) (u i / a))
    · have hl := h.endpoint_probability_liminf_of_timeRatio ν μ hν hY hDOA hcenter
        hinverse hscale ha0 htime (lower i) (upper i) (l i) (u i)
      have hu : atTop.limsup (fun n : ℕ =>
          P (fullSegmentCorridorReturnEvent X 0 (time n : ℝ≥0)
            (lower i * scale n) (upper i * scale n) (l i * scale n) (u i * scale n))) ≤ 1 :=
        limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => prob_le_one)
      have he := eventually_log_bounds_of_liminf_limsup hp (measure_ne_top _ _)
        (by norm_num : (0 : ℝ≥0∞) < 1) (by simp)
        (Eventually.of_forall fun _ => measure_ne_top _ _) hl hu (by norm_num : (1 : ℝ) < 2)
      exact he.mono fun _ hn _ => ⟨hn.1, hn.2.1⟩
    · exact Eventually.of_forall fun _ hh => False.elim (hp hh)
  filter_upwards [hrange, eventually_all.2 hwindow] with n hr he
  exact ⟨hr, he⟩

end ProbabilityTheory.IsLevyProcess
