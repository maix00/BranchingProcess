/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.InverseTime
import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer
import BranchProc.Probability.Process.Stable.PathLaw.UnitInterval
import BranchProc.Probability.MeasureTheory.Asymptotics.LogarithmicRate

namespace BranchProc

/-!
# Fixed-multiplier logarithmic comparison

## Internal proof declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.eventually_inverseTime_log_bounds`: for
  fixed `a>1` and `mₙ/κ(xₙ)→a^α`, the log corridor probability to `mₙ` lies
  eventually between `log Q(I(1/(a+1))) - log 2` and
  `log Q(I(1/(a-1))) + log 2`, and the source probability is positive.

This is the open/closed width squeeze underlying A. A. Mogul'skii,
“Small deviations in the sample function space”, Theorem 4, §5, reusing
(41)--(42), p. 762, *Teoriya Veroyatnostei i ee Primeneniya* 19(4)
(1974), 755--765; English translation, *Theory of Probability and Its
Applications* 19(4) (1975), 726--736, DOI:10.1137/1119081.
The two-sided reference-law condition is used for strictly positive corridor
masses, not asserted to imply zero mass on every corridor boundary.
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.Skorokhod
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

section

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

lemma eventually_inverseTime_log_bounds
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
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    {a : ℝ} (ha : 1 < a) {time : ℕ → ℕ}
    (htop : Tendsto time atTop atTop)
    (htime : Tendsto (fun n => (time n : ℝ) /
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (a ^ α))) :
    let Q := hY.unitIntervalPathLaw
    ∀ᶠ n : ℕ in atTop,
      0 < P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0) (-scale n) (scale n)) ∧
      Real.log ((Q : Measure (CadlagPath unitInterval ℝ))
          (stableProcessCenteredCorridor (1 / (a + 1)))).toReal - Real.log 2 ≤
        Real.log (P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
          (-scale n) (scale n))).toReal ∧
      Real.log (P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
          (-scale n) (scale n))).toReal ≤
        Real.log ((Q : Measure (CadlagPath unitInterval ℝ))
          (stableProcessCenteredCorridor (1 / (a - 1)))).toReal + Real.log 2 := by
  let Q := hY.unitIntervalPathLaw
  have hQ := hY.isStableClockProcessLaw_unitIntervalPathLaw
  have hmass (r : ℝ) : (Q : Measure (CadlagPath unitInterval ℝ))
      (stableProcessCenteredCorridor r) =
      (Q : Measure (CadlagPath unitInterval ℝ)) (rangeInOpenInterval (-r) r) := by
    rw [hQ.measure_stableProcessCenteredCorridor_eq hY r]
    exact (hY.toIsLevyProcess.unitIntervalPathLaw_measure_rangeInOpenInterval 1 (-r) r).symm
  obtain ⟨hnegative, hpositive⟩ := hY.increments.strictlyStable.twoSidedMass_of_cdfAtZero hcdf
  have hpos (r : ℝ) (hr : 0 < r) : 0 < (Q : Measure (CadlagPath unitInterval ℝ))
      (stableProcessCenteredCorridor r) := by
    rw [hQ.measure_stableProcessCenteredCorridor_eq hY r]
    exact hY.measure_fullSegmentCorridor_pos (-r) r (by linarith) hr hpositive hnegative
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hlow : 1 / (a + 1) < 1 / a :=
    one_div_lt_one_div_of_lt ha0 (by linarith)
  have hupp : 1 / a < 1 / (a - 1) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hb := h.corridor_probability_bounds_of_timeRatio ν μ hν hY hDOA hcenter
    hinverse hscale ha0 htop htime
  simp only [neg_div] at hb
  have hlo : (Q : Measure (CadlagPath unitInterval ℝ))
      (stableProcessCenteredCorridor (1 / (a + 1))) ≤
      atTop.liminf (fun n : ℕ => P (fullSegmentCorridorEvent X 0
        (time n : ℝ≥0)
        (-scale n) (scale n))) := by
    apply le_trans _ hb.1
    rw [hmass]
    apply measure_mono
    rintro f ⟨margin, hm, hf⟩
    refine ⟨margin, hm, fun t => ?_⟩
    have ht := hf t
    constructor <;> linarith [ht.1, ht.2]
  have hup : atTop.limsup (fun n : ℕ => P (fullSegmentCorridorEvent X 0
        (time n : ℝ≥0)
        (-scale n) (scale n))) ≤
      (Q : Measure (CadlagPath unitInterval ℝ))
        (stableProcessCenteredCorridor (1 / (a - 1))) := by
    apply le_trans hb.2
    rw [hmass]
    apply measure_mono
    apply rangeInClosedInterval_subset_rangeInOpenInterval <;> linarith
  exact eventually_log_bounds_of_liminf_limsup
    (hpos _ (by positivity)) (measure_lt_top _ _).ne
    (hpos _ (by positivity)) (measure_lt_top _ _).ne
    (Eventually.of_forall fun n => (measure_lt_top _ _).ne)
    hlo hup (by norm_num : (1 : ℝ) < 2)

end ProbabilityTheory.IsLevyProcess

end
