/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.Corridor.Basic
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.Core

namespace BranchProc

/-!
# Corridor laws for càdlàg random-walk paths

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.normalizedStepPathLaw_apply_rangeInOpenInterval`:
  the law of the normalized path in \((-a,1-a)\) equals the IID law of the
  strict tube event with width \(a\,a_n\).
- `BranchProc.ProbabilityTheory.RandomWalk.normalizedStepPathLaw_apply_centeredOpenInterval`:
  a centered open corridor of width \(w\) has the strict tube event of width
  \(w a_n\).
- `BranchProc.ProbabilityTheory.RandomWalk.normalizedStepPathLaw_apply_rangeInClosedInterval`:
  the closed-corridor path law equals the IID law of the corresponding weak
  tube event.

This file lifts the deterministic identification of a positive-margin
Skorokhod corridor with a strict finite tube to the canonical IID path law.
-/

open _root_.MeasureTheory

@[expose] public section

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory


theorem normalizedStepPathLaw_apply_rangeInOpenInterval
    (nu : Measure ℝ) [IsProbabilityMeasure nu]
    (scale : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (hscale : 0 < scale n)
    {a : ℝ} (ha : 0 < a) (haOne : a < 1) :
    normalizedStepPathLaw nu scale n
        (Skorokhod.rangeInOpenInterval (-a) (1 - a)) =
      iidSequenceLaw nu
        {increment | InOpenHorizontalTube a (scale n) n increment} := by
  rw [normalizedStepPathLaw, Measure.map_apply]
  · congr 1
    ext increment
    exact normalizedStepCadlagPathIcc_mem_rangeInOpenInterval_iff
      scale hn hscale ha haOne increment
  · exact measurable_normalizedStepCadlagPathIcc scale n
  · exact Skorokhod.measurableSet_rangeInOpenInterval (-a) (1 - a)

/-- The law of an arbitrarily wide centered open Skorokhod corridor is the
law of the corresponding strict horizontal tube. -/
theorem normalizedStepPathLaw_apply_centeredOpenInterval
    (nu : Measure ℝ) [IsProbabilityMeasure nu]
    (scale : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (hscale : 0 < scale n)
    {width : ℝ} (hwidth : 0 < width) :
    normalizedStepPathLaw nu scale n
        (Skorokhod.rangeInOpenInterval (-(width / 2)) (width / 2)) =
      iidSequenceLaw nu
        {increment |
          InOpenHorizontalTube (1 / 2) (width * scale n) n increment} := by
  rw [normalizedStepPathLaw, Measure.map_apply]
  · congr 1
    ext increment
    exact normalizedStepCadlagPathIcc_mem_centeredOpenInterval_iff
      scale hn hscale hwidth increment
  · exact measurable_normalizedStepCadlagPathIcc scale n
  · exact Skorokhod.measurableSet_rangeInOpenInterval
      (-(width / 2)) (width / 2)

theorem normalizedStepPathLaw_apply_rangeInClosedInterval
    (nu : Measure ℝ) [IsProbabilityMeasure nu]
    (scale : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (hscale : 0 < scale n)
    {a : ℝ} (ha : 0 ≤ a) (haOne : a ≤ 1) :
    normalizedStepPathLaw nu scale n
        (Skorokhod.rangeInClosedInterval (-a) (1 - a)) =
      iidSequenceLaw nu
        {increment | InHorizontalTube a (scale n) n increment} := by
  rw [normalizedStepPathLaw, Measure.map_apply]
  · congr 1
    ext increment
    exact normalizedStepCadlagPathIcc_mem_rangeInClosedInterval_iff
      scale hn hscale ha haOne increment
  · exact measurable_normalizedStepCadlagPathIcc scale n
  · exact Skorokhod.measurableSet_rangeInClosedInterval (-a) (1 - a)

end ProbabilityTheory.RandomWalk
