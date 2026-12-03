/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Truncation.Maximal.SecondMoment

open BranchProc

@[expose] public section

/-!
# Infinite-variance truncation estimate API checks

These checks ensure the second-moment truncation estimate requires no global
second moment of the original increment law and introduces no project axioms.
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk

example (ν : Measure ℝ) [IsProbabilityMeasure ν] (radius : ℝ) :
    (∫ x, truncatedIncrement radius x ^ 2 ∂ν) =
      truncatedSecondMoment ν radius :=
  integral_truncatedIncrement_sq_eq_truncatedSecondMoment ν radius

example (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {radius threshold : ℝ} (blocks length : ℕ)
    (hgap : ((length + 1 : ℕ) : ℝ) *
      |truncatedIncrementMean ν radius| < threshold) :
    (iidSequenceLaw ν) {path |
      ∃ j < blocks, ∃ k ∈ Finset.range (length + 1),
        threshold ≤ |AdditivePath.blockSum (j * length) (k + 1) path|} ≤
      ((blocks * length + 1 : ℕ) * ν {x | radius < |x|}) +
        (blocks : ℕ) * truncatedCenteredSecondBound ν radius length
          (threshold - ((length + 1 : ℕ) : ℝ) *
            |truncatedIncrementMean ν radius|) :=
  measure_exists_block_exists_abs_ge_le_of_truncation_second_bounded
    ν blocks length hgap

example (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {center radius threshold : ℝ} (blocks length : ℕ)
    (hgap : ((length + 1 : ℕ) : ℝ) *
      |truncatedIncrementMean (ν.map (fun x : ℝ => x - center)) radius| < threshold) :
    (iidSequenceLaw ν) {path |
      ∃ j < blocks, ∃ k ∈ Finset.range (length + 1),
        threshold ≤ |AdditivePath.blockSum (j * length) (k + 1)
          (fun i => path i - center)|} ≤
      ((blocks * length + 1 : ℕ) * ν {x | radius < |x - center|}) +
        (blocks : ℕ) * truncatedCenteredSecondBound
          (ν.map (fun x : ℝ => x - center)) radius length
          (threshold - ((length + 1 : ℕ) : ℝ) *
            |truncatedIncrementMean (ν.map (fun x : ℝ => x - center)) radius|) :=
  measure_exists_block_exists_abs_ge_le_of_shiftedTruncation_second_bounded
    ν blocks length hgap

#print axioms BranchProc.ProbabilityTheory.RandomWalk.integral_truncatedIncrement_sq_eq_truncatedSecondMoment
#print axioms BranchProc.ProbabilityTheory.RandomWalk.maximal_ineq_sq_blockSum_centeredTruncated_bounded
#print axioms BranchProc.ProbabilityTheory.RandomWalk.measure_exists_block_exists_abs_ge_le_of_truncation_second_bounded
#print axioms BranchProc.ProbabilityTheory.RandomWalk.measure_exists_block_exists_abs_ge_le_of_shiftedTruncation_second_bounded
