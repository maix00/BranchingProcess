/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Truncation.Maximal.SecondMoment

namespace BranchProc

/-!
# Truncation bias and concentration of sums

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.measure_abs_sum_le_of_large_truncated_mean`:
  if n|m_R|>a+d, then
  P(|S_n|≤a) ≤ nν(|X|>R)+nM₂(R)/d², for n>0 and d>0.

The original sum equals the truncated sum when no increment is discarded.
A large deterministic truncated mean therefore forces either a discarded
increment or a large centered-truncated sum. The latter is controlled by
the existing second-moment inequality; the original law needs no moment.
This is the finite-cutoff step used to derive truncation-bias control from
scalar weak convergence in the stable functional-limit theorem, as used in
B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Theorem 2.4, p. 5. It is not an added centering premise.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory _root_.MeasureTheory
open scoped _root_.ENNReal

/-- A sum cannot concentrate near zero when its truncated mean is too far
away, except through discarded increments or centered truncated fluctuations. -/
theorem measure_abs_sum_le_of_large_truncated_mean
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    {radius sumBound threshold : ℝ} (hthreshold : 0 < threshold)
    (hmean : sumBound + threshold < (n : ℝ) * |truncatedIncrementMean ν radius|) :
    iidSequenceLaw ν {path | |AdditivePath.blockSum 0 n path| ≤ sumBound} ≤
      (n : ℝ≥0∞) * ν {x | radius < |x|} +
        ENNReal.ofReal ((n : ℝ) * truncatedSecondMoment ν radius / threshold ^ 2) := by
  classical
  let discarded : Set (ℕ → ℝ) := {path | ∃ i ∈ Finset.range n, radius < |path i|}
  let fluctuation : Set (ℕ → ℝ) := {path |
    ∃ j < 1, ∃ k ∈ Finset.range (n - 1 + 1),
      threshold ≤ |AdditivePath.blockSum (j * (n - 1)) (k + 1)
        (fun i => centeredTruncatedIncrement ν radius (path i))|}
  have hsubset : {path : ℕ → ℝ | |AdditivePath.blockSum 0 n path| ≤ sumBound} ⊆
      discarded ∪ fluctuation := by
    intro path hp
    change |AdditivePath.blockSum 0 n path| ≤ sumBound at hp
    by_cases hbad : path ∈ discarded
    · exact Or.inl hbad
    right
    have heq : AdditivePath.blockSum 0 n
        (fun i => centeredTruncatedIncrement ν radius (path i)) =
          AdditivePath.blockSum 0 n path - (n : ℝ) * truncatedIncrementMean ν radius := by
      rw [← nsmul_eq_mul, ← AdditivePath.blockSum_sub_const]
      apply Finset.sum_congr rfl
      intro i hi
      have hsmall : |path i| ≤ radius := by
        by_contra h
        apply hbad
        exact ⟨i, Finset.mem_range.mpr (by simpa only [zero_add] using (Finset.mem_Ico.mp hi).2), lt_of_not_ge h⟩
      simp only [centeredTruncatedIncrement, truncatedIncrement_of_abs_le hsmall]
    have htriangle : (n : ℝ) * |truncatedIncrementMean ν radius| ≤
        |AdditivePath.blockSum 0 n path| +
          |AdditivePath.blockSum 0 n
            (fun i => centeredTruncatedIncrement ν radius (path i))| := by
      rw [heq]
      calc
        (n : ℝ) * |truncatedIncrementMean ν radius| =
            |(n : ℝ) * truncatedIncrementMean ν radius| := by
              rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
        _ = |AdditivePath.blockSum 0 n path -
            (AdditivePath.blockSum 0 n path - (n : ℝ) * truncatedIncrementMean ν radius)| := by
              congr 1; ring
        _ ≤ _ := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            abs_sub_le (AdditivePath.blockSum 0 n path) (0 : ℝ)
              (AdditivePath.blockSum 0 n path - (n : ℝ) * truncatedIncrementMean ν radius)
    refine ⟨0, by omega, n - 1, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [zero_mul, Nat.sub_add_cancel hn]
    change threshold ≤ |AdditivePath.blockSum 0 n
      (fun i => centeredTruncatedIncrement ν radius (path i))|
    linarith
  have htail := iidSequenceLaw_measure_exists_mem_le ν {x | radius < |x|}
    (measurableSet_lt measurable_const continuous_abs.measurable) n
  have hcenter := measure_exists_block_exists_abs_map_centeredTruncated_ge_le_second
    (radius := radius) ν 1 (n - 1) hthreshold
  have hcenter' : iidSequenceLaw ν fluctuation ≤
      ENNReal.ofReal ((n : ℝ) * truncatedSecondMoment ν radius / threshold ^ 2) := by
    simpa only [fluctuation, Nat.cast_one, one_mul, truncatedCenteredSecondBound, Nat.sub_add_cancel hn] using hcenter
  exact (measure_mono hsubset).trans ((measure_union_le _ _).trans (add_le_add htail hcenter'))

end ProbabilityTheory.RandomWalk
end
