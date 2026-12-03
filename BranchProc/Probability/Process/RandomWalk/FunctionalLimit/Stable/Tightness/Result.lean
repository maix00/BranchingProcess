/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Measure.CadlagPath.Tightness
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Tightness.Partitions
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Tightness.Range
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.Tightness

namespace BranchProc

/-!
# Stable random-walk path tightness

The stable excursion-partition probability bounds and compact-range bounds
combine through the general Skorokhod criterion to prove J1 tightness.
## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.isTightMeasureSet_range_normalizedStepPathLaw_of_boundedTruncationBias`:
  finite eventual truncation-bias bounds combine the existing compact-range
  and oscillation-partition tools. The three centering regimes below are
  derived from this common criterion.

For $\mu_n=\texttt{normalizedStepPathLaw}(\nu,\texttt{normalization},n)$, each public theorem
asserts
\[
  \operatorname{IsTightMeasureSet}\bigl(\{\mu_n:n\in\mathbb N\}\bigr).
\]
`isTightMeasureSet_range_normalizedStepPathLaw_of_index_lt_one` proves this
for $0<\alpha<1$ under the uncentered convention;
`isTightMeasureSet_range_normalizedStepPathLaw_of_index_one` proves it at
$\alpha=1$ under `IsMogulskiiIndexOneCentered`; and
`isTightMeasureSet_range_normalizedStepPathLaw_of_index_gt_one` proves it for
$1<\alpha<2$ when the increments are integrable and have mean zero.

-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.ProbabilityTheory

/-- Stable tail and variance profiles together with finite truncation-bias
bounds give J1 tightness. The bias bounds may be nonzero and need no
specified numerical value or sine-centering representation. -/
theorem isTightMeasureSet_range_normalizedStepPathLaw_of_boundedTruncationBias
    {α : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (hnorm : IsStableNorming α ν normalization)
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x | u < |x|}) (-α))
    (hbias : ∀ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * |truncatedIncrementMean ν (r * normalization n)| / normalization n ≤ C) :
    IsTightMeasureSet (Set.range (fun n => normalizedStepPathLaw ν normalization n)) := by
  classical
  let bound (r : ℝ) := if hr : 0 < r then Classical.choose (hbias r hr) else 0
  have hbound (r : ℝ) (hr : 0 < r) : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * |truncatedIncrementMean ν (r * normalization n)| /
        normalization n ≤ bound r := by
    simpa [bound, hr] using (Classical.choose_spec (hbias r hr)).2
  have hnonneg (r : ℝ) (hr : 0 < r) : 0 ≤ bound r := by
    simpa [bound, hr] using (Classical.choose_spec (hbias r hr)).1
  apply MeasureTheory.isTightMeasureSet_range_of_eventually_compactRange_and_oscillationPartitions
  · intro n
    exact RandomWalk.isTightMeasureSet_singleton_normalizedStepPathLaw ν normalization n
  · intro η hη
    apply MeasureTheory.exists_eventually_compactRange_bound_of_real_error
    · intro ε hε
      apply exists_eventually_compactRange_bound_of_stableNorming hnorm hα₀ hα₂ htail hε bound
      intro r threshold hr hsmall
      exact (hbound r hr).mono fun n hn => hn.trans hsmall.le
    · exact hη
  · intro η hη
    let η' := min η (1 / 2 : ℝ≥0∞)
    have hη' : 0 < η' := lt_min hη (by norm_num)
    have hη'one : η' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hprovider {threshold δ : ℝ} {length : ℕ → ℕ}
        (hthreshold : 0 < threshold) (hδ : 0 < δ)
        (hsmall : δ * bound 1 < threshold / 2)
        (hlength : ∀ᶠ n : ℕ in atTop, (length n : ℝ) / n ≤ δ) :
        ∀ᶠ n : ℕ in atTop,
          (length n : ℝ) * |truncatedIncrementMean ν (1 * normalization n)| /
            normalization n ≤ threshold / 2 := by
      filter_upwards [hbound 1 zero_lt_one, hlength, eventually_gt_atTop (0 : ℕ),
        hnorm.2.1.eventually (eventually_gt_atTop 0)] with n hb hl hn hB
      have hnormNonneg : 0 ≤ (n : ℝ) *
          |truncatedIncrementMean ν (1 * normalization n)| / normalization n := by positivity
      have hprod := mul_le_mul hl hb hnormNonneg hδ.le
      have heq : ((length n : ℝ) / n) * ((n : ℝ) *
          |truncatedIncrementMean ν (1 * normalization n)| / normalization n) =
          (length n : ℝ) * |truncatedIncrementMean ν (1 * normalization n)| /
            normalization n := by field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
      rw [heq] at hprod
      exact hprod.trans hsmall.le
    obtain ⟨gap, tolerance, hgap, htolerance, htendsto, hmass⟩ :=
      exists_eventually_oscillationPartitions_bound_of_stableNorming
        hnorm hα₀ hα₂ htail zero_lt_one (bound 1) (hnonneg 1 zero_lt_one)
        hprovider hη' hη'one
    refine ⟨gap, tolerance, hgap, htolerance, htendsto, ?_⟩
    filter_upwards [hmass] with n hn
    exact hn.trans (min_le_left _ _)

/-- The stable random-walk path laws are J1-tight below index one under the
uncentered stable-domain convention. -/
theorem isTightMeasureSet_range_normalizedStepPathLaw_of_index_lt_one
    {α : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (hnorm : IsStableNorming α ν normalization)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-α)) :
    IsTightMeasureSet (Set.range
      (fun n => normalizedStepPathLaw ν normalization n)) := by
  apply isTightMeasureSet_range_normalizedStepPathLaw_of_boundedTruncationBias
    hnorm hα₀ (by linarith) htail
  intro r hr
  let C := max (truncationBiasConstant α r) 0 + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_right (truncationBiasConstant α r) 0]
  refine ⟨C, hC.le, ?_⟩
  have hratio : ∀ᶠ n : ℕ in atTop, (n : ℝ) / n ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [hn.ne']
  have h := eventually_truncatedIncrementBias_le_of_stableNorming_of_index_lt_one
    (thresholdMultiplier := 2 * C) hnorm hα₀ hα₁ htail hr zero_lt_one
    (by dsimp [C]; linarith [le_max_left (truncationBiasConstant α r) 0]) hratio
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h

/-- The stable random-walk path laws are J1-tight at index one under the
sine-centering convention. -/
theorem isTightMeasureSet_range_normalizedStepPathLaw_of_index_one
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (hnorm : IsStableNorming 1 ν normalization)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-1))
    (hcenter : IsMogulskiiIndexOneCentered ν normalization) :
    IsTightMeasureSet (Set.range
      (fun n => normalizedStepPathLaw ν normalization n)) := by
  apply isTightMeasureSet_range_normalizedStepPathLaw_of_boundedTruncationBias
    hnorm (by norm_num) (by norm_num) htail
  intro r hr
  refine ⟨indexOneTruncationBiasConstant r, ?_, ?_⟩
  · dsimp [indexOneTruncationBiasConstant]
    positivity
  · exact IsStableNorming.eventually_nat_mul_abs_truncatedIncrementMean_div_le_of_index_one
      hnorm htail hr hcenter

/-- The stable random-walk path laws are J1-tight above index one under
integrable centered increments. -/
theorem isTightMeasureSet_range_normalizedStepPathLaw_of_index_gt_one
    {α : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (hnorm : IsStableNorming α ν normalization)
    (hα₀ : 0 < α) (hα₁ : 1 < α) (hα₂ : α < 2)
    (htail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ν.real {x : ℝ | u < |x|}) (-α))
    (hint : Integrable (fun x : ℝ => x) ν)
    (hcenter : (∫ x : ℝ, x ∂ν) = 0) :
    IsTightMeasureSet (Set.range
      (fun n => normalizedStepPathLaw ν normalization n)) := by
  apply isTightMeasureSet_range_normalizedStepPathLaw_of_boundedTruncationBias
    hnorm hα₀ hα₂ htail
  intro r hr
  let C := max (discardedTailBiasConstant α r) 0 + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_right (discardedTailBiasConstant α r) 0]
  refine ⟨C, hC.le, ?_⟩
  have hratio : ∀ᶠ n : ℕ in atTop, (n : ℝ) / n ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [hn.ne']
  have h := eventually_truncatedIncrementBias_le_of_stableNorming_of_index_gt_one
    (thresholdMultiplier := 2 * C) hnorm hα₀ hα₁ hα₂ htail hr hint hcenter zero_lt_one
    (by dsimp [C]; linarith [le_max_left (discardedTailBiasConstant α r) 0]) hratio
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h

end ProbabilityTheory.RandomWalk.FunctionalLimit.Stable

end
