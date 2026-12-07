/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Basic
public import BranchProc.Probability.Distributions.Moments.Truncated.SmallCutoff

/-!
# Stable truncated-moment clocks at small cutoffs

## Public declarations

- `BranchProc.ProbabilityTheory.stableScaleTime_tendsto_atTop_zero_right`:
  for locally finite μ with V(r) > 0 for r > 0,
  κ(r) = r²/V(r) tends to infinity as r ↓ 0.
- `BranchProc.ProbabilityTheory.continuousOn_stableScaleTime_pos`: if μ is
  also atomless, κ is continuous on the positive half-line.

The exponent parameter is arbitrary: at positive nonvanishing cutoffs the
powers in x^α / (x^(α-2) V(x)) cancel. These facts explain why tail inversion
cannot be replaced by an infimum over all positive exact roots; compare
B. Mallein, N-Branching random walk with α-stable spine,
arXiv:1503.03762v2, (1.6)–(1.7), p.2.
-/

open _root_.MeasureTheory _root_.Filter _root_.Set
open scoped _root_.Topology
@[expose] public section
namespace BranchProc.ProbabilityTheory

theorem stableScaleTime_tendsto_atTop_zero_right {α : ℝ} {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ]
    (hpos : ∀ r : ℝ, 0 < r → 0 < truncatedSecondMoment μ r) :
    Tendsto (stableScaleTime α μ) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun r : ℝ => truncatedSecondMoment μ r/r^2)
      (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_truncatedSecondMoment_div_sq_zero (μ := μ), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_pos (hpos r hr) (sq_pos_of_pos hr)
  apply (tendsto_inv_nhdsGT_zero.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  change (truncatedSecondMoment μ r / r^2)⁻¹ = _
  rw [inv_div, stableScaleTime_eq_square_div_truncatedSecondMoment hr (hpos r hr)]

theorem continuousOn_stableScaleTime_pos {α : ℝ} {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    (hpos : ∀ r : ℝ, 0 < r → 0 < truncatedSecondMoment μ r) :
    ContinuousOn (stableScaleTime α μ) (Ioi 0) := by
  have hV := (continuousOn_truncatedSecondMoment (μ := μ)).mono Ioi_subset_Ici_self
  apply ((continuous_pow 2).continuousOn.div hV (fun r hr => (hpos r hr).ne')).congr
  intro r hr
  exact stableScaleTime_eq_square_div_truncatedSecondMoment hr (hpos r hr)

end BranchProc.ProbabilityTheory
