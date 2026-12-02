/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Topology.Cadlag.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Vanishing spatial scales on bounded observation times

## Public declarations

- `ProbabilityTheory.Process.Path.Cadlag.ae_tendsto_smul_eval_of_bounded_times`:
  if the paths of `X` are almost surely càdlàg, `aᵢ → 0`, and the deterministic
  times `tᵢ` eventually lie in `[0,T]`, then `aᵢ • X(tᵢ) → 0` almost surely.
  The state space is a real normed space. No independence, moments,
  measurability of the supremum, or finiteness of the ambient measure is needed.

The proof uses Mathlib's bounded-image theorem for càdlàg paths on compact sets.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology NNReal

namespace ProbabilityTheory.Process.Path.Cadlag

/-- A vanishing deterministic spatial factor annihilates observations at any
bounded deterministic times on an almost surely càdlàg process. -/
theorem ae_tendsto_smul_eval_of_bounded_times
    {ι Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {X : ℝ≥0 → Ω → E} {l : Filter ι}
    (hX : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    {times : ι → ℝ≥0} {T : ℝ≥0} (htimes : ∀ᶠ i in l, times i ≤ T)
    {factors : ι → ℝ} (hfactors : Tendsto factors l (nhds 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun i => factors i • X (times i) ω) l (nhds 0) := by
  filter_upwards [hX] with ω hω
  have hb := isBounded_image_of_isCadlag_of_isCompact hω
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) T))
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 hb
  apply squeeze_zero_norm' (Eventually.mono htimes fun i hi => ?_)
    (by simpa using hfactors.norm.mul_const (max C 0))
  have hbound : ‖X (times i) ω‖ ≤ C := by
    have hmem := hC ⟨times i, ⟨bot_le, hi⟩, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hmem
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hbound.trans (le_max_left _ _)) (abs_nonneg _)

end ProbabilityTheory.Process.Path.Cadlag

end
