/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Cadlag.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Instances.NNReal.Lemmas

namespace BranchProc

/-!
# Vanishing spatial scales on bounded observation times

## Public declarations

- `BranchProc.ProbabilityTheory.Process.Path.Cadlag.ae_tendsto_smul_eval_of_bounded_random_times`:
  if the paths of `X` are almost surely càdlàg, `aᵢ → 0`, and observation
  times `tᵢ(ω)` eventually lie in `[0,T(ω)]` almost surely for some finite
  path-dependent bound, then `aᵢ • X(tᵢ(ω),ω) → 0` almost surely. Neither
  stopping-time nor measurability assumptions on the times are needed.
- `BranchProc.ProbabilityTheory.Process.Path.Cadlag.ae_tendsto_smul_eval_of_bounded_times`:
  if the paths of `X` are almost surely càdlàg, `aᵢ → 0`, and the deterministic
  times `tᵢ` eventually lie in `[0,T]`, then `aᵢ • X(tᵢ) → 0` almost surely.
  The state space is a real normed space. No independence, moments,
  measurability of the supremum, or finiteness of the ambient measure is needed.

The proof uses Mathlib's bounded-image theorem for càdlàg paths on compact sets.
-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology _root_.NNReal

namespace ProbabilityTheory.Process.Path.Cadlag

/-- A vanishing deterministic factor annihilates observations at pathwise
eventually bounded random times. This is a pathwise assertion, without any
stopping-time or observation-measurability requirement. -/
theorem ae_tendsto_smul_eval_of_bounded_random_times
    {ι Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {X : ℝ≥0 → Ω → E} {l : Filter ι}
    (hX : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    {times : ι → Ω → ℝ≥0}
    (htimes : ∀ᵐ ω ∂P, ∃ T : ℝ≥0, ∀ᶠ i in l, times i ω ≤ T)
    {factors : ι → ℝ} (hfactors : Tendsto factors l (nhds 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun i => factors i • X (times i ω) ω) l (nhds 0) := by
  filter_upwards [hX, htimes] with ω hω ht
  obtain ⟨T, ht⟩ := ht
  have hb := isBounded_image_of_isCadlag_of_isCompact hω
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) T))
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 hb
  apply squeeze_zero_norm' (Eventually.mono ht fun i hi => ?_)
    (by simpa using hfactors.norm.mul_const (max C 0))
  have hbound : ‖X (times i ω) ω‖ ≤ C := by
    have hmem := hC ⟨times i ω, ⟨bot_le, hi⟩, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hmem
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hbound.trans (le_max_left _ _)) (abs_nonneg _)

/-- The deterministic-time specialization of pathwise bounded observation
scaling. -/
theorem ae_tendsto_smul_eval_of_bounded_times
    {ι Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {X : ℝ≥0 → Ω → E} {l : Filter ι}
    (hX : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    {times : ι → ℝ≥0} {T : ℝ≥0} (htimes : ∀ᶠ i in l, times i ≤ T)
    {factors : ι → ℝ} (hfactors : Tendsto factors l (nhds 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun i => factors i • X (times i) ω) l (nhds 0) :=
  ae_tendsto_smul_eval_of_bounded_random_times hX
    (Eventually.of_forall fun _ => ⟨T, htimes⟩) hfactors

end ProbabilityTheory.Process.Path.Cadlag

end
