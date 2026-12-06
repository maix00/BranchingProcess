/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.TerminalLeft.Grid
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.TerminalLeft.ContinuousBoundary

namespace BranchProc

/-!
# Closed continuous-boundary constraints on the full random-walk grid

## Public declarations

In `ProbabilityTheory.RandomWalk`:

* `closedGridCorridorEvent` accepts arbitrary deterministic boundary functions and is `f(j/n)≤x+S_j/a_n≤g(j/n)` for all 0≤j≤n.
* `measurableSet_closedGridCorridorEvent` proves its measurability.
* `initial_mem_of_mem_closedGridCorridorEvent` recovers x∈[f(0),g(0)].
* `eventually_closedGrid_subset_enlargedPath` compares every initial y
  within ε of a center x with a strict terminal-left corridor widened by
  2ε on each side. The time threshold is uniform in both x and y.
* `prependHistory_history_mem_div_corridor_iff` identifies the absolute
  position corridor of `prependHistory x (history n (x+y) ·) / scale n` with
  the normalized `closedGridCorridorEvent` at initial point `(x+y)/scale n`.

This is the finite-initial-cover comparison in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Corollary 2.5, p.5. The projection only totalizes n=0. All n+1 grid
positions are retained; no path law, positive scale or moment is required.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk
open _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.Topology

/-- Full closed grid, with normalized initial position x. -/
def closedGridCorridorEvent (lower upper : unitInterval → ℝ)
    (scale : ℕ → ℝ) (n : ℕ) (initial : ℝ) : Set (ℕ → ℝ) :=
  {increment | ∀ j : Fin (n + 1),
    lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)) ≤
      initial + (scale n)⁻¹ * AdditivePath.displacement j increment ∧
    initial + (scale n)⁻¹ * AdditivePath.displacement j increment ≤
      upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))}

theorem measurableSet_closedGridCorridorEvent (lower upper : unitInterval → ℝ)
    (scale : ℕ → ℝ) (n : ℕ) (initial : ℝ) :
    MeasurableSet (closedGridCorridorEvent lower upper scale n initial) := by
  have hp (j : ℕ) : Measurable (fun increment : ℕ → ℝ =>
      initial + (scale n)⁻¹ * AdditivePath.displacement j increment) :=
    measurable_const.add (measurable_const.mul (displacement_measurable j))
  simpa only [closedGridCorridorEvent, Set.ofPred_forall, Set.ofPred_and] using
    MeasurableSet.iInter fun j : Fin (n + 1) =>
      (measurableSet_le measurable_const (hp j)).inter
        (measurableSet_le (hp j) measurable_const)

theorem initial_mem_of_mem_closedGridCorridorEvent
    {lower upper : unitInterval → ℝ} {scale : ℕ → ℝ} {n : ℕ}
    {initial : ℝ} {increment : ℕ → ℝ}
    (h : increment ∈ closedGridCorridorEvent lower upper scale n initial) :
    initial ∈ Set.Icc (lower ⊥) (upper ⊥) := by
  have hz : Set.projIcc 0 1 zero_le_one (0 : ℝ) = (⊥ : unitInterval) := by
    apply Subtype.ext
    norm_num
  change lower ⊥ ≤ initial ∧ initial ≤ upper ⊥
  simpa only [Fin.val_zero, Nat.cast_zero, zero_div, AdditivePath.displacement_zero,
    mul_zero, add_zero, hz] using h (0 : Fin (n + 1))

/-- The continuous enlargement threshold does not depend on the initial point. -/
theorem eventually_closedGrid_subset_enlargedPath
    (lower upper : C(unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) (scale : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ center initial : ℝ, |initial - center| < ε →
      closedGridCorridorEvent lower upper scale n initial ⊆
        {increment : ℕ → ℝ |
          terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈
            relativeContinuousBoundaryCorridorSet
              (lower - ContinuousMap.const unitInterval (center + 2 * ε))
              (upper - ContinuousMap.const unitInterval (center - 2 * ε))} := by
  have hucL := CompactSpace.uniformContinuous_of_continuous lower.continuous
  have hucU := CompactSpace.uniformContinuous_of_continuous upper.continuous
  obtain ⟨δL, hδL, hL⟩ := (Metric.uniformContinuous_iff.mp hucL) ε hε
  obtain ⟨δU, hδU, hU⟩ := (Metric.uniformContinuous_iff.mp hucU) ε hε
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hinv.eventually (gt_mem_nhds (lt_min hδL hδU))] with n hn hsmall
  intro center initial hdist increment hgrid
  refine ⟨Skorokhod.terminalLeftPath_mem_space (normalizedStepCadlagPathIcc scale n increment), ?_, ?_⟩
  · rw [terminalLeftNormalizedStepCadlagPathIcc_apply_of_ne_top scale n increment
      (by norm_num : (⊥ : unitInterval) ≠ ⊤)]
    simp [normalizedStepPath]
  · intro t
    obtain ⟨k, hk, hval⟩ := terminalLeftNormalizedStepCadlagPathIcc_exists_nearby_grid
      scale hn increment t
    let u := Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)
    have hu : (u : ℝ) = (k : ℝ) / n := by
      dsimp only [u]
      rw [Set.projIcc_of_mem zero_le_one
        (show (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 from
          ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast k.is_le)⟩)]
    have htu : dist t u ≤ 1 / (n : ℝ) := by
      simpa only [Subtype.dist_eq, Real.dist_eq, hu] using hk
    have hl := hL (lt_of_le_of_lt htu (hsmall.trans_le (min_le_left _ _)))
    have hg := hU (lt_of_le_of_lt htu (hsmall.trans_le (min_le_right _ _)))
    have hb := hgrid k
    change lower u ≤ _ ∧ _ ≤ upper u at hb
    rw [hval]
    rw [Real.dist_eq] at hl hg
    change lower t - (center + 2 * ε) < _ ∧ _ < upper t - (center - 2 * ε)
    constructor <;> linarith [(abs_lt.mp hl).1, (abs_lt.mp hl).2,
      (abs_lt.mp hg).1, (abs_lt.mp hg).2, (abs_lt.mp hdist).1, (abs_lt.mp hdist).2,
      hb.1, hb.2]

/-- The closed-grid corridor on the increments is the absolute position
corridor divided by the scale: prepending the parent position `x` to the child
history starting at `x + y` and dividing every later coordinate by `scale n`
is exactly the closed-grid corridor with initial point `(x + y) / scale n`.
This identifies the continuation corridor used by the marked MRCA estimate
with the normalized closed-grid event of the stable-domain upper bound. -/
theorem prependHistory_history_mem_div_corridor_iff
    (lower upper : unitInterval → ℝ) (scale : ℕ → ℝ) (n : ℕ)
    (initialWindow : Set ℝ) (x y : ℝ) (increment : ℕ → ℝ) :
    prependHistory x (history n (x + y) increment) ∈
        {p : Fin (n + 2) → ℝ |
          p ⟨0, by omega⟩ ∈ initialWindow ∧
            ∀ k : Fin (n + 1),
              p k.succ / scale n ∈
                Set.Icc (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))
                  (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)))} ↔
      x ∈ initialWindow ∧
        increment ∈ closedGridCorridorEvent lower upper scale n ((x + y) / scale n) := by
  have hcoord (k : Fin (n + 1)) :
      prependHistory x (history n (x + y) increment) k.succ =
        (x + y) + AdditivePath.displacement k.val increment := by
    rw [prependHistory_succ, history_apply]
  have heq (k : Fin (n + 1)) :
      ((x + y) + AdditivePath.displacement k.val increment) / scale n =
        (x + y) / scale n + (scale n)⁻¹ * AdditivePath.displacement k.val increment := by
    rw [add_div, div_eq_inv_mul (AdditivePath.displacement k.val increment) (scale n)]
  constructor
  · rintro ⟨h0, htail⟩
    refine ⟨h0, ?_⟩
    intro k
    have h := htail k
    rw [hcoord k, heq k] at h
    exact h
  · rintro ⟨h0, hgrid⟩
    refine ⟨h0, ?_⟩
    intro k
    have h := hgrid k
    rw [hcoord k, heq k]
    exact h

end ProbabilityTheory.RandomWalk
end
