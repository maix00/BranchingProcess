/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.IndepIncrements.Maximal.Countable
public import BranchProc.Topology.Order.RightContinuous
public import BranchProc.Probability.Process.IndepIncrements.TimeChange
public import BranchProc.Topology.Order.UnitInterval.Time

namespace BranchProc

/-!
# Continuous-time Ottaviani inequality

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_rightContinuousMaximum_mul_le`:
  on a separable, first-countable densely ordered time interval with endpoints,
  `q P(∃t, a+b<‖X(t)−X(⊥)‖) ≤ P(a<‖X(⊤)−X(⊥)‖)` whenever
  `q ≤ P(‖X(⊤)−X(t)‖≤b)` for every `t`.
  Coordinates are almost everywhere measurable and paths are almost surely
  right-continuous. No moment, stationarity, zero-start or strong Markov assumption is used.
- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalMaximum_mul_le`:
  the same bound on every physical time interval `[start,start+length]` in
  `ℝ≥0`, including zero length, with increments relative to `X(start)`.

The state space is a normed additive commutative group with measurable
subtraction and measurable open sets; no vector-space, completeness or
state-space separability assumption is required.

The countable-observation inequality extends to all times using the existing
closed-range extension theorem for right-continuous functions. The terminal time is explicitly
included in the dense observation set, so a jump at that endpoint is retained.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.MeasureTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- Ottaviani's inequality for the maximum over every time of a right-continuous path,
including the terminal endpoint. -/
theorem measure_rightContinuousMaximum_mul_le
    {Time Ω E : Type*} [LinearOrder Time] [TopologicalSpace Time]
    [OrderTopology Time] [OrderBot Time] [OrderTop Time]
    [DenselyOrdered Time] [FirstCountableTopology Time] [TopologicalSpace.SeparableSpace Time]
    [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSub₂ E]
    {P : Measure Ω} {X : Time → Ω → E} (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    {a b : ℝ} {q : ℝ≥0∞}
    (hgood : ∀ t, q ≤ P {ω | ‖X ⊤ ω - X t ω‖ ≤ b}) :
    q * P {ω | ∃ t, a + b < ‖X t ω - X ⊥ ω‖} ≤
      P {ω | a < ‖X ⊤ ω - X ⊥ ω‖} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Time
  let s := insert ⊤ D
  have hsd : Dense s := hDd.mono (subset_insert _ _)
  have heq : {ω | ∃ t ∈ s, a + b < ‖X t ω - X ⊥ ω‖} =ᵐ[P]
      {ω | ∃ t, a + b < ‖X t ω - X ⊥ ω‖} := by
    filter_upwards [hright] with ω hω
    constructor
    · rintro ⟨t, _, ht⟩
      exact ⟨t, ht⟩
    · intro ht
      by_contra hn
      have hpath := hω.continuous_comp (g := fun x : E => x - X ⊥ ω) (by fun_prop)
      have hrange := BranchProc.IsRightContinuous.range_subset_of_dense (hpath := hpath) hsd (mem_insert _ _)
        (Metric.isClosed_closedBall (x := (0 : E)) (ε := a + b))
        (by intro t ht; simpa [Metric.mem_closedBall, dist_zero_right, not_lt] using
              (show ¬ a + b < ‖X t ω - X ⊥ ω‖ from fun hv => hn ⟨t, ht, hv⟩))
      obtain ⟨t, ht⟩ := ht
      have hle := hrange (mem_range_self t)
      have : ‖X t ω - X ⊥ ω‖ ≤ a + b := by
        simpa [Metric.mem_closedBall, dist_zero_right, Function.comp_def] using hle
      exact (not_lt_of_ge this) ht
  rw [← measure_congr heq]
  exact BranchProc.ProbabilityTheory.HasIndepIncrements.measure_countableMaximum_mul_le (h := h) hmeas ⊥ ⊤ s (hDc.insert ⊤)
    (fun _ _ => ⟨bot_le, le_top⟩) (fun t _ => hgood t)

/-- The maximum over a translated, bounded nonnegative time interval satisfies
Ottaviani's inequality, without any moment or stationary-increment assumption. -/
theorem measure_intervalMaximum_mul_le
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSub₂ E] {P : Measure Ω}
    {X : ℝ≥0 → Ω → E} (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (start length : ℝ≥0) {a b : ℝ} {q : ℝ≥0∞}
    (hgood : ∀ t ∈ Icc start (start + length),
      q ≤ P {ω | ‖X (start + length) ω - X t ω‖ ≤ b}) :
    q * P {ω | ∃ t ∈ Icc start (start + length), a + b < ‖X t ω - X start ω‖} ≤
      P {ω | a < ‖X (start + length) ω - X start ω‖} := by
  let clock (u : unitInterval) := start + length * unitInterval.toNNReal u
  have hmono : Monotone clock := by
    intro u v huv
    have huv' : unitInterval.toNNReal u ≤ unitInterval.toNNReal v := huv
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left huv' (bot_le : 0 ≤ length))
  have hcont : Continuous clock := by
    exact continuous_const.add (continuous_const.mul unitInterval.toNNReal_continuous)
  have hbot : clock ⊥ = start := by
    change start + length * 0 = start
    simp
  have htop : clock ⊤ = start + length := by
    change start + length * 1 = start + length
    simp
  have hmem (u : unitInterval) : clock u ∈ Icc start (start + length) := by
    constructor
    · simpa only [hbot] using hmono (bot_le : (⊥ : unitInterval) ≤ u)
    · simpa only [htop] using hmono (le_top : u ≤ (⊤ : unitInterval))
  have hsurj : ∀ t ∈ Icc start (start + length), ∃ u, clock u = t := by
    intro t ht
    by_cases hl : length = 0
    · refine ⟨⊥, ?_⟩
      rw [hbot]
      exact le_antisymm ht.1 (by simpa [hl] using ht.2)
    · exact unitInterval.exists_add_mul_eq start length t (pos_iff_ne_zero.mpr hl) ht.1 ht.2
  have hc : ∀ᵐ ω ∂P, IsRightContinuous (fun u : unitInterval => X (clock u) ω) := by
    filter_upwards [hright] with ω hω
    exact BranchProc.IsRightContinuous.comp_monotone_continuous (hf := hω) hmono hcont
  have hbound := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_rightContinuousMaximum_mul_le (h := (BranchProc.ProbabilityTheory.HasIndepIncrements.comp_time (hX := h) clock hmono))
    (fun u => hmeas (clock u)) hc (a := a) (b := b) (q := q)
    (fun u => by simpa only [htop] using hgood (clock u) (hmem u))
  have hevent : {ω | ∃ u, a + b < ‖X (clock u) ω - X start ω‖} =
      {ω | ∃ t ∈ Icc start (start + length), a + b < ‖X t ω - X start ω‖} := by
    ext ω
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨clock u, hmem u, hu⟩
    · rintro ⟨t, ht, hv⟩
      obtain ⟨u, rfl⟩ := hsurj t ht
      exact ⟨u, hv⟩
  simpa only [hbot, htop, hevent] using hbound

end ProbabilityTheory.HasIndepIncrements

end
