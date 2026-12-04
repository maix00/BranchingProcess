/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.Partition
public import BranchProc.Probability.Process.RandomWalk.Path.Window.ContinuousBoundary
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.TerminalLeft.ContinuousBoundary

namespace BranchProc

/-!
# The full discrete grid and continuous marked corridors

## Public declarations

In `ProbabilityTheory.RandomWalk.SmallDeviation.Marked`:

* `continuousCorridorEvent` is the actual full-grid event
  `f(j/n) ≤ x + S_j/a_n ≤ g(j/n)` for `0≤j≤n`, with every original
  joint mark at most the same threshold.
* `measurableSet_continuousCorridorEvent` proves its measurability.
* `movingCorridorEndpointEvent_subset_continuousCorridorEvent` adds the
  initial grid point and identifies the positive-scale physical positions.
* `measure_continuousCorridorEvent_le_closedGrid` discards marks using the original marginal.
* `eventually_measure_continuousCorridorEvent_le_enlargedPath` discards the
  marks and compares this event with the terminal-left path in the strict
  continuous corridor enlarged by any fixed ε>0. The displacement law is
  the original marginal, without displacement/mark independence or moments.

The projection onto [0,1] only totalizes the grid at n=0; for positive n
and j≤n it is exactly j/n. This is the full-grid/continuous-path upper
comparison used in B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 2.6, pp.6–7, with the unmarked estimate of Theorem 2.3.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.Topology _root_.Classical

/-- The source full grid, including the initial position and all n joint marks. -/
def continuousCorridorEvent (lower upper : C(unitInterval, ℝ))
    (scale threshold : ℕ → ℝ) (n : ℕ) (initial : ℝ) : Set (ℕ → ℝ × ℝ) :=
  {ω | (fun k => (ω k).1) ∈ closedGridCorridorEvent lower upper scale n initial ∧
    ∀ j : Fin n, (ω j).2 ≤ threshold n}

theorem measurableSet_continuousCorridorEvent (lower upper : C(unitInterval, ℝ))
    (scale threshold : ℕ → ℝ) (n : ℕ) (initial : ℝ) :
    MeasurableSet (continuousCorridorEvent lower upper scale threshold n initial) := by
  have hgrid := (measurableSet_closedGridCorridorEvent lower upper scale n initial).preimage
    (show Measurable (fun ω : ℕ → ℝ × ℝ => fun k => (ω k).1) from
      measurable_pi_iff.mpr fun k => measurable_fst.comp (measurable_pi_apply k))
  have hm : MeasurableSet {ω : ℕ → ℝ × ℝ | ∀ j : Fin n, (ω j).2 ≤ threshold n} := by
    simpa only [Set.ofPred_forall, Set.ofPred_and, Function.comp_apply] using MeasurableSet.iInter fun j : Fin n =>
      measurableSet_le (measurable_snd.comp (measurable_pi_apply (j : ℕ))) measurable_const
  exact hgrid.inter hm

/-- The actual clocked event gives the full normalized grid when the
initial point belongs to its initial section; the terminal set can be arbitrary. -/
theorem movingCorridorEndpointEvent_subset_continuousCorridorEvent
    (lower upper : C(unitInterval, ℝ)) (scale threshold : ℕ → ℝ) (n : ℕ)
    (initial : ℝ) (target : Set ℝ) (hs : 0 < scale n)
    (hi : lower ⊥ ≤ initial ∧ initial ≤ upper ⊥) :
    movingCorridorEndpointEvent
      (fun k => Set.Icc
        (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)) * scale n)
        (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)) * scale n))
      0 (threshold n) 0 n (initial * scale n) target ⊆
      continuousCorridorEvent lower upper scale threshold n initial := by
  intro ω hω
  refine ⟨?_, fun j => hω.1.2 j j.isLt⟩
  intro k
  by_cases hk : k.val = 0
  · have hz : Set.projIcc 0 1 zero_le_one (0 : ℝ) = (⊥ : unitInterval) := by
      apply Subtype.ext
      norm_num
    simpa only [hk, Nat.cast_zero, zero_div, AdditivePath.displacement_zero,
      mul_zero, add_zero, hz] using hi
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk
    have hk1 : k.val - 1 + 1 = k.val := Nat.sub_add_cancel hkpos
    have h := hω.1.1 (k.val - 1) (by omega)
    simp only [zero_add, hk1, sub_zero] at h
    have heq : initial + (scale n)⁻¹ * AdditivePath.displacement k (fun j => (ω j).1) =
        (initial * scale n + AdditivePath.displacement k (fun j => (ω j).1)) / scale n := by
      field_simp
    rw [heq]
    exact ⟨(le_div_iff₀ hs).2 h.1, (div_le_iff₀ hs).2 h.2⟩

/-- Discarding marks preserves the original displacement marginal, including all grid points. -/
theorem measure_continuousCorridorEvent_le_closedGrid
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (lower upper : C(unitInterval, ℝ)) (scale threshold : ℕ → ℝ) (n : ℕ) (initial : ℝ) :
    iidSequenceLaw ν (continuousCorridorEvent lower upper scale threshold n initial) ≤
      iidSequenceLaw (ν.map Prod.fst) (closedGridCorridorEvent lower upper scale n initial) := by
  rw [← iidSequenceLaw_map_coordinatewise ν Prod.fst measurable_fst,
    Measure.map_apply (show Measurable (fun ω : ℕ → ℝ × ℝ => fun k => (ω k).1) from
      measurable_pi_iff.mpr fun k => measurable_fst.comp (measurable_pi_apply k))
      (measurableSet_closedGridCorridorEvent lower upper scale n initial)]
  exact measure_mono (fun _ h => h.1)

/-- A closed full-grid corridor is bounded above by any fixed positive
continuous enlargement under the original displacement marginal. -/
theorem eventually_measure_continuousCorridorEvent_le_enlargedPath
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (lower upper : C(unitInterval, ℝ)) (initial : ℝ) {ε : ℝ} (hε : 0 < ε)
    (scale threshold : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      iidSequenceLaw ν (continuousCorridorEvent lower upper scale threshold n initial) ≤
        iidSequenceLaw (ν.map Prod.fst) {increment : ℕ → ℝ |
          terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈
            relativeContinuousBoundaryCorridorSet
              (lower - ContinuousMap.const unitInterval (initial + ε))
              (upper - ContinuousMap.const unitInterval (initial - ε))} := by
  have he : 0 < ε / 2 := by positivity
  filter_upwards [eventually_closedGrid_subset_enlargedPath lower upper he scale] with n hn
  have h := hn initial initial (by simpa using he)
  simp only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact (measure_continuousCorridorEvent_le_closedGrid ν lower upper scale threshold n initial).trans
    (measure_mono h)

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
