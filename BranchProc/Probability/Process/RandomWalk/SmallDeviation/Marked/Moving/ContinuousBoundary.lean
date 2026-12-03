/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.Partition
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.TerminalLeft.Grid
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
  {ω | (∀ j : Fin (n + 1),
      lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)) ≤
        initial + (scale n)⁻¹ * AdditivePath.displacement j (fun k => (ω k).1) ∧
      initial + (scale n)⁻¹ * AdditivePath.displacement j (fun k => (ω k).1) ≤
        upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))) ∧
    ∀ j : Fin n, (ω j).2 ≤ threshold n}

theorem measurableSet_continuousCorridorEvent (lower upper : C(unitInterval, ℝ))
    (scale threshold : ℕ → ℝ) (n : ℕ) (initial : ℝ) :
    MeasurableSet (continuousCorridorEvent lower upper scale threshold n initial) := by
  have hp (j : ℕ) : Measurable (fun ω : ℕ → ℝ × ℝ =>
      initial + (scale n)⁻¹ * AdditivePath.displacement j (fun k => (ω k).1)) :=
    measurable_const.add (measurable_const.mul
      ((displacement_measurable j).comp
        (show Measurable (fun ω : ℕ → ℝ × ℝ => fun k => (ω k).1) from
          measurable_pi_iff.mpr fun k => measurable_fst.comp (measurable_pi_apply k))))
  have hgrid : MeasurableSet {ω : ℕ → ℝ × ℝ | ∀ j : Fin (n + 1),
      lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)) ≤
        initial + (scale n)⁻¹ * AdditivePath.displacement j (fun k => (ω k).1) ∧
      initial + (scale n)⁻¹ * AdditivePath.displacement j (fun k => (ω k).1) ≤
        upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))} := by
    simpa only [Set.ofPred_forall, Set.ofPred_and, Function.comp_apply] using MeasurableSet.iInter fun j : Fin (n + 1) =>
      (measurableSet_le measurable_const (hp j)).inter
        (measurableSet_le (hp j) measurable_const)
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
  let l := lower - ContinuousMap.const unitInterval initial
  let u := upper - ContinuousMap.const unitInterval initial
  have hg := eventually_terminalLeft_between_of_closedGrid l u hε
  filter_upwards [hg] with n hn
  obtain ⟨hn, hcomp⟩ := hn
  let E : Set (ℕ → ℝ) := {increment |
    terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈
      relativeContinuousBoundaryCorridorSet
        (lower - ContinuousMap.const unitInterval (initial + ε))
        (upper - ContinuousMap.const unitInterval (initial - ε))}
  have hE : MeasurableSet E :=
    measurableSet_terminalLeftNormalizedStepCadlagPathIcc_preimage_relativeContinuousBoundaryCorridorSet
      _ _ scale n
  have hmap : iidSequenceLaw (ν.map Prod.fst) E =
      iidSequenceLaw ν {ω | (fun j => (ω j).1) ∈ E} := by
    rw [← iidSequenceLaw_map_coordinatewise ν Prod.fst measurable_fst,
      Measure.map_apply (show Measurable (fun ω : ℕ → ℝ × ℝ => fun k => (ω k).1) from
        measurable_pi_iff.mpr fun k => measurable_fst.comp (measurable_pi_apply k)) hE]
    rfl
  change _ ≤ iidSequenceLaw (ν.map Prod.fst) E
  rw [hmap]
  apply measure_mono
  intro ω hω
  have hpath := hcomp scale (fun j => (ω j).1) (by
    intro k
    have hb := hω.1 k
    rw [Set.projIcc_of_mem zero_le_one
      (show (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 from
        ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast k.is_le)⟩)] at hb
    change lower _ - initial ≤ _ ∧ _ ≤ upper _ - initial
    constructor <;> linarith [hb.1, hb.2])
  refine ⟨Skorokhod.terminalLeftPath_mem_space (normalizedStepCadlagPathIcc scale n _), ?_, ?_⟩
  · rw [terminalLeftNormalizedStepCadlagPathIcc_apply_of_ne_top scale n _ (by norm_num : (⊥ : unitInterval) ≠ ⊤)]
    simp [normalizedStepPath]
  · intro t
    have ht := hpath t
    change lower t - (initial + ε) < _ ∧ _ < upper t - (initial - ε)
    dsimp only [l, u, ContinuousMap.sub_apply, ContinuousMap.const_apply] at ht
    constructor <;> linarith [ht.1, ht.2]

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
