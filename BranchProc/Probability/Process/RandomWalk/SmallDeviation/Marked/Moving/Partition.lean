/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.Basic
public import BranchProc.Probability.Kernel.Composition.Bounds

namespace BranchProc

/-!
# Finite partitions of an actual marked moving corridor

## Public declarations

In `ProbabilityTheory.RandomWalk.SmallDeviation.Marked`:

* `prod_le_measure_movingCorridorEndpointEvent` bounds the actual joint-IID
  moving-corridor endpoint probability below by `∏_(j<m) c_j`. Each `c_j`
  is a uniform horizontal-window lower bound through a cell contained in
  the moving corridor, between consecutive measurable position cores.
  Cell lengths may differ or vanish. Their sum is the actual final time.

The proof identifies every actual transition with a power of the single
clock-position killed kernel and uses the native kernel product bound.
It does not assume an abstract Markov identification or replace the physical
walk by a different process. The original joint noise law and one fixed
mark cutoff are used in all cells. This formalizes the deterministic
partition step of B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 2.6, pp.6–7, after the horizontal window estimate.
Continuity and energy approximation are separate analytic steps.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.ProbabilityTheory _root_.MeasureTheory
open Combinatorics.Sequence
open scoped _root_.BigOperators _root_.ENNReal

/-- Uniform horizontal cell transitions multiply to a bound for the actual
moving path event, including all marks through the final time. -/
theorem prod_le_measure_movingCorridorEndpointEvent
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (allowed : ℕ → Set ℝ) (ha : ∀ k, MeasurableSet (allowed k))
    (drift threshold : ℝ) (length : ℕ → ℕ)
    (lower upper : ℕ → ℝ) (core : ℕ → Set ℝ) (c : ℕ → ℝ≥0∞) (m : ℕ)
    (hcore : ∀ j ≤ m, MeasurableSet (core j))
    (hcell : ∀ j < m, ∀ i < length j,
      Set.Icc (lower j) (upper j) ⊆ allowed (blockStart length j + (i + 1)))
    (hlocal : ∀ j < m, ∀ x ∈ core j,
      c j ≤ iidSequenceLaw ν
        (corridorEndpointEvent (lower j) (upper j) drift threshold (length j)
          x (core (j + 1)))) :
    ∀ initial ∈ core 0, (∏ j ∈ Finset.range m, c j) ≤
      iidSequenceLaw ν (movingCorridorEndpointEvent allowed drift threshold
        0 (blockStart length m) initial (core m)) := by
  let K := Kernel.ofPartialStep ν (movingMarkedStep allowed drift threshold)
    (movingMarkedStep_measurable allowed ha drift threshold)
  let timeCore (j : ℕ) : Set (ℕ × ℝ) := {blockStart length j} ×ˢ core j
  have ht : ∀ j ≤ m, MeasurableSet (timeCore j) :=
    fun j hj => (measurableSet_singleton _).prod (hcore j hj)
  have hl : ∀ j < m, ∀ p ∈ timeCore j,
      c j ≤ (K ^ length j) p (timeCore (j + 1)) := by
    intro j hj p hp
    rcases hp with ⟨hp, hx⟩
    have hp' : p.1 = blockStart length j := hp
    have hbound := (hlocal j hj p.2 hx).trans
      (measure_corridorEndpointEvent_le_movingMarkedStep ν allowed ha
        (lower j) (upper j) drift threshold (blockStart length j) (length j)
        p.2 (core (j + 1)) (hcore (j + 1) (by omega)) (hcell j hj))
    simpa only [K, timeCore, blockStart_succ, ← hp', Prod.mk.eta] using hbound
  intro initial hi
  have hp := Kernel.prod_le_pow_sum_apply_of_mem K length timeCore c m ht hl
    (0, initial) (by simpa only [timeCore, blockStart_zero, Set.mem_prod,
      Set.mem_singleton_iff, true_and] using hi)
  have heq := pow_movingMarkedStep_apply ν allowed ha drift threshold
    0 (blockStart length m) initial (core m) (hcore m le_rfl)
  have heq' : (K ^ (∑ j ∈ Finset.range m, length j)) (0, initial) (timeCore m) =
      iidSequenceLaw ν (movingCorridorEndpointEvent allowed drift threshold
        0 (blockStart length m) initial (core m)) := by
    simpa only [K, timeCore, blockStart, zero_add] using heq
  exact hp.trans_eq heq'

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
