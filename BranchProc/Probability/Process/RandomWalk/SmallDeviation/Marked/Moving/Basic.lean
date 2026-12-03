/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Basic
public import BranchProc.Probability.Process.RandomWalk.Kernel.Killed.Moving

namespace BranchProc

/-!
# Marked walks in a time-dependent corridor

## Public declarations

In `ProbabilityTheory.RandomWalk.SmallDeviation.Marked`:

* `movingCorridorEndpointEvent` requires the actual partial-sum positions
  at times `start+j`, `1≤j≤n`, to lie in `allowed(start+j)`, all `n` marks
  to lie below one fixed threshold, and the terminal position to lie in a
  given set.
* `movingMarkedStep` uses `RandomWalk.timeStep` and `Kernel.restrictNoise`
  on the original joint observation; `movingMarkedStep_measurable` needs
  only measurable time sections.
* `endsInPrefix_movingMarkedStep_iff` identifies the actual event with the
  existing partial-step event, including the exact terminal time `start+n`.
* `measurableSet_movingCorridorEndpointEvent` proves measurability.
* `pow_movingMarkedStep_apply` identifies its probability with the power of
  the realized kernel on the clock-position state space.
* `measure_corridorEndpointEvent_le_movingMarkedStep` transfers a horizontal
  cell window bound to the moving kernel whenever the cell interval lies
  inside every time section used by that cell.

No new law is introduced. The law is `iidSequenceLaw ν`, with any dependence
inside each displacement/mark pair retained. The single threshold is kept
throughout every deterministic partition block, as in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 2.6, pp.6–7, (2.5)–(2.10).
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.ProbabilityTheory _root_.MeasureTheory
open scoped _root_.Classical

/-- The actual moving-corridor event at an arbitrary deterministic starting time. -/
def movingCorridorEndpointEvent (allowed : ℕ → Set ℝ) (drift threshold : ℝ)
    (start horizon : ℕ) (initial : ℝ) (target : Set ℝ) : Set (ℕ → ℝ × ℝ) :=
  {ω | ((∀ j < horizon,
      initial + AdditivePath.displacement (j + 1) (fun k => (ω k).1 - drift) ∈
        allowed (start + (j + 1))) ∧
      ∀ j < horizon, (ω j).2 ≤ threshold) ∧
    initial + AdditivePath.displacement horizon (fun k => (ω k).1 - drift) ∈ target}

/-- Existing clocked additive step, restricted by the original joint mark. -/
noncomputable def movingMarkedStep (allowed : ℕ → Set ℝ) (drift threshold : ℝ) :
    (ℕ × ℝ) → (ℝ × ℝ) → Option (ℕ × ℝ) :=
  Kernel.restrictNoise (fun p z => timeStep allowed p (z.1 - drift))
    {z | z.2 ≤ threshold}

theorem movingMarkedStep_measurable (allowed : ℕ → Set ℝ)
    (ha : ∀ k, MeasurableSet (allowed k)) (drift threshold : ℝ) :
    Measurable (Function.uncurry (movingMarkedStep allowed drift threshold)) :=
  Kernel.measurable_restrictNoise
    (fun (p : ℕ × ℝ) (z : ℝ × ℝ) => timeStep allowed p (z.1 - drift))
    ((timeStep_measurable allowed ha).comp
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).sub measurable_const)))
    (measurableSet_le measurable_snd measurable_const)

/-- Survival, all original marks and the exact terminal clock are identified. -/
theorem endsInPrefix_movingMarkedStep_iff (allowed : ℕ → Set ℝ)
    (drift threshold : ℝ) (start horizon : ℕ) (initial : ℝ)
    (target : Set ℝ) (ω : ℕ → ℝ × ℝ) :
    Kernel.EndsInPrefix (movingMarkedStep allowed drift threshold)
        ({start + horizon} ×ˢ target) horizon (start, initial) ω ↔
      ω ∈ movingCorridorEndpointEvent allowed drift threshold start horizon initial target := by
  rw [movingMarkedStep, Kernel.endsInPrefix_restrictNoise_iff]
  have h : Kernel.EndsInPrefix
      (fun (p : ℕ × ℝ) (z : ℝ × ℝ) => timeStep allowed p (z.1 - drift))
      ({start + horizon} ×ˢ target) horizon (start, initial) ω ↔
      Kernel.EndsInPrefix (timeStep allowed) ({start + horizon} ×ˢ target)
        horizon (start, initial) (fun j => (ω j).1 - drift) := by
    unfold Kernel.EndsInPrefix Kernel.EndsIn
    rw [Kernel.runPartialSteps_comp_noise]
    rfl
  rw [h, endsInPrefix_timeStep_iff]
  simp only [movingCorridorEndpointEvent, Set.mem_ofPred_eq]
  tauto

/-- Measurable sections and a measurable terminal set give a measurable
actual moving-corridor event. -/
theorem measurableSet_movingCorridorEndpointEvent (allowed : ℕ → Set ℝ)
    (ha : ∀ k, MeasurableSet (allowed k)) (drift threshold : ℝ)
    (start horizon : ℕ) (initial : ℝ) (target : Set ℝ) (ht : MeasurableSet target) :
    MeasurableSet
      (movingCorridorEndpointEvent allowed drift threshold start horizon initial target) := by
  have hm := Kernel.measurableSet_endsInPrefix
    (movingMarkedStep allowed drift threshold)
    (movingMarkedStep_measurable allowed ha drift threshold)
    ((measurableSet_singleton (start + horizon)).prod ht) horizon (start, initial)
  convert hm using 1
  ext ω
  exact (endsInPrefix_movingMarkedStep_iff allowed drift threshold
    start horizon initial target ω).symm

/-- The clocked killed kernel is exactly the actual joint-IID path probability. -/
theorem pow_movingMarkedStep_apply (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (allowed : ℕ → Set ℝ) (ha : ∀ k, MeasurableSet (allowed k))
    (drift threshold : ℝ) (start horizon : ℕ) (initial : ℝ)
    (target : Set ℝ) (ht : MeasurableSet target) :
    (Kernel.ofPartialStep ν (movingMarkedStep allowed drift threshold)
      (movingMarkedStep_measurable allowed ha drift threshold) ^ horizon)
      (start, initial) ({start + horizon} ×ˢ target) =
      iidSequenceLaw ν
        (movingCorridorEndpointEvent allowed drift threshold start horizon initial target) := by
  rw [Kernel.pow_apply_ofPartialStep_eq_iidSequenceLaw ν _ _
    ((measurableSet_singleton _).prod ht)]
  congr 1
  ext ω
  exact endsInPrefix_movingMarkedStep_iff allowed drift threshold start horizon initial target ω

/-- A fixed cell corridor contained in every moving section gives a lower
bound for that actual moving transition, with the same noise and cutoff. -/
theorem measure_corridorEndpointEvent_le_movingMarkedStep
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (allowed : ℕ → Set ℝ) (ha : ∀ k, MeasurableSet (allowed k))
    (lower upper drift threshold : ℝ) (start horizon : ℕ) (initial : ℝ)
    (target : Set ℝ) (ht : MeasurableSet target)
    (hcell : ∀ j < horizon, Set.Icc lower upper ⊆ allowed (start + (j + 1))) :
    iidSequenceLaw ν (corridorEndpointEvent lower upper drift threshold horizon initial target) ≤
      (Kernel.ofPartialStep ν (movingMarkedStep allowed drift threshold)
        (movingMarkedStep_measurable allowed ha drift threshold) ^ horizon)
        (start, initial) ({start + horizon} ×ˢ target) := by
  rw [pow_movingMarkedStep_apply ν allowed ha drift threshold start horizon initial target ht]
  apply measure_mono
  intro ω hω
  rcases hω with ⟨⟨hpath, hmark⟩, hend⟩
  refine ⟨⟨?_, hmark⟩, hend⟩
  intro j hj
  exact hcell j hj (hpath ⟨j, hj⟩)

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
