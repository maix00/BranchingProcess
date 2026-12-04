/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Kernel.Killed.Return.Basic
public import BranchProc.Probability.Kernel.Step.Noise.Map

namespace BranchProc

/-!
# Additive walks killed at time-dependent boundaries

## Public declarations

In `ProbabilityTheory.RandomWalk`:

* `timeStep allowed` is the existing killed additive step on `ℕ × E`,
  with increment `(1,z)` and safe set `{(k,x) | x ∈ allowed k}`.
* `timeStep_measurable` needs only measurable sections `allowed k`.
* `endsInPrefix_timeStep_iff` identifies its endpoint event with
  `x + S_j ∈ allowed(start+j)` for every `1 ≤ j ≤ n` and
  `x + S_n ∈ target`. The terminal clock is exactly `start+n`.

The clock is a deterministic coordinate of the existing partial-step
realization, not a second path law. The position space is any measurable
additive commutative monoid with measurable addition. This is the
inhomogeneous-corridor realization used in the deterministic partition of
B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 2.6, pp.6–7.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open scoped _root_.Classical

variable {E : Type*} [AddCommMonoid E]

/-- Add a deterministic time coordinate to the existing killed additive step. -/
noncomputable def timeStep (allowed : ℕ → Set E) (p : ℕ × E) (z : E) :
    Option (ℕ × E) :=
  killedStep {q : ℕ × E | q.2 ∈ allowed q.1} p (1, z)

omit [AddCommMonoid E] in
private lemma measurableSet_timeSections [MeasurableSpace E]
    (allowed : ℕ → Set E) (ha : ∀ k, MeasurableSet (allowed k)) :
    MeasurableSet {q : ℕ × E | q.2 ∈ allowed q.1} := by
  have heq : {q : ℕ × E | q.2 ∈ allowed q.1} =
      ⋃ k : ℕ, ({k} : Set ℕ) ×ˢ allowed k := by
    ext q
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun k => (measurableSet_singleton k).prod (ha k)

/-- Measurable time sections suffice; no regularity in time is required. -/
theorem timeStep_measurable [MeasurableSpace E] [MeasurableAdd₂ E]
    (allowed : ℕ → Set E) (ha : ∀ k, MeasurableSet (allowed k)) :
    Measurable (Function.uncurry (timeStep allowed)) :=
by
  classical
  have hnext : Measurable (fun p : (ℕ × E) × E =>
      (p.1.1 + 1, p.1.2 + p.2)) :=
    (((measurable_of_countable fun k : ℕ => k + 1).comp
      (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).add measurable_snd))
  exact Measurable.ite ((measurableSet_timeSections allowed ha).preimage hnext)
    (measurable_option_some.comp hnext) measurable_const

private lemma displacement_clock (n : ℕ) (increment : ℕ → E) :
    AdditivePath.displacement n (fun j => ((1 : ℕ), increment j)) =
      (n, AdditivePath.displacement n increment) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [AdditivePath.displacement_succ, ih, AdditivePath.displacement_succ]
    rfl

/-- Exact path and endpoint identification at an arbitrary starting clock. -/
theorem endsInPrefix_timeStep_iff (allowed : ℕ → Set E) (target : Set E)
    (n start : ℕ) (initial : E) (increment : ℕ → E) :
    Kernel.EndsInPrefix (timeStep allowed) ({start + n} ×ˢ target)
        n (start, initial) increment ↔
      (∀ j < n, initial + AdditivePath.displacement (j + 1) increment ∈
        allowed (start + (j + 1))) ∧
        initial + AdditivePath.displacement n increment ∈ target := by
  unfold Kernel.EndsInPrefix Kernel.EndsIn timeStep
  rw [Kernel.runPartialSteps_comp_noise]
  have h := endsInPrefix_killedStep_iff
    {q : ℕ × E | q.2 ∈ allowed q.1} ({start + n} ×ˢ target)
    n (start, initial) (fun j => ((1 : ℕ), increment j))
  simp only [Kernel.EndsInPrefix, Kernel.EndsIn] at h
  change Kernel.runPartialSteps (killedStep {q : ℕ × E | q.2 ∈ allowed q.1})
    n (start, initial)
      (Combinatorics.Sequence.blockCoordinates 0 n (fun j => ((1 : ℕ), increment j))) ∈
    some '' ({start + n} ×ˢ target) ↔ _
  rw [h]
  simp only [StaysIn, displacement_clock, Prod.mk_add_mk,
    Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, true_and]
  exact and_congr ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.isLt⟩ Iff.rfl

end ProbabilityTheory.RandomWalk
end
