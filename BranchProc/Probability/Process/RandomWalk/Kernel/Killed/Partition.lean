/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Block.Partition.Basic
public import BranchProc.Probability.Process.RandomWalk.Kernel.Killed.Basic

namespace BranchProc

/-!
# Equal-block representation of killed-walk survival

## Public declarations

For $m,\ell\ge1$, the public theorems identify the killed kernel's remaining
mass through $m\ell$ steps with the probability that every point in every
length-$\ell$ block lies in the closed interval:

- `killedIncrementKernelOn_Icc_remainingMass_mul_eq_blockCorridors`: the
  restricted-state identity for an initial point in $[a,b]$.
- `killedIncrementKernel_Icc_remainingMass_mul_eq_blockCorridors`: the
  ambient-state identity, assuming the initial point lies in $[a,b]$.
-/

open _root_.MeasureTheory _root_.Set

@[expose] public section

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory


/-- Survival of the restricted closed-interval kernel over `blocks * length`
steps is exactly simultaneous closed-interval containment on every coordinate
of every block. -/
theorem killedIncrementKernelOn_Icc_remainingMass_mul_eq_blockCorridors
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (lower upper : ℝ) (initial : Set.Icc lower upper)
    {blocks length : ℕ} (hblocks : 0 < blocks) (hlength : 0 < length) :
    Kernel.remainingMass
        (killedIncrementKernelOn ν (Set.Icc lower upper) measurableSet_Icc)
        (blocks * length) initial =
      iidSequenceLaw ν {increment | ∀ j < blocks, ∀ k ≤ length,
        (initial : ℝ) + AdditivePath.displacement (j * length + k) increment ∈
          Set.Icc lower upper} := by
  rw [killedIncrementKernelOn_remainingMass_eq_iidSequenceLaw]
  unfold iidSequenceLaw
  congr 1
  ext increment
  simp only [Set.mem_ofPred_eq]
  rw [staysIn_Icc_iff_inClosedInterval lower upper _ initial initial.property,
    inClosedInterval_mul_iff_forall_block hblocks hlength]

/-- Ambient-state version of the equal-block survival identity.  The initial
position is assumed to lie in the closed interval so that time zero is part of
the block-corridor event. -/
theorem killedIncrementKernel_Icc_remainingMass_mul_eq_blockCorridors
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (lower upper initial : ℝ) (hinitial : initial ∈ Set.Icc lower upper)
    {blocks length : ℕ} (hblocks : 0 < blocks) (hlength : 0 < length) :
    Kernel.remainingMass
        (killedIncrementKernel ν (Set.Icc lower upper) measurableSet_Icc)
        (blocks * length) initial =
      iidSequenceLaw ν {increment | ∀ j < blocks, ∀ k ≤ length,
        initial + AdditivePath.displacement (j * length + k) increment ∈
          Set.Icc lower upper} := by
  unfold Kernel.remainingMass
  rw [killedIncrementKernel_Icc_pow_apply_univ
    ν lower upper (blocks * length) initial hinitial]
  congr 1
  ext increment
  simp only [Set.mem_ofPred_eq]
  exact inClosedInterval_mul_iff_forall_block
    hblocks hlength lower upper initial increment

end ProbabilityTheory.RandomWalk
