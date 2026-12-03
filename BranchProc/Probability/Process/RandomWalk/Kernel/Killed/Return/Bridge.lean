/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Kernel.Killed.Return.Basic
public import BranchProc.Probability.Kernel.Survival.Return.Bridge

namespace BranchProc

/-!
# Terminal bridges after killed return blocks

## Public declarations

For measurable $\mathrm{core},\mathrm{target}\subseteq\mathrm{allowed}$,
if each return block has mass at least $p$ from every core point and the final
killed bridge has mass at least $q$, then the IID probability of staying in
`allowed` for the total scheduled time and ending in `target` is at least
$p^m q$, where $m$ is the number of return blocks.

- `iidSequenceLaw_staysIn_endsIn_ge_of_returnSequenceExit`: this lower bound
  for an arbitrary finite list of return-block lengths followed by one exit
  bridge.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory

/-- Uniform return-block lower bounds, followed by one uniform bridge bound,
give a lower bound for a killed walk that stays in `allowed` throughout the
exact total duration and ends in a possibly different target set. -/
theorem iidSequenceLaw_staysIn_endsIn_ge_of_returnSequenceExit
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (allowed core target : Set ℝ)
    (hallowed : MeasurableSet allowed) (hcore : MeasurableSet core)
    (htarget : MeasurableSet target) (lengths : List ℕ) (exitLength : ℕ)
    (returnLower bridgeLower : ℝ≥0∞)
    (hreturn : ∀ length ∈ lengths, ∀ x : core,
      returnLower ≤ returnKernel ν allowed hallowed core hcore length x Set.univ)
    (hbridge : ∀ x : core,
      bridgeLower ≤ ProbabilityTheory.Kernel.bridgeKernel
        (killedIncrementKernel ν allowed hallowed) core target htarget exitLength
        x Set.univ) :
    ∀ x : core,
      returnLower ^ lengths.length * bridgeLower ≤
        iidSequenceLaw ν
          {increment | StaysIn allowed
              (ProbabilityTheory.Kernel.returnKernelSequenceLength lengths + exitLength)
              (x : ℝ) increment ∧
            (x : ℝ) + AdditivePath.displacement
              (ProbabilityTheory.Kernel.returnKernelSequenceLength lengths + exitLength)
              increment ∈ target} := by
  let K := killedIncrementKernel ν allowed hallowed
  have hblock : ∀ length ∈ lengths, ∀ x : core,
      returnLower ≤ ProbabilityTheory.Kernel.returnKernel K core hcore length x
        Set.univ := by
    intro length hmem x
    simpa [K, returnKernel] using hreturn length hmem x
  have hsequenceExit :=
    ProbabilityTheory.Kernel.mul_pow_le_returnKernelSequenceExit_apply_univ
      K core hcore lengths returnLower bridgeLower hblock target htarget exitLength
      hbridge
  have hambient := ProbabilityTheory.Kernel.returnKernelSequenceExit_apply_univ_le
    K core target hcore htarget lengths exitLength
  intro x
  rw [← killedIncrementKernel_pow_apply_eq_staysIn_endsIn
    ν allowed hallowed target htarget
    (ProbabilityTheory.Kernel.returnKernelSequenceLength lengths + exitLength)
    (x : ℝ)]
  exact (hsequenceExit x).trans (hambient x)

end ProbabilityTheory.RandomWalk

end
