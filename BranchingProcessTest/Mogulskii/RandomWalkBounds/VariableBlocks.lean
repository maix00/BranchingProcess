module

public import BranchProc.Probability.Process.RandomWalk.Path.Block.Oscillation
public import BranchProc.Probability.Sequence.IID.Blocks.Consecutive

open BranchProc

@[expose] public section
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk
open scoped _root_.BigOperators

/-- A source-style finite partition may have unequal segment lengths and a
different oscillation event on each segment. The IID probability is the
product of its one-block probabilities. -/
example (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iidSequenceLaw ν {increment : ℕ → ℝ | ∀ j : Fin 3,
      Combinatorics.Sequence.blockCoordinates
        (Combinatorics.Sequence.blockStart (fun k => k + 1) j.val) (j.val + 1) increment ∈
          blockOscillationLTEvent (1 : ℝ) (j.val + 1)} =
      ∏ j : Fin 3, iidSequenceLaw ν {increment : ℕ → ℝ |
        Combinatorics.Sequence.blockCoordinates 0 (j.val + 1) increment ∈
          blockOscillationLTEvent (1 : ℝ) (j.val + 1)} := by
  exact iidSequenceLaw_measure_forall_variableConsecutiveBlockEvent ν
    (fun k => k + 1) 3
    (fun j => blockOscillationLTEvent (1 : ℝ) (j.val + 1))
    (by intro j; exact measurableSet_blockOscillationLTEvent 1 (j.val + 1))

#print axioms BranchProc.ProbabilityTheory.iidSequenceLaw_measure_forall_variableConsecutiveBlockEvent
