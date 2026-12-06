module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedCorridorRate

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open scoped _root_.ENNReal _root_.Classical

/-- With no shifted steps the shifted corridor event is the whole space, so its
product measure is one. -/
example :
    (Measure.pi (fun _ : Fin (1 - 1) => (Measure.dirac ((1 : ℝ), (0 : ℝ)))))
        (shiftedCorridor 1 1 0 0 0 (fun _ => (-1 : ℝ)) (fun _ => (10 : ℝ))) = 1 := by
  have huniv : shiftedCorridor 1 1 0 0 0 (fun _ => (-1 : ℝ)) (fun _ => (10 : ℝ)) = Set.univ := by
    ext t
    simp [shiftedCorridor, blockPartialSum, AdditivePath.displacement]
  rw [huniv, measure_univ]

/-- The shifted-corridor product measure is exactly the IID law of the existing
marked moving-corridor event at the same restart. -/
example :
    (Measure.pi (fun _ : Fin (1 - 1) => (Measure.dirac ((1 : ℝ), (0 : ℝ)))))
        (shiftedCorridor 1 1 0 0 0 (fun _ => (-1 : ℝ)) (fun _ => (10 : ℝ))) =
      iidSequenceLaw (Measure.dirac ((1 : ℝ), (0 : ℝ)))
        (movingCorridorEndpointEvent
          (fun k => Set.Icc ((fun _ => (-1 : ℝ)) (1 + k)) ((fun _ => (10 : ℝ)) (1 + k)))
          0 0 0 (1 - 1) 0 (Set.Ici (0 : ℝ))) :=
  measure_pi_shiftedCorridor_eq_iidSequenceLaw_moving _ 1 1 0 0 0 _ _

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.blockCoordinates_preimage_shiftedCorridor
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measure_pi_shiftedCorridor_eq_iidSequenceLaw_moving
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.exists_shiftedCorridorProbability_ge_of_partition
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedCorridorProbability_ge_floor_of_partition
