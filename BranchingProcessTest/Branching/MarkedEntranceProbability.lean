module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedEntrance

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open scoped _root_.ENNReal _root_.Classical

/-- The floor-restart estimate applies non-vacuously to the Dirac law at the
increment `(1,0)`: initial position `0`, increment box `[1,1]`, mark bound `0`,
restart range `[1,1]`, corridor `[-1,10]`, terminal window `0`, `p = 1` and
`n = 1`. The single tail event is the whole space, so the per-restart lower
bound `s = 1` is available. -/
example :
    (Measure.dirac ((1 : ℝ), (0 : ℝ)) (prefixBox 1 1 0)) ^ 1 * 1 ≤
      iidSequenceLaw (Measure.dirac ((1 : ℝ), (0 : ℝ)))
        (sourceMarkedEntrance 1 0 0 0 (fun _ => (-1 : ℝ)) (fun _ => (10 : ℝ))) := by
  refine markedEntranceProbability_ge (ν := Measure.dirac ((1 : ℝ), (0 : ℝ)))
    (a := 0) (x := 1) (y := 1) (markBound := 0) (zL := 1) (zU := 1)
    (terminalLower := 0) (budget := 0) (p := 1) (n := 1) ?_ ?_ _ _ ?_ ?_ (1 : ℝ≥0∞) ?_
  · norm_num
  · norm_num
  · intro k hk
    interval_cases k <;>
      refine Set.Icc_subset_Icc ?_ ?_ <;> norm_num
  · refine Set.Icc_subset_Icc ?_ ?_ <;> norm_num
  · intro z hz
    simp only [Set.mem_Icc] at hz
    obtain rfl : z = 1 := le_antisymm hz.2 hz.1
    have huniv :
        tailEntrance 1 1 1 0 0 (fun _ => (-1 : ℝ)) (fun _ => (10 : ℝ)) = Set.univ := by
      ext t
      simp [tailEntrance, blockFirstSum, AdditivePath.displacement]
    rw [huniv, measure_univ]

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedEntranceProbability_ge
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedEntranceProbability_ge_floor
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measurableSet_tailEntrance_joint
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.sourceMarkedEntrance_eq_restartedWindows
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_relativeMarkedPathCount_ge_of_markedEntrance
#print axioms BranchProc.ProbabilityTheory.iidSequenceLaw_measure_prefix_inter_blockShifted_ge
