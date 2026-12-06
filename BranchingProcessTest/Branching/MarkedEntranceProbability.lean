module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedEntrance

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open scoped _root_.ENNReal _root_.Classical

/-- The floor-restart probability estimate applies non-vacuously to the Dirac
law at the increment `(1,0)`: the corridor `[0,10]`, the restart interval
`[0,1]`, the one-step box `[0,2] × (-∞,0]`, `p = 0` and `n = 1`. -/
example :
    (Measure.dirac ((1 : ℝ), (0 : ℝ)) (prefixBox 0 2 0)) ^ 0 *
        (Measure.pi (fun _ : Fin 1 => Measure.dirac ((1 : ℝ), (0 : ℝ))))
          (tailBlockEntrance 0 1 0 1 0 0 (fun _ => 0) (fun _ => 10))
      ≤ iidSequenceLaw (Measure.dirac ((1 : ℝ), (0 : ℝ)))
          (sourceMarkedEntrance 1 0 0 (fun _ => 0) (fun _ => 10)) := by
  refine markedEntranceProbability_ge (ν := Measure.dirac ((1 : ℝ), (0 : ℝ)))
    (x := 0) (y := 2) (markBound := 0) (zL := 0) (zU := 1)
    (terminalLower := 0) (budget := 0) ?_ (p := 0) (n := 1) ?_ _ _ ?_ ?_
  · norm_num
  · norm_num
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  · simp

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedEntranceProbability_ge
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measurableSet_tailBlockEntrance
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_relativeMarkedPathCount_ge_of_markedEntrance
