module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedCorridor
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.SecondMoment.SiblingIntegration

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open scoped _root_.ENNReal _root_.Classical

/-- The restart estimate applies non-vacuously to the Dirac law at the increment
`(1,0)`: initial position `0`, one-step window `[1,1] × (-∞,0]`, restart range
`[1,1]`, corridor `[-1,10]`, terminal window `0`, `p = 1` and `n = 1`. The
shifted corridor event is the whole space, so the per-restart lower bound
`s = 1` is available. -/
example :
    (Measure.dirac ((1 : ℝ), (0 : ℝ)) (oneStepWindow 1 1 0)) ^ 1 * 1 ≤
      iidSequenceLaw (Measure.dirac ((1 : ℝ), (0 : ℝ)))
        (markedCorridorEvent 1 0 0 0 (fun _ => (-1 : ℝ)) (fun _ => (10 : ℝ))) := by
  refine markedCorridorProbability_ge (ν := Measure.dirac ((1 : ℝ), (0 : ℝ)))
    (a := 0) (x := 1) (y := 1) (stepCutoff := 0) (zL := 1) (zU := 1)
    (terminalLower := 0) (siblingCutoff := 0) (p := 1) (n := 1) ?_ ?_ _ _ ?_ ?_ (1 : ℝ≥0∞) ?_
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
        shiftedCorridor 1 1 1 0 0 (fun _ => (-1 : ℝ)) (fun _ => (10 : ℝ)) = Set.univ := by
      ext t
      simp [shiftedCorridor, blockPartialSum, AdditivePath.displacement]
    rw [huniv, measure_univ]

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedCorridorEvent
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.blockPartialSum_eq_blockSum
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measurableSet_markedCorridorWindow
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measurableSet_shiftedCorridor_joint
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measurableSet_shiftedCorridor
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedCorridorEvent_eq_restartedWindows
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedCorridorProbability_ge
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_relativeMarkedPathCount_ge_of_markedCorridor
#print axioms BranchProc.ProbabilityTheory.iidSequenceLaw_measure_blockPair_preimage_ge
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measure_markedPathCount_ne_zero_ge_of_markedCorridor
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedCorridorFirstMoment_le_pathGeneration
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measure_pathGeneration_ne_zero_ge_of_markedCorridor_spinal
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_stateTreePathPayoff_sq_le_spinal_mrca
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ae_endpoint_density_budget
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measure_pathGeneration_ne_zero_ge_of_markedCorridor_spinal_of_finiteSecondMoment
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.tsum_markedStateTreePathPayoff_le_exp_mul_totalWeight
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedSiblingSum_le_tsum_markedStateTreePathPayoff
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ae_tiltedSurvive_prefix
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ae_endpoint_density_budget_tilted
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.tsum_spineSibling_eq_normalRoot
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ae_tsum_spineSibling_marked_eq_normalRoot
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.inRestartedWindows_lower_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedStateTreePathPayoff_ne_zero_imp_lower
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_markedStateTreePathPayoff_spinePrefix_ne_top
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_stateTreePathPayoff_spinePrefix_le_one
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedStateTreePathPayoff_eq_zero_of_length_ne
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedStateTreePathPayoff_le_one
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedStateTreePathPayoff_measurable
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.restartedCorridorPayoff_ne_zero_imp
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.inRestartedWindows_terminal_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedStateTreePathPayoff_ne_zero_imp_endpoint
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.tsum_markedStateTreePathPayoff_eq_tsum_fin
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.tsum_markedStateTreePathPayoff_eq_markedPathCount
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.tsum_markedStateTreePathPayoff_eq_markedPathCount_tree
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ae_endpoint_density_budget_ae
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.endpoint_density_budget_tree
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_markedPathCount_sq_le_spinal_mrca
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_markedStateTreePathPayoff_spinePrefix_le_one
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedStateTreePathPayoff_mul_siblingSum_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_markedPathCount_offDiagonal_le_siblingSum
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measure_markedPathCount_ne_zero_ge_of_markedCorridor_xi
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measurable_markedSiblingSum
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedSpinalPath
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.markedSpinalEvent_iff_exists_path
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measurableSet_markedSpinalData
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.measurableSet_markedSpinalEvent
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ae_markedStateTreePathPayoff_tsum_le_exp_mul_totalWeight
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ae_spineSibling_expWeight_sum_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.tsum_sibling_le_mul_tsum
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.setLIntegral_immigrationAddressContinuation_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.setLIntegral_immigrationSiblingContinuation_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.setLIntegral_coefficient_immigrationContinuation_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.lintegral_immigrationSiblingContinuation_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.not_distinguished_prefix_snoc
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.isLeft_of_prefix_snoc
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.snoc_eq_get_append

