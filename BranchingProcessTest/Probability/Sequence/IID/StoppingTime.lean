/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Sequence.IID.Blocks.StoppingTime

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

example {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (τ : (ℕ → E) → WithTop ℕ)
    (hτ : IsStoppingTime (sequencePrefixFiltration (E := E)) τ)
    (timeBound length : ℕ) (event : Set (Fin length → E))
    (hevent : MeasurableSet event) :
    (iidSequenceLaw ν)
        ({sequence | τ sequence ≤ timeBound} ∩ iidBlockEventAfter τ event) =
      (iidSequenceLaw ν) {sequence | τ sequence ≤ timeBound} *
        (iidSequenceLaw ν)
          (Combinatorics.Sequence.blockCoordinates 0 length ⁻¹' event) :=
  iidSequenceLaw_measure_boundedStoppingTime_iidBlockEventAfter_eq_mul
    ν τ hτ timeBound length event hevent

#print axioms BranchProc.ProbabilityTheory.iidSequenceLaw_measure_stoppingTimeCell_inter_blockEvent_eq_mul
#print axioms BranchProc.ProbabilityTheory.iidSequenceLaw_measure_boundedStoppingTime_iidBlockEventAfter_eq_mul
#print axioms BranchProc.ProbabilityTheory.iidSequenceLaw_measure_iidBlockEventAfter_le

#print axioms BranchProc.ProbabilityTheory.indepFun_blockCoordinates_natAdd
#print axioms BranchProc.ProbabilityTheory.iIndepFun_iterate_of_indepFun
#print axioms BranchProc.ProbabilityTheory.identDistrib_iterate
#print axioms BranchProc.ProbabilityTheory.measurable_natStoppingTime
#print axioms BranchProc.ProbabilityTheory.measurable_stoppedShift
#print axioms BranchProc.ProbabilityTheory.iidSequenceLaw_measure_stoppedShift_inter
#print axioms BranchProc.ProbabilityTheory.iidSequenceLaw_map_stoppedShift
#print axioms BranchProc.ProbabilityTheory.indepFun_stoppedMark_stoppedShift
#print axioms BranchProc.ProbabilityTheory.iIndepFun_stoppedCycleMarks
#print axioms BranchProc.ProbabilityTheory.identDistrib_stoppedCycleMark

#print axioms BranchProc.ProbabilityTheory.iidSequenceLaw_measure_prefix_inter_tail_eq_mul
