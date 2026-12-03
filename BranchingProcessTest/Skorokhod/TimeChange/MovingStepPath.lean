/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Cadlag.Skorokhod.Compactness.MovingPartition

public import BranchProc.Topology.Cadlag.Skorokhod.Compactness.CompactRange
public import BranchProc.Topology.Cadlag.Skorokhod.Maps.Range

open BranchProc

@[expose] public section

#print axioms BranchProc.Skorokhod.IsSeparatedPartitionPoints.strictMono
#print axioms BranchProc.Skorokhod.isClosed_setOf_isSeparatedPartitionPoints
#print axioms BranchProc.Skorokhod.isCompact_setOf_isSeparatedPartitionPoints
#print axioms BranchProc.Skorokhod.j1EDist_stepPath_le_ofMatchingPartitions_value
#print axioms BranchProc.Skorokhod.isCompact_setOf_stepPathParameters
#print axioms BranchProc.Skorokhod.stepPathOfParameters
#print axioms BranchProc.Skorokhod.j1EDist_stepPathOfParameters_le
#print axioms BranchProc.Skorokhod.continuous_stepPathOfParameters
#print axioms BranchProc.Skorokhod.isCompact_stepPathOfParameters_image
#print axioms BranchProc.Skorokhod.OscillationPartition.stepApproximation_eq_ofPoints_stepPath
#print axioms BranchProc.Skorokhod.compactRangeMovingPartitionStepPathFamily
#print axioms BranchProc.Skorokhod.isCompact_compactRangeMovingPartitionStepPathFamily
#print axioms BranchProc.Skorokhod.OscillationPartition.stepApproximation_mem_compactRangeMovingPartitionStepPathFamily
#print axioms BranchProc.Skorokhod.totallyBounded_of_uniform_admitsOscillationPartition
#print axioms BranchProc.Skorokhod.isCompact_iff_isComplete_rangeBounded_uniformAdmitsOscillationPartition
#print axioms BranchProc.Skorokhod.isCompact_closure_iff_isComplete_closure_rangeBounded_uniformAdmitsOscillationPartition
#print axioms BranchProc.Skorokhod.j1EDist_forgetRange
#print axioms BranchProc.Skorokhod.isometry_forgetRange
#print axioms BranchProc.Skorokhod.exists_isCompact_superset_of_uniform_admitsOscillationPartition

example {n : ℕ} (hn : 0 < n) {gap : ℝ} (hgap : 0 < gap)
    (range : Set ℝ) (hrange : IsCompact range) :
    IsCompact (Set.range (Skorokhod.stepPathOfParameters hn range hgap)) :=
  Skorokhod.isCompact_stepPathOfParameters_image hn range hrange hgap
