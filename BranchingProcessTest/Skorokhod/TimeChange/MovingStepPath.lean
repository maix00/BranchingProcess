/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Topology.Cadlag.Skorokhod.Compactness.MovingPartition

public import Topology.Cadlag.Skorokhod.Compactness.CompactRange
public import Topology.Cadlag.Skorokhod.Maps.Range

@[expose] public section

#print axioms Skorokhod.IsSeparatedPartitionPoints.strictMono
#print axioms Skorokhod.isClosed_setOf_isSeparatedPartitionPoints
#print axioms Skorokhod.isCompact_setOf_isSeparatedPartitionPoints
#print axioms Skorokhod.j1EDist_stepPath_le_ofMatchingPartitions_value
#print axioms Skorokhod.isCompact_setOf_stepPathParameters
#print axioms Skorokhod.stepPathOfParameters
#print axioms Skorokhod.j1EDist_stepPathOfParameters_le
#print axioms Skorokhod.continuous_stepPathOfParameters
#print axioms Skorokhod.isCompact_stepPathOfParameters_image
#print axioms Skorokhod.OscillationPartition.stepApproximation_eq_ofPoints_stepPath
#print axioms Skorokhod.compactRangeMovingPartitionStepPathFamily
#print axioms Skorokhod.isCompact_compactRangeMovingPartitionStepPathFamily
#print axioms Skorokhod.OscillationPartition.stepApproximation_mem_compactRangeMovingPartitionStepPathFamily
#print axioms Skorokhod.totallyBounded_of_uniform_admitsOscillationPartition
#print axioms Skorokhod.isCompact_iff_isComplete_rangeBounded_uniformAdmitsOscillationPartition
#print axioms Skorokhod.isCompact_closure_iff_isComplete_closure_rangeBounded_uniformAdmitsOscillationPartition
#print axioms Skorokhod.j1EDist_forgetRange
#print axioms Skorokhod.isometry_forgetRange
#print axioms Skorokhod.exists_isCompact_superset_of_uniform_admitsOscillationPartition

example {n : ℕ} (hn : 0 < n) {gap : ℝ} (hgap : 0 < gap)
    (range : Set ℝ) (hrange : IsCompact range) :
    IsCompact (Set.range (Skorokhod.stepPathOfParameters hn range hgap)) :=
  Skorokhod.isCompact_stepPathOfParameters_image hn range hrange hgap
