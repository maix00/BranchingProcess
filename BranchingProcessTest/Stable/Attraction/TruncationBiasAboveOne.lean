/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Tightness.BlockTail
public import BranchProc.Probability.Distributions.Moments.TailIntegrability

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable

#print axioms BranchProc.ProbabilityTheory.integrableOn_twoSidedTail_of_integrable_abs
#print axioms BranchProc.ProbabilityTheory.integral_indicator_abs_eq_radius_mul_tail_add_tailIntegral
#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.IsStableNorming.tendsto_nat_mul_discardedAbsFirstMoment_div_normalization_of_regularlyVaryingTail
#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.eventually_truncatedIncrementBias_le_of_stableNorming_of_index_gt_one
#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.eventually_measure_blockPrefixExceedance_le_of_stableNorming_of_index_gt_one
