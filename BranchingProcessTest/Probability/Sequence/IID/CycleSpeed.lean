/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import BranchProc.Probability.Sequence.IID.Blocks.SpeedComparison

/-!
# Random cycle speed comparison axiom audit

The time clock can depend on rewards. Only its positive limiting mean is
required by the general entries. The IID-duration and fixed-length entries
are specializations of that one proof; none adds joint clock/reward independence.
-/

#print axioms BranchProc.ProbabilityTheory.expectedCycleMean_le_limit_of_cycleLowerBound
#print axioms BranchProc.ProbabilityTheory.limit_le_expectedCycleMean_of_cycleUpperBound
#print axioms BranchProc.ProbabilityTheory.expectedCycleReward_div_meanDuration_le_limit
#print axioms BranchProc.ProbabilityTheory.limit_le_expectedCycleReward_div_meanDuration
#print axioms BranchProc.ProbabilityTheory.limit_le_expectedBlockMean_of_blockUpperBound
#print axioms BranchProc.ProbabilityTheory.expectedBlockMean_le_limit_of_blockLowerBound
