module

import BranchProc.Analysis.Asymptotics.Scale.Inverse.ExactRoots
import BranchProc.Probability.Distributions.Stable.Gaussian.Norming
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.UnitClock
import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.LongTime

open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.NNReal

-- Small-cutoff negligibility requires neither a globally finite measure nor
-- atomlessness: Lebesgue measure and a Dirac mass are both admitted.
#check BranchProc.ProbabilityTheory.tendsto_truncatedSecondMoment_div_sq_zero (μ := volume)
#check BranchProc.ProbabilityTheory.tendsto_truncatedSecondMoment_div_sq_zero (μ := Measure.dirac 0)

-- The obstruction covers arbitrary positive variance, not only one convention.
#check BranchProc.ProbabilityTheory.gaussianReal_sInf_scaleTime_fiber_tendsto_zero
  (α := 2) 0 (2 : ℝ≥0) (by norm_num)
#check BranchProc.ProbabilityTheory.not_gaussianReal_attraction_along_sInf_scaleTime_fiber
  (ν := _root_.ProbabilityTheory.gaussianReal 0 1) 1 (by norm_num)

-- The unit original-clock construction includes index one without an extra
-- sine centering or moment hypothesis.
#check BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.exists_unitClock_attraction (α := 1)

#print axioms BranchProc.Asymptotics.tendsto_sInf_pos_fiber_zero_of_tendsto_zero_right
#print axioms BranchProc.ProbabilityTheory.continuousOn_truncatedSecondMoment
#print axioms BranchProc.ProbabilityTheory.tendsto_truncatedSecondMoment_div_sq_zero
#print axioms BranchProc.ProbabilityTheory.truncatedSecondMoment_pos_iff
#print axioms BranchProc.ProbabilityTheory.stableScaleTime_tendsto_atTop_zero_right
#print axioms BranchProc.ProbabilityTheory.continuousOn_stableScaleTime_pos
#print axioms BranchProc.ProbabilityTheory.gaussianReal_sInf_scaleTime_fiber_tendsto_zero
#print axioms BranchProc.ProbabilityTheory.not_gaussianReal_attraction_along_sInf_scaleTime_fiber
#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.exists_unitClock_attraction
#print axioms BranchProc.ProbabilityTheory.HasStableProcessEscapeRate.centeredCorridor
#print axioms BranchProc.ProbabilityTheory.IsStableLevyProcess.tendsto_log_fullCorridor_div_time
#print axioms BranchProc.ProbabilityTheory.IsStableLevyProcess.tendsto_log_closedCorridor_div_time
