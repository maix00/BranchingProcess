module

import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Speed
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.InitialPopulation.Speed.Variational
import BranchProc.Probability.BranchingRandomWalk.Population.Processes.StepSelection.Growth
import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.StableBounds

-- Raw child labels are not restricted to natural numbers, and no measurable
-- structure on those labels is an input to the public stable-speed theorem.
#check BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_speeds_with_rawClock_limit (ι := Bool)
#check BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier.exists_eventually_largeTime_survival_bounds (ι := ℤ)
-- The index-one specialization retains exactly the uncentered scalar domain
-- of attraction, not an extra sine/truncated-mean centering assumption.
section
variable {E : Type*} [MeasurableSpace E]
  (L : BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw Bool ℕ E)
  [MeasureTheory.IsProbabilityMeasure L.raw]
#check BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_speeds_with_rawClock_limit L (α := 1)
-- The non-Gaussian finite-mean index uses the same public speed theorem;
-- no extra derivative, finite variance or terminal-modulus input is exposed.
#check BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_speeds_with_rawClock_limit L (α := (3/2 : ℝ))
end

#print axioms BranchProc.ProbabilityTheory.StableScaleTime.exists_eventually_le_square
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.exists_bounded_supercritical_growth
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier.exists_eventually_survival_bounds
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier.exists_eventually_largeTime_survival_bounds
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.measure_endpoint_excess_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.integral_negative_endpoint_le_log
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.speed_ge_of_endpoint_probability
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.mean_mark_div_mean_duration_le_slope_add_failure_cost
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.relativeSpinalWeight_tail_integral_sortedPotentialImage
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.noCrossing
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.measurableSet_noCrossing
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_stretchedExponential_noCrossing_bound
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_stretchedExponential_noCrossing_bound_any_deadline
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_polynomial_selected_endpoint_bound
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_speeds_with_lower_rawClock_rate
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_speeds_with_upper_rawClock_rate
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_speeds_with_rawClock_limit

-- The positive-horizon supremum formula also permits non-natural raw slots;
-- stable attraction, a reproductive tail and supercriticality are not inputs.
#check BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.speed_eq_sSup_normalizedEndpointMean (ι := Bool)
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.speed_eq_sSup_normalizedEndpointMean
