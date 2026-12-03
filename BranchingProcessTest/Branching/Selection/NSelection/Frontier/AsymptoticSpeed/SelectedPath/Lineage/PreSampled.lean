/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.IndependentSubtreeIntegration
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Lineage
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.StepSelection.SplitTime.Basic
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.StepSelection.SplitTime.BranchingProperty
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.Basic
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.Roots
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.Lineage
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.Abstract.StoppingSubtreeVector.Factorization
public import BranchProc.Probability.Process.HittingTime.Examples.Lookahead

open BranchProc

@[expose] public section

/-!
# Pre-sampled lineage API checks

Every pre-sampled trajectory is fixed on the same root-indexed field before any
trial outcome is used. Its raw split generation `tau` and observable
completion generation `sigma` satisfy `sigma = tau + 1`; `sigma` is a stopping
time for the generation domain flow. The look-ahead examples distinguish this
one-generation visibility fact from a general successor rule for anticipative
times.
-/

#print axioms BranchProc.Combinatorics.Branching.Step.FiniteSelection.firstSelectedSlot_measurable

#print axioms BranchProc.Combinatorics.Branching.Step.FiniteSelection.firstSelectedSlot_mem

#print axioms BranchProc.Combinatorics.Branching.Step.FiniteSelection.splitBy_measurable

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.fixedSubtree_measurable_at

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.growthTrialRootAt_root

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.growthTrialRootAt_depth

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.PreSampledLineages.sigma_isStoppingTime

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.PreSampledLineages.all_sigma_isStoppingTime

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.PreSampledLineages.first_success_within_isStoppingTime

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.PreSampledLineages.successfulWithin_measurable

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.PreSampledLineages.failureWithin_measurable

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.integral_selectedSubtree_observable_abs_on_event

#print axioms
  BranchProc.ProbabilityTheory.Trial.successfulCandidateWithin_measurable

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.growthTrialSuccess_measurable

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.successAtSelectedRoot_measurable

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.growthTrialRootAt_fiber_measurable

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.growthTrialRootAt_selected

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.successTest_measurable

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.completion_isStoppingTime

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.completion_eq_tau_add_trialLength

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.candidatesWithin_measurable

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.integral_selectedSubtree_abs_on_growthTrialFailure_le

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.PreSampledLineages.sigma_eq_tau_add_one

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.integral_disjointRootFamily_abs_on_event

#print axioms
  BranchProc.ProbabilityTheory.Process.HittingTime.Examples.lookahead_time_not_stopping

#print axioms
  BranchProc.ProbabilityTheory.Process.HittingTime.Examples.lookahead_completion_isStoppingTime

#print axioms
  BranchProc.ProbabilityTheory.Process.HittingTime.Examples.delayed_lookahead_completion_not_stopping

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.SplitTime.selectedPopulationSplitCompletion_eq_raw_add_one

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.SplitTime.selectedPopulationSplitCompletion_isStoppingTime

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.SplitTime.selectedPopulationRawSplitTime_not_stopping_of_probability

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.SplitTime.selectedPopulation_firstSplit_parent_card_eq_one

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.SplitTime.selectedPopulation_firstSplit_has_sibling_pair

#print axioms BranchProc.Combinatorics.Branching.Step.FiniteSelection.secondSelectedSlot_measurable

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.continuationChildAt_selected

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.continuationChildAt_sigma_selected

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.continuationChildAt_ne_growthTrialRootAt

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.continuationChildAt_sigma_ne_growthTrialRootAt

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.continuationChildAt_sigma_fiber_measurable

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.sigma_continuationChildSubtree_splitCompletion_isStoppingTime

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.SplitTime.selectedPopulationFirstSplitRoots_fiber_measurable

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.SplitTime.selectedPopulationFirstSplitRoots_depth

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.SplitTime.selectedPopulationFirstSplitRoots_injective_of_finite

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.SplitTime.selectedChildrenAtFirstSplit_measurable

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.stopped_selectedSubtreeStepFieldVector_event_factorization_on_finite

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.stopped_selectedSubtreeStepFieldVector_event_factorization_on_finite

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.sigmaGrowthTrialAndContinuationRoots

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.siblingField_factorization_on_finite

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.SplitTime.selectedPopulation_firstSplit_subtree_vector_factorization
