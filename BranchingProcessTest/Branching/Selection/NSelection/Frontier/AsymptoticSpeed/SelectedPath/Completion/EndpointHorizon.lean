module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.Completion.Horizon

open BranchProc

@[expose] public section

/-!
# Axiom audit for the restart endpoint at a random horizon
-/

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.Completion.timePositionFreshField_jointLaw_on_finite

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.Completion.randomHorizonObservable_law_on_finite
