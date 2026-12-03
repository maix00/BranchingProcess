module

import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.Lemmas.Expectation

open BranchProc

/-!
# Axiom audit for the integrated causal selected-path bound

The estimate is conditional on one-step first integrability and almost-sure
ordering/nonemptiness along the finite selected path. It concerns the causal
selected path and does not identify it with the retrospectively restarted endpoint.
-/

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.Lemmas.integral_positivePart_le
