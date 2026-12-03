module

public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.Process

open BranchProc

@[expose] public section

/-!
# Source-derived stable process existence audit

The construction theorem takes scalar attraction and path-law tightness as
inputs; it does not assume a pre-existing stable Lévy process.
-/

#print axioms
  BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_stableLevyProcess_of_tightSource
