module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Basic

open BranchProc

@[expose] public section
/-!
# Axiom audit for the finite-horizon Aïdékon--Hu endpoint estimate

The endpoint event is split pathwise using selected-population ancestor
closure, then estimated by the existing large-drawdown and one-root
many-to-one bounds.
-/

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.measurableSet_firstNSelectedEndpointBelow

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.firstNSelectedEndpointBelow_subset_rawFirstNSelectedLargeDrop_union_noLargeDrop

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.measure_firstNSelectedEndpointBelow_le_of_drawdown
