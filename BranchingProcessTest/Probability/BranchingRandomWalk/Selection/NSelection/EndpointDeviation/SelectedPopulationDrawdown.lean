/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Drawdown.Population

@[expose] public section
/-!
# Axiom audit for the selected-population drawdown transfer

The transfer below covers the no-large-drawdown endpoint event at a fixed
generation.  It does not include the large-drawdown union term in (4.16).
-/

#print axioms
  ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.firstNSelectedPopulation_measurable

#print axioms
  ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.measurableSet_firstNSelectedNoLargeDropEndpointBelow

#print axioms
  ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.firstNSelectedPopulation_depth

#print axioms
  ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.firstNSelectedPopulation_surviveAlong

#print axioms
  ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.firstNSelectedNoLargeDropEndpointBelow_subset_roots

#print axioms
  ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.measure_firstNSelectedNoLargeDropEndpointBelow_le
