/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Conditioned.Transition.Event

open BranchProc
open _root_.MeasureTheory _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Conditioned

@[expose] public section

example (n : ℕ) (width : ℝ) : MeasurableSet (nonnegativeTransitionEvent n width) :=
  measurableSet_nonnegativeTransitionEvent n width

#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Conditioned.measurableSet_nonnegativeTransitionEvent
