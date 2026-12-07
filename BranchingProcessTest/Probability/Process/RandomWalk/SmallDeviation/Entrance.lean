/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Entrance.Measurability

open BranchProc
open _root_.MeasureTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Entrance

@[expose] public section

example (n : ℕ) (width drift start : ℝ) :
    MeasurableSet[sequencePrefixFiltration (E := ℝ) n]
      (movingCorridorEvent n width drift start) :=
  measurableSet_movingCorridorEvent n width drift start

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Entrance.measurableSet_movingCorridorEvent
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Entrance.measurableSet_robustMovingTransitionEvent
