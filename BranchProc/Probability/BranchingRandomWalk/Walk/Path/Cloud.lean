/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Walk.Path.Position
public import BranchProc.Probability.Process.RandomWalk.Kernel.Basic

namespace BranchProc

/-!
# Random-walk paths in branching clouds

This file closes the probability-level square between the four views of a
single-lineage walk:

* the increment path;
* displacement along the unique tree address;
* position in the associated generation cloud;
* the iterated increment kernel.

The equalities are stated for an abstract additive position space. Lineage
presence is recorded separately by `RandomWalk.process`; the cloud formula
below reads the position attached to the unique address of an everywhere-
present increment realization.

## Public declarations

- `discreteTimeCloud_position_ofIncrements` identifies the generation-$n$
  cloud position with the initial value plus the first $n$ increments.
- `discreteTimeCloud_displacement_ofIncrements` identifies the corresponding
  tree displacement with the additive-path partial sum $S_n$.
- `measurable_discreteTimeCloud_position_ofIncrements` proves measurability
  of that position as a function of the increment sequence.
- `iidSequenceLaw_map_discreteTimeCloud_position` identifies its law under
  IID increments with the $n$-step iterate of the increment kernel.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

namespace ProbabilityTheory.BranchingRandomWalk.RandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Branching.Walk
open _root_.BranchProc.ProbabilityTheory.RandomWalk

variable {E : Type*} [AddCommMonoid E]

/-- The generation-cloud position of an increment realization is its initial
position plus the corresponding partial sum.  In particular, its displacement
term is the same `displaceWith` used by every branching walk. -/
theorem discreteTimeCloud_position_ofIncrements
    (initial : E) (increment : ℕ → E) (n : ℕ) :
      (Cloud.discreteTimeCloud_ofBranchingWalk id
        (Walk.ofIncrements initial increment)).position
        PUnit.unit (Walk.lineNode n) =
      AdditivePath.fromIncrements initial increment n := by
  exact Walk.discreteTimeCloud_position_lineNode_eq_fromIncrements
    id initial increment n

/-- Equivalently, the displacement part of the cloud position is the partial
sum before the initial position is added. -/
theorem discreteTimeCloud_displacement_ofIncrements
    (initial : E) (increment : ℕ → E) (n : ℕ) :
    displaceWith id
        ((Walk.ofIncrements initial increment).step PUnit.unit) []
        (Walk.lineNode n) = AdditivePath.displacement n increment := by
  exact Walk.displaceWith_lineNode_eq_displacement id increment n

/-- Reading a fixed generation-cloud coordinate from an increment path is a
measurable random variable. -/
theorem measurable_discreteTimeCloud_position_ofIncrements
    [MeasurableSpace E] [MeasurableAdd₂ E] (initial : E) (n : ℕ) :
    Measurable (fun increment : ℕ → E =>
      (Cloud.discreteTimeCloud_ofBranchingWalk id
          (Walk.ofIncrements initial increment)).position
          PUnit.unit (Walk.lineNode n)) := by
  rw [show (fun increment : ℕ → E =>
      (Cloud.discreteTimeCloud_ofBranchingWalk id
          (Walk.ofIncrements initial increment)).position
          PUnit.unit (Walk.lineNode n)) =
      fun increment => initial + AdditivePath.displacement n increment by
    funext increment
    exact discreteTimeCloud_position_ofIncrements initial increment n]
  exact measurable_const.add (displacement_measurable n)

/-- Under IID increments, the law of a generation-cloud position is the
`n`-step law of the increment kernel.  Thus the cloud/displacement description
and the Chapman--Kolmogorov description are literally the same random walk. -/
theorem iidSequenceLaw_map_discreteTimeCloud_position
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSingletonClass E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (initial : E) (n : ℕ) :
    (iidSequenceLaw ν).map (fun increment : ℕ → E =>
      (Cloud.discreteTimeCloud_ofBranchingWalk id
          (Walk.ofIncrements initial increment)).position
          PUnit.unit (Walk.lineNode n)) =
      (incrementKernel ν ^ n) initial := by
  rw [show (fun increment : ℕ → E =>
      (Cloud.discreteTimeCloud_ofBranchingWalk id
          (Walk.ofIncrements initial increment)).position
          PUnit.unit (Walk.lineNode n)) =
      fun increment => initial + AdditivePath.displacement n increment by
    funext increment
    exact discreteTimeCloud_position_ofIncrements initial increment n]
  exact iidSequenceLaw_map_fromIncrements ν n initial

end ProbabilityTheory.BranchingRandomWalk.RandomWalk
