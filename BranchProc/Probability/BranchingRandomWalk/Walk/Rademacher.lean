/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Rademacher.Basic
public import BranchProc.Probability.BranchingRandomWalk.Walk.Basic

namespace BranchProc

/-!
# The Rademacher walk as a singleton-slot branching walk

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RandomWalk.rademacher`: the walk
  obtained by mapping an IID sequence with the symmetric law on \(\{-1,1\}\)
  to its partial-sum path.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RandomWalk.rademacher_law`: identifies
  the path law with the image of that IID sequence under `Walk.ofIncrements`.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RandomWalk.rademacher_isIncrementPathRealization`:
  realizes the walk from its independent Rademacher increments.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RandomWalk.rademacher_survivesForever`:
  the singleton-slot branching walk survives at every generation.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RandomWalk.process_ofIncrements_eq_partialSum`:
  identifies the process generated from increments with their partial sums.

This module connects the process-level Rademacher increment law to the
singleton-slot branching-walk law.
-/

open _root_.MeasureTheory

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.RandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching
open ProbabilityTheory.RandomWalk

/-- The everywhere-present random walk with IID Rademacher increments. -/
noncomputable def rademacher (initial : ℝ) : RandomWalk ℝ ℝ :=
  ofIncrementLaw initial (iidSequenceLaw rademacherMeasure)

@[simp]
theorem rademacher_law (initial : ℝ) :
    (rademacher initial).law =
      (iidSequenceLaw rademacherMeasure).map
        (Walk.ofIncrements initial) := rfl

/-- The Rademacher random walk is realized by an increment path. -/
theorem rademacher_isIncrementPathRealization (initial : ℝ) :
    IsIncrementPathRealization (rademacher initial) :=
  isIncrementPathRealization_ofIncrementLaw initial
    (iidSequenceLaw rademacherMeasure)

/-- Hence the canonical Rademacher random walk survives forever. -/
theorem rademacher_survivesForever (initial : ℝ) :
    SurvivesForever (rademacher initial) :=
  survivesForever_ofIncrementLaw initial
    (iidSequenceLaw rademacherMeasure)

/-- Along an increment realization, the process position is the project's
usual partial sum added to the initial position. -/
theorem process_ofIncrements_eq_partialSum
    (initial : ℝ) (increment : ℕ → ℝ) (n : ℕ) :
    process id n (Combinatorics.Branching.Walk.ofIncrements initial increment) =
      some (initial + AdditivePath.displacement n increment) := by
  exact ProbabilityTheory.BranchingRandomWalk.RandomWalk.process_ofIncrements
    (d := id) initial increment n


end ProbabilityTheory.BranchingRandomWalk.RandomWalk

end
