/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Basic.BranchingWalk
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace BranchProc

/-!
# Laws on branching-walk sample spaces

`WalkLaw` is an arbitrary probability law on the space of branching walks.
It records no independence or homogeneity property; those belong to specific
constructions such as `iid`.

## Public declarations

- `WalkLaw α Mark Position` is the type of probability measures on
  `BranchingWalk α Mark Position`; it imposes no independence or branching
  assumptions.
  In symbols,
  \[
  \operatorname{WalkLaw}(\alpha,\mathrm{Mark},\mathrm{Position})
  \coloneqq \operatorname{ProbabilityMeasure}
  (\operatorname{BranchingWalk}(\alpha,\mathrm{Mark},\mathrm{Position})).
  \]
-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

/-- An arbitrary probability law on branching-walk realizations.  This is an
alias for mathlib's probability-measure subtype and carries no branching
property by itself. -/
abbrev WalkLaw (α Mark Position : Type*)
    [MeasurableSpace Mark] [MeasurableSpace Position] :=
  MeasureTheory.ProbabilityMeasure
    (Combinatorics.Branching.BranchingWalk α Mark Position)

end ProbabilityTheory.BranchingRandomWalk

end
