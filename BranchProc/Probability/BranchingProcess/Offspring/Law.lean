/-
Copyright (c) 2026 WANG Yiyang.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Combinatorics.BranchingWalk.Step.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace BranchProc

/-!
# Offspring configuration laws

A configuration law is a probability measure on complete optional child-slot
configurations. The mark type is a parameter: `PUnit` gives an unmarked slot
configuration, while a spatial mark type retains the marks attached to
children. Optional slots allow a configuration with no children and preserve
slot labels.

## Public declarations

- `ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ι Mark`:
  the probability-measure type
  `ProbabilityMeasure (Combinatorics.Branching.Step ι Mark)` for one offspring
  configuration with slot type `ι` and child-mark type `Mark`.
  Thus
  \[
  \operatorname{OffspringConfigurationLaw}(\iota,M)
  \coloneqq \operatorname{ProbabilityMeasure}
  (\operatorname{Branching.Step}(\iota,M)).
  \]
-/

@[expose] public section

open _root_.MeasureTheory

namespace ProbabilityTheory.BranchingProcess
open _root_.ProbabilityTheory

/-- A probability law for one complete offspring configuration, retaining its
slot labels and the marks of present children. -/
abbrev OffspringConfigurationLaw (ι Mark : Type*) [MeasurableSpace Mark] :=
  ProbabilityMeasure (Combinatorics.Branching.Step ι Mark)

end ProbabilityTheory.BranchingProcess

end
