/-
Copyright (c) 2026 WANG Yiyang.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Combinatorics.BranchingWalk.Step.Map
public import BranchProc.Probability.BranchingProcess.Offspring.Law

namespace BranchProc

/-!
# Mark maps of single offspring configurations

A measurable transformation of child marks acts slotwise on a configuration
law. Compatibility with the independently sampled configuration field is
proved in `Offspring/FieldLaw.lean`.

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.mapMarks`:
  for a measurable map $f : M\to M'$, the transformed configuration law is
  the pushforward of the original law by the slotwise map,
  $\mu.mapMarks(f)=\mu.map(\operatorname{Step.map}(f))$.
- `BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.mapMarks_toMeasure`:
  the underlying measure of `mapMarks` is that same pushforward measure.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw
open _root_.ProbabilityTheory

open _root_.MeasureTheory

/-- Push an offspring configuration law forward by a measurable map of child
marks. Slot labels and the presence or absence of each child are preserved. -/
noncomputable def mapMarks {ι Mark Mark' : Type*}
    [MeasurableSpace Mark] [MeasurableSpace Mark']
    (μ : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ι Mark)
    (f : Mark → Mark') (_hf : Measurable f) :
    ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ι Mark' :=
  μ.map (Combinatorics.Branching.Step.map f)

@[simp] theorem mapMarks_toMeasure {ι Mark Mark' : Type*}
    [MeasurableSpace Mark] [MeasurableSpace Mark']
    (μ : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ι Mark)
    (f : Mark → Mark') (hf : Measurable f) :
    (μ.mapMarks f hf : Measure (Combinatorics.Branching.Step ι Mark')) =
      (μ : Measure (Combinatorics.Branching.Step ι Mark)).map
        (Combinatorics.Branching.Step.map f) := rfl

end ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw

end
