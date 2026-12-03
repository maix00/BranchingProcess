/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Step.Presentation.Basic

namespace BranchProc

/-!
# Constructors for random branching steps

This file supplies generic constructors from coordinate random variables.  It
does not impose a distribution on those coordinates.

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.StepPresentation.full`: constructs
  an everywhere-present random step from measurable coordinates
  $D_i:\Omega\to X$.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.StepPresentation.full_present`,
  `StepPresentation.full_displace`, and `StepPresentation.full_apply`: the
  constructor has presence `true`, displacement $D_i$, and assembled value
  $\operatorname{some}(D_i(\omega))$ at each slot.

-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

/-- Assemble an everywhere-present random step from an indexed family of
measurable displacement random variables. -/
def StepPresentation.full
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (D : ι → Ω → X) (hD : ∀ i, Measurable (D i)) : StepPresentation Ω ι X where
  present _ _ := true
  measurable_present _ := measurable_const
  displace := D
  measurable_displace := hD

@[simp] theorem StepPresentation.full_present
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (D : ι → Ω → X) (hD : ∀ i, Measurable (D i))
    (i : ι) (ω : Ω) :
    (StepPresentation.full D hD).present i ω = true := rfl

@[simp] theorem StepPresentation.full_displace
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (D : ι → Ω → X) (hD : ∀ i, Measurable (D i))
    (i : ι) :
    (StepPresentation.full D hD).displace i = D i := rfl

@[simp] theorem StepPresentation.full_apply
    {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (D : ι → Ω → X) (hD : ∀ i, Measurable (D i))
    (ω : Ω) (i : ι) :
    StepPresentation.full D hD ω i = some (D i ω) := by
  simp [StepPresentation.toFun]

end ProbabilityTheory.BranchingRandomWalk
