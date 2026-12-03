/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Step.Generation.Update
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Field.Basic

namespace BranchProc

/-!
# Measurability of generation-local step-field updates

The deterministic update is coordinatewise.  Consequently an update of one
address depth is measurable whenever its replacement and fallback fields are
measurable; no countability assumption on roots or child slots is involved.

At a root \(r\) and address \(u\), the generation-\(n\) update is

\[\operatorname{updateGeneration}(n,R,F)(r,u)=
  \begin{cases}R(r,u),&|u|=n,\\F(r,u),&|u|\ne n.\end{cases}\]

Thus coordinatewise measurable replacement and fallback fields yield a
measurable updated field.

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.StepField.updateGeneration_measurable`:
  replacing one generation of a random root-indexed step field by a measurable
  field and retaining a measurable fallback produces a measurable field.

-/

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk

open _root_.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching

namespace RootIndexed.StepField

/-- A generation-local update of two measurable random root-indexed fields is
measurable as a complete root-indexed field. -/
theorem updateGeneration_measurable
    {Ω Root α X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (n : ℕ)
    (replacement fallback : Ω → RootIndexed.StepField Root α X)
    (hreplacement : Measurable replacement)
    (hfallback : Measurable fallback) :
    Measurable fun ω =>
      Combinatorics.Branching.RootIndexed.StepField.updateGeneration n
        (replacement ω) (fallback ω) := by
  apply measurable_pi_iff.mpr
  intro r
  apply measurable_pi_iff.mpr
  intro u
  by_cases hu : u.length = n
  · simp only [Combinatorics.Branching.RootIndexed.StepField.updateGeneration,
      Combinatorics.Branching.StepField.updateGeneration, hu, ↓reduceIte]
    fun_prop
  · simp only [Combinatorics.Branching.RootIndexed.StepField.updateGeneration,
      Combinatorics.Branching.StepField.updateGeneration, hu, ↓reduceIte]
    fun_prop

end RootIndexed.StepField

end ProbabilityTheory.BranchingRandomWalk
