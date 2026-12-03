/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.IID
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.SelectedFamily

namespace BranchProc

/-!
# Branching property of the canonical i.i.d. law

The product construction has a branching property for generation-measurably
chosen families of same-generation roots.  When a chosen family is an actual
population, the same theorem gives the joint law of its fresh descendant
fields.  The statement is about the canonical i.i.d. law, not arbitrary
probability laws on the walk space.

## Public declarations

- `iid_selectedSubtreeStepFieldVector_law` states that for a countable-range,
  generation-measurable, injective family of generation-$n$ roots, the law
  of the selected descendant step-field vector under `iid μ initial` equals
  the original root-indexed product law:
  $\bigl((\mathsf{iid}(\mu,x):\mathrm{Measure}(\mathrm{BranchingWalk}))
  .\mathrm{map}(w\mapsto
  \mathrm{selectedSubtreeStepFieldVector}(chosen,w.\mathrm{step}))\bigr)
  =\mathrm{offspringFieldLaw}_{\kappa}(\mu)$.
-/

open _root_.MeasureTheory

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw offspringFieldLaw_coordinate offspringFieldLaw_independent offspringFieldLaw_mapMarks)

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching

/-- Under the canonical i.i.d. walk law, a countable-range, generation-
measurably selected injective family of roots at one generation has the
original root-indexed product law below it.  An application to an actual
population supplies its realized roots as `chosen`; existence and population
adaptedness remain properties of that choice. -/
theorem iid_selectedSubtreeStepFieldVector_law
    {κ α Mark Position : Type*}
    [MeasurableSpace Mark] [MeasurableSpace Position]
    (μ : Measure (Step α Mark)) (initial : Position)
    [IsProbabilityMeasure μ] (n : ℕ)
    (chosen : RootIndexed.StepField PUnit α Mark →
      κ → PUnit × TreeNode α)
    (hcount : (Set.range chosen).Countable)
    (hfiber : ∀ roots, MeasurableSet[RootIndexed.stepFiltration
      (Root := PUnit) (α := α) (X := Mark) n]
      {field | chosen field = roots})
    (hdepth : ∀ field i, (chosen field i).2.length = n)
    (hinj : ∀ field, Function.Injective (chosen field)) :
    (((iid μ initial : WalkLaw α Mark Position) :
      Measure (BranchingWalk α Mark Position)).map
        (fun walk => RootIndexed.selectedSubtreeStepFieldVector
          chosen walk.step)) =
      RootIndexed.stepFieldLaw (Root := κ) μ := by
  exact RootIndexed.selectedSubtreeStepFieldVector_law_comp
    (((iid μ initial : WalkLaw α Mark Position) :
      Measure (BranchingWalk α Mark Position))) μ
    (fun walk => walk.step) iid_step_measurable
    (iid_stepFieldLaw μ initial) chosen hcount hfiber hdepth hinj

end ProbabilityTheory.BranchingRandomWalk

end
