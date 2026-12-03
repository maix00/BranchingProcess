/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.StepSelection.SplitSchedule.Definition.Roots
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.SelectedFamily

namespace BranchProc

@[expose] public section

/-!
# Fresh fields obtained from successful split trials

The roots selected from the first successful fixed-age trial determine a
new finite root-indexed step field.  Its complete product law and its
independence from the generation domain flow follow from the abstract
selected-subtree theorem.
## Public declarations

The roots from the first successful trial define a fresh field with the full
product law, independent of the first \(d\) generations:

\[\operatorname{Law}(\operatorname{freshField})
  =\operatorname{stepFieldLaw}_{\mathrm{Fin}(N)}(\mu),\qquad
  \operatorname{freshField}\perp\mathcal F_d.\]

* `freshField` restricts the original pre-sampled field to roots selected by
  the first successful fixed-age trial.
* `freshField_law` gives this field the original product law, and
  `freshField_independent` proves its independence from the filtration of the
  first `duration` generations.
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.ProbabilityTheory
namespace RootIndexed
open _root_.ProbabilityTheory
namespace Selection.Stepwise
open _root_.ProbabilityTheory
namespace SplitSchedule
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching

/-- The descendant fields below the roots supplied by the first successful
split trial. -/
noncomputable def freshField
    {Root α X : Type*} [LinearOrder (TreeNode α)]
    (N : ℕ) (R : Step.FiniteSelection α X)
    (root : ℕ → Root) (duration target : ℕ)
    (fallback : Fin N → Root × TreeNode α)
    (ω : RootIndexed.StepField Root α X) :
    RootIndexed.StepField (Fin N) α X :=
  RootIndexed.selectedSubtreeStepFieldVector
    (roots N R root duration target fallback) ω

/-- A successful-trial fresh field has the full `Fin N`-rooted product law.
The fallback hypotheses totalize the selector on the no-success event; they
are automatic once a suitable deterministic same-generation family is
provided. -/
theorem freshField_law
    {Root α X : Type*} [Countable α] [MeasurableSpace X]
    [LinearOrder (TreeNode α)]
    (N : ℕ) (R : Step.FiniteSelection α X) (hR : Measurable R.select)
    (root : ℕ → Root) (duration target : ℕ)
    (fallback : Fin N → Root × TreeNode α)
    (hfallbackDepth : ∀ i, (fallback i).2.length = duration)
    (hfallbackInjective : Function.Injective fallback)
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ] :
    (RootIndexed.stepFieldLaw (Root := Root) μ).map
        (freshField N R root duration target fallback) =
      RootIndexed.stepFieldLaw (Root := Fin N) μ := by
  exact RootIndexed.selectedSubtreeStepFieldVector_law μ
    (roots N R root duration target fallback)
    (roots_range_countable N R root duration target fallback)
    (roots_fiber_adapted N R hR root duration target fallback)
    (roots_depth N R root duration target fallback hfallbackDepth)
    (roots_injective N R root duration target fallback hfallbackInjective)

/-- The successful-trial fresh field is independent of the generation
domain flow that selected its roots. -/
theorem freshField_independent
    {Root α X : Type*} [Countable α] [MeasurableSpace X]
    [LinearOrder (TreeNode α)]
    (N : ℕ) (R : Step.FiniteSelection α X) (hR : Measurable R.select)
    (root : ℕ → Root) (duration target : ℕ)
    (fallback : Fin N → Root × TreeNode α)
    (hfallbackDepth : ∀ i, (fallback i).2.length = duration)
    (hfallbackInjective : Function.Injective fallback)
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ] :
    Indep (RootIndexed.stepFiltration
      (Root := Root) (α := α) (X := X) duration)
      (MeasurableSpace.comap
        (freshField N R root duration target fallback) inferInstance)
      (RootIndexed.stepFieldLaw (Root := Root) μ) := by
  exact RootIndexed.selectedSubtreeStepFieldVector_independent μ
    (roots N R root duration target fallback)
    (roots_range_countable N R root duration target fallback)
    (roots_fiber_adapted N R hR root duration target fallback)
    (roots_depth N R root duration target fallback hfallbackDepth)
    (roots_injective N R root duration target fallback hfallbackInjective)

end SplitSchedule
end Selection.Stepwise
end RootIndexed
end ProbabilityTheory.BranchingRandomWalk
