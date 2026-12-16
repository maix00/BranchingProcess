/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.Basic
public import BranchProc.Combinatorics.BranchingWalk.Step.Map

/-!
# Product offspring laws under measurable step transformations

## Public declarations

* `stepFieldLaw_mapSteps`: The image of the product offspring law under a common measurable step map is the product of the image law.
-/

@[expose] public section
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open MeasureTheory ProbabilityTheory
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
/-- Independent offspring laws are preserved by a common measurable transformation
of each offspring configuration, including finite-slot thinning. -/
theorem stepFieldLaw_mapSteps {Root α X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (F : Step α X → Step α Y) (hF : Measurable F)
    [IsProbabilityMeasure (μ.map F)] :
    (RootIndexed.stepFieldLaw (Root:=Root) μ).map
      (fun ω : RootIndexed.StepField Root α X => fun r u => F (ω r u)) =
      RootIndexed.stepFieldLaw (Root:=Root) (μ.map F) := by
  unfold RootIndexed.stepFieldLaw
  rw [Measure.infinitePi_map_pi (f := fun (_ : Root) (ω : BranchProc.Combinatorics.Branching.StepField α X) u => F (ω u)) _ (fun _ => Measurable.of_eval fun u => hF.comp (measurable_pi_apply u))]
  congr 1
  funext r
  unfold BranchingProcess.offspringFieldLaw
  exact Measure.infinitePi_map_pi _ (fun _ => hF)
end BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
