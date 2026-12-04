/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Independence.CountableChoice
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.AddressFiltration.RootSubset

/-!
# Fresh-step laws at predictably selected addresses

## Public declarations

* `RootIndexed.stepFieldLaw_predictableAddress_map_restrict`: a countably
  ranged address chosen using any inspected coordinate set has the original
  step law on an observed event if its chosen addresses on that event are
  uninspected. This includes inspecting complete other
  roots while keeping the chosen reproduction coordinate fresh.
* `RootIndexed.stepFieldLaw_predictableAddress_map_eq`: the fixed-generation
  specialization, derived from the restricted-law theorem.

The common proof is the model-independent countable-choice law. Neither
statement requires moments or a state-space ordering.
-/

@[expose] public section

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk

open _root_.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris

/-- Predictable selection from uninspected coordinates preserves the step
law on every event determined by the inspected coordinates. -/
theorem RootIndexed.stepFieldLaw_predictableAddress_map_restrict
    {Root α X : Type*} [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (inspected : Set (Root × TreeNode α))
    (chosen : RootIndexed.StepField Root α X → Root × TreeNode α)
    (hcount : (Set.range chosen).Countable)
    (hfiber : ∀ p, MeasurableSet[RootIndexed.stepSpace (X := X) inspected]
      {field | chosen field = p})
    (A : Set (RootIndexed.StepField Root α X))
    (hA : MeasurableSet[RootIndexed.stepSpace (X := X) inspected] A)
    (hfresh : Disjoint inspected (chosen '' A)) :
    ((RootIndexed.stepFieldLaw (Root := Root) μ).restrict A).map
        (fun field => field (chosen field).1 (chosen field).2) =
      RootIndexed.stepFieldLaw (Root := Root) μ A • μ := by
  classical
  let P := RootIndexed.stepFieldLaw (Root := Root) μ
  let S := Set.range chosen
  let : Countable S := hcount
  let eval : S → RootIndexed.StepField Root α X → Step α X :=
    fun p field => field p.1.1 p.1.2
  have heval (p : S) : Measurable (eval p) :=
    (measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)
  let choose : RootIndexed.StepField Root α X → S :=
    fun field => ⟨chosen field, Set.mem_range_self field⟩
  have hind (p : S) (hused : p ∈ choose '' A) :
      Indep (RootIndexed.stepSpace (X := X) inspected)
      (MeasurableSpace.comap (eval p) inferInstance) P := by
    have hpused : p.1 ∈ chosen '' A := by
      obtain ⟨field, hfield, heq⟩ := hused
      exact ⟨field, hfield, congrArg Subtype.val heq⟩
    have hp : p.1 ∉ inspected := fun hi => Set.disjoint_left.mp hfresh hi hpused
    have hi := RootIndexed.stepSpace_independent μ inspected {p.1}
      (Set.disjoint_singleton_right.mpr hp)
    change Indep (RootIndexed.stepSpace (X := X) inspected)
      (RootIndexed.stepCoordinateSpace p.1) (RootIndexed.stepFieldLaw μ)
    simpa only [RootIndexed.stepSpace, iSup_singleton] using hi
  have hlaw (p : S) (_ : p ∈ choose '' A) : P.map (eval p) = μ :=
    RootIndexed.stepFieldLaw_coordinate_marginal μ p.1.1 p.1.2
  have hchoose (p : S) : MeasurableSet[RootIndexed.stepSpace (X := X) inspected]
      {field | choose field = p} := by
    rcases p with ⟨p, hp⟩
    simpa only [choose, Subtype.mk.injEq] using hfiber p
  exact map_countableChoice_restrict_of_indep
    (RootIndexed.stepSpace (X := X) inspected) P μ (RootIndexed.stepSpace_le inspected) eval heval
    choose (Set.to_countable _) hchoose A hA hind hlaw

/-- A generation-measurable choice of an address at depth `n` reads a fresh
step with the original law. This is the unrestricted-event specialization
of the general inspected-coordinate theorem. -/
theorem RootIndexed.stepFieldLaw_predictableAddress_map_eq
    {Root α X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (chosen : RootIndexed.StepField Root α X → Root × TreeNode α)
    (hfiber : ∀ p, MeasurableSet[
      RootIndexed.stepFiltration (Root := Root) (α := α) (X := X) n]
        {field | chosen field = p})
    (hdepth : ∀ field, (chosen field).2.length = n)
    (hcount : (Set.range chosen).Countable) :
    (RootIndexed.stepFieldLaw (Root := Root) μ).map
      (fun field => field (chosen field).1 (chosen field).2) = μ := by
  let inspected : Set (Root × TreeNode α) := {p | p.2.length < n}
  have hspace : RootIndexed.stepSpace (X := X) inspected =
      RootIndexed.stepFiltration (Root := Root) (α := α) (X := X) n := by
    exact (RootIndexed.stepGenerationSpace_eq_coordinate_iSup n).symm
  have hfiber' (p) : MeasurableSet[RootIndexed.stepSpace (X := X) inspected]
      {field | chosen field = p} := by
    rw [hspace]
    exact hfiber p
  have hfresh : Disjoint inspected (Set.range chosen) := by
    refine Set.disjoint_left.mpr ?_
    rintro p hp ⟨field, rfl⟩
    have hlt : (chosen field).2.length < n := hp
    simp only [hdepth field, lt_self_iff_false] at hlt
  have hi := RootIndexed.stepFieldLaw_predictableAddress_map_restrict
    μ inspected chosen hcount hfiber' Set.univ MeasurableSet.univ
    (by simpa only [Set.image_univ] using hfresh)
  simpa only [Measure.restrict_univ, measure_univ, one_smul] using hi

end BranchProc.ProbabilityTheory.BranchingRandomWalk
