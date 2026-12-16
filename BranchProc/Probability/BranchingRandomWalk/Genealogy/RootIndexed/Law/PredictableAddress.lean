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

/-- Reproduction observations chosen predictably from each successive generation
are independent and have the original reproduction law. -/
theorem RootIndexed.iIndepFun_predictable_generation_steps
    {Root α X : Type*} [Countable Root] [Countable α] [MeasurableSpace X]
    (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (chosen : ℕ → RootIndexed.StepField Root α X → Root × TreeNode α)
    (hfiber : ∀ n p, MeasurableSet[RootIndexed.stepFiltration (Root := Root) (α := α) (X := X) n]
      {ω | chosen n ω = p})
    (hdepth : ∀ n ω, (chosen n ω).2.length = n) :
    let Y := fun n ω => ω (chosen n ω).1 (chosen n ω).2
    iIndepFun Y (RootIndexed.stepFieldLaw (Root := Root) μ) ∧
      ∀ n, (RootIndexed.stepFieldLaw (Root := Root) μ).map (Y n) = μ := by
  classical
  dsimp only
  let Ω := RootIndexed.StepField Root α X
  let P := RootIndexed.stepFieldLaw (Root := Root) μ
  let Y := fun n (ω : Ω) => ω (chosen n ω).1 (chosen n ω).2
  have hY (n : ℕ) : @Measurable Ω (Step α X) (RootIndexed.stepFiltration (Root := Root) (α := α) (X := X) (n+1)) _ (Y n) := by
    intro B hB
    let D := {p : Root × TreeNode α // p.2.length = n}
    have heq : (Y n) ⁻¹' B = ⋃ p : D, {ω | chosen n ω = p.1} ∩ (fun ω : Ω => ω p.1.1 p.1.2) ⁻¹' B := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff ]
      constructor
      · intro hω
        exact ⟨⟨chosen n ω,hdepth n ω⟩,rfl,hω⟩
      · rintro ⟨p,hp,hB'⟩
        change chosen n ω = p.1 at hp
        change ω (chosen n ω).1 (chosen n ω).2 ∈ B
        rw [hp]
        exact hB'
    rw [heq]
    apply MeasurableSet.iUnion
    intro p
    exact ((RootIndexed.stepFiltration (Root := Root) (α := α) (X := X)).mono (Nat.le_succ n) _ (hfiber n p.1)).inter
      (RootIndexed.step_measurable p.1.1 p.1.2 (show p.1.2.length < n+1 by rw [p.2]; omega) hB)
  have hlaw (n : ℕ) : P.map (Y n) = μ :=
    RootIndexed.stepFieldLaw_predictableAddress_map_eq μ (chosen n) (hfiber n) (hdepth n) (Set.to_countable _)
  refine ⟨?_,hlaw⟩
  apply iIndepFun_of_fresh_filtration P (fun n => RootIndexed.stepFiltration (Root := Root) (α := α) (X := X) n)
    (fun _ _ h => (RootIndexed.stepFiltration (Root := Root) (α := α) (X := X)).mono h) Y hY
  intro n A B hA hB
  let inspected : Set (Root × TreeNode α) := {p | p.2.length < n}
  have hspace : RootIndexed.stepSpace (X := X) inspected = RootIndexed.stepFiltration (Root := Root) (α := α) (X := X) n :=
    (RootIndexed.stepGenerationSpace_eq_coordinate_iSup n).symm
  have hfiber' (p) : MeasurableSet[RootIndexed.stepSpace (X := X) inspected] {ω | chosen n ω = p} := by
    rw [hspace]; exact hfiber n p
  have hA' : MeasurableSet[RootIndexed.stepSpace (X := X) inspected] A := by rw [hspace]; exact hA
  have hf : Disjoint inspected (chosen n '' A) := by
    refine Set.disjoint_left.mpr ?_
    rintro p hp ⟨ω,_,rfl⟩
    have hlt : (chosen n ω).2.length < n := hp
    rw [hdepth] at hlt
    exact (lt_irrefl _) hlt
  have h := RootIndexed.stepFieldLaw_predictableAddress_map_restrict μ inspected (chosen n) (Set.to_countable _) hfiber' A hA' hf
  have hYm : Measurable (Y n) := (hY n).mono (RootIndexed.stepFiltration.le (n+1)) le_rfl
  change (P.restrict A).map (Y n) = P A • μ at h
  have h1 := congrArg (fun Q : Measure (Step α X) => Q B) h
  rw [Measure.map_apply hYm hB, Measure.restrict_apply (hYm hB), smul_apply, smul_eq_mul] at h1
  rw [Set.inter_comm] at h1
  rw [← Measure.map_apply hYm hB, hlaw n]
  exact h1

end BranchProc.ProbabilityTheory.BranchingRandomWalk
