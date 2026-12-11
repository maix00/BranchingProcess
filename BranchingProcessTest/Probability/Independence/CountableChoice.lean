/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.PredictableAddress
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open _root_.MeasureTheory
open scoped _root_.ENNReal
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk

/- The event may inspect the complete other root. The chosen read is fresh
only on that event: outside it the choice deliberately reads the inspected
root. The resulting conditional cost identity needs no moment assumption. -/
example {X : Type*} [MeasurableSpace X]
    (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (B : Set (RootIndexed.StepField Bool ℕ X))
    (hB : MeasurableSet[RootIndexed.stepSpace (X := X)
      (RootIndexed.rootAddresses (α := ℕ) {true})] B)
    (f : Step ℕ X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ field in B, f (field false []) ∂RootIndexed.stepFieldLaw μ) =
      RootIndexed.stepFieldLaw μ B * ∫⁻ ξ, f ξ ∂μ := by
  classical
  let P := RootIndexed.stepFieldLaw (Root := Bool) μ
  let inspected := RootIndexed.rootAddresses (α := ℕ) {true}
  let chosen : RootIndexed.StepField Bool ℕ X → Bool × TreeNode ℕ :=
    fun field => if field ∈ B then (false, []) else (true, [])
  have hfiber (p : Bool × TreeNode ℕ) :
      MeasurableSet[RootIndexed.stepSpace (X := X) inspected]
        {field | chosen field = p} := by
    have heq : {field | chosen field = p} =
        (if (false, []) = p then B else ∅) ∪
          (if (true, []) = p then Bᶜ else ∅) := by
      ext field
      by_cases hfield : field ∈ B <;> simp [chosen, hfield]
    rw [heq]
    have hleft : MeasurableSet[RootIndexed.stepSpace (X := X) inspected]
        (if (false, []) = p then B else ∅) := by
      split
      · exact hB
      · exact @MeasurableSet.empty _ (RootIndexed.stepSpace (X := X) inspected)
    have hright : MeasurableSet[RootIndexed.stepSpace (X := X) inspected]
        (if (true, []) = p then Bᶜ else ∅) := by
      split
      · exact hB.compl
      · exact @MeasurableSet.empty _ (RootIndexed.stepSpace (X := X) inspected)
    exact hleft.union hright
  have hfresh : Disjoint inspected (chosen '' B) := by
    refine Set.disjoint_left.mpr ?_
    rintro p hp ⟨field, hfield, rfl⟩
    simp [chosen, hfield, inspected, RootIndexed.rootAddresses] at hp
  have hlaw := RootIndexed.stepFieldLaw_predictableAddress_map_restrict
    μ inspected chosen (Set.to_countable _) hfiber B hB hfresh
  have hBfull : MeasurableSet B := RootIndexed.stepSpace_le inspected _ hB
  have heq : (fun field => field (chosen field).1 (chosen field).2) =ᵐ[P.restrict B]
      (fun field => field false []) := by
    filter_upwards [ae_restrict_mem hBfull] with field hfield
    simp only [chosen, ite_eq_left hfield]
  rw [Measure.map_congr heq] at hlaw
  have heval : Measurable (fun field : RootIndexed.StepField Bool ℕ X =>
      field false []) := (measurable_pi_apply []).comp (measurable_pi_apply false)
  rw [← lintegral_map hf heval, hlaw, lintegral_smul_measure]
  rfl

#print axioms BranchProc.ProbabilityTheory.map_countableChoice_restrict_of_indep
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.stepFieldLaw_predictableAddress_map_restrict
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.stepFieldLaw_predictableAddress_map_eq

#print axioms BranchProc.ProbabilityTheory.iIndepFun_of_fresh_filtration
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed.iIndepFun_predictable_generation_steps
