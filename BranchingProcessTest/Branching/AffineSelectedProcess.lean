module

public import Probability.BranchingRandomWalk.Selection.NSelection.Law.Affine
public import Combinatorics.UlamHarris.Order
public import Mathlib.Tactic.NormNum

@[expose] public section

open Combinatorics.Branching Combinatorics.UlamHarris
open ProbabilityTheory.BranchingRandomWalk MeasureTheory
open scoped ENNReal

namespace BranchingProcessTest.AffineSelectedProcess

noncomputable local instance (m : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin m) ℕ) :=
  RootIndexed.addressLinearOrder (Fin m) ℕ

private def absentField : RootIndexed.StepField (Fin 1) ℕ ℝ := fun _ _ _ => none

-- Empty populations retain the zero endpoint convention. The missing indicator
-- cannot be discarded: with b = 3 the putative affine endpoint would be 3.
example : RootIndexed.selectedPopulationEndpointWithParameter 1 1 1
    ((fun _ => (0 : ℝ)), absentField) = 0 := by
  have hpop : RootIndexed.selectedPopulationWithParameter 1 1 1
      ((fun _ => (0 : ℝ)), absentField) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hc := RootIndexed.selectedPopulationTotalized_succ_subset 1 Finset.univ
      (fun _ : Fin 1 => (0 : ℝ)) id id 0 absentField hp
    simp only [Population.childrenAtGeneration, Set.mem_ofPred_eq] at hc
    cases hlast : p.2.getLast? <;> simp [hlast, absentField, survive] at hc
  simp [RootIndexed.selectedPopulationEndpointWithParameter, hpop]


-- The affine displacement identity requires a surviving path: absent edges
-- are zero-defaulted and do not acquire the constant increment 3.
example : displaceWith (fun x : ℝ => 2 * x + 3)
    (absentField ⟨0, by decide⟩) [] [0] = 0 := by
  simp [displaceWith_cons, displaceWith_nil, absentField, Step.map, value']

-- No moment or normalization hypotheses are needed for the actual full
-- trajectory-law connection, including the initial-generation root scaling.
example (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ] :
    (finiteRootStepFieldLaw (μ.map (Step.map (fun x => 2 * x - 6))) 1).map
        (fun field n => RootIndexed.selectedPopulationEndpointWithParameter 1 3 n
          ((fun _ => (8 : ℝ)), field)) =
      (finiteRootStepFieldLaw μ 1).map (fun field n =>
        if (RootIndexed.selectedPopulationWithParameter 1 3 n ((fun _ => (4 : ℝ)), field)).Nonempty
        then 2 * RootIndexed.selectedPopulationEndpointWithParameter 1 3 n
          ((fun _ => (4 : ℝ)), field) + (n : ℝ) * (-6)
        else 0) := by
  simpa only [sub_eq_add_neg, show (2 : ℝ) * 4 = 8 by norm_num] using
    RootIndexed.endpointTrajectoryLaw_affine 1 3 μ (fun _ => 4) 2 (-6) (by norm_num)

#print axioms Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_congr_key
#print axioms Combinatorics.Selection.NSelection.selectFirstNFromSetTotalized_congr_value
#print axioms Combinatorics.Branching.displaceWith_affine
#print axioms ProbabilityTheory.BranchingRandomWalk.RootIndexed.position_affine
#print axioms ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_affine
#print axioms ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationTotalized_map
#print axioms ProbabilityTheory.BranchingRandomWalk.RootIndexed.selectedPopulationEndpointWithParameter_affine
#print axioms ProbabilityTheory.BranchingRandomWalk.RootIndexed.endpointTrajectoryLaw_affine

end BranchingProcessTest.AffineSelectedProcess
