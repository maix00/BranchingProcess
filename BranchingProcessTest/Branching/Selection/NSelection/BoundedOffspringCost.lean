module
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.FailureCost

open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart
open _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.ENNReal

private def twoZero : Step ℕ ℝ := fun j => if j < 2 then some 0 else none
private def singleHundred : Step ℕ ℝ := fun j => if j = 0 then some 100 else none
private def mixed : GenerationBatch 2 := fun i => if i = 0 then twoZero else singleHundred

private noncomputable def atZero : Step.FiniteSelection ℕ ℝ := by
  classical
  exact {
    select := fun ξ => ({0,1} : Finset ℕ).filter (fun j => survive ξ j ∧ value' ξ j ≤ 0)
    subset_support := fun ξ j hj => (Finset.mem_filter.mp hj).2.1 }

private theorem atZero_two : atZero twoZero = {0,1} := by
  ext j
  simp only [atZero,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · intro h
    rcases h with rfl | rfl <;> norm_num [twoZero,survive,value']

private theorem atZero_hundred : atZero singleHundred = ∅ := by
  ext j
  simp only [atZero,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
  intro hj
  rcases hj with rfl | rfl <;> norm_num [singleHundred,survive,value']

-- A large-cost parent is omitted from its own insufficient-count event.
-- The other parent already supplies both required bounded children.
example : insufficientOffspringCost atZero mixed = 0 := by
  norm_num [insufficientOffspringCost,Fin.sum_univ_two,mixed,atZero_two,atZero_hundred,
    twoZero,singleHundred,value']

-- If neither parent supplies bounded children, both costs are retained.
example : insufficientOffspringCost atZero (fun _ : Fin 2 => singleHundred) = 200 := by
  norm_num [insufficientOffspringCost,Fin.sum_univ_two,atZero_hundred,singleHundred,value']

-- Capacity one has no other family: it is not covered by an all-N exponential claim.
example : insufficientOffspringCost atZero (fun _ : Fin 1 => singleHundred) = 100 := by
  norm_num [insufficientOffspringCost,Fin.sum_univ_one,atZero_hundred,singleHundred,value']

example : insufficientOffspringCost atZero (fun i : Fin 0 => Fin.elim0 i) = 0 := by
  simp [insufficientOffspringCost]

private theorem finite_weight (ξ : Step ℕ ℝ) (hξ : ∀ j, 2 ≤ j → ξ j = none) :
    totalChildWeight ξ ≠ ∞ := by
  classical
  rw [totalChildWeight,tsum_eq_sum (s := Finset.range 2) (fun j hj => by
    have hge : 2 ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
    simp [realizedChildWeight,survive,hξ j hge])]
  apply ENNReal.sum_ne_top.mpr
  intro j _
  unfold realizedChildWeight
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · simp

private theorem mixed_good : IsGoodInfiniteOffspringBatch mixed := by
  refine ⟨?_,infiniteOffspringCandidates_hasFiniteSubset_card mixed ?_⟩
  · intro i
    apply finite_weight
    intro j hj
    by_cases hi : i = 0
    · simp [mixed,hi,twoZero,show ¬j < 2 by omega]
    · simp [mixed,hi,singleHundred,show j ≠ 0 by omega]
  · intro i
    refine ⟨0,?_⟩
    by_cases hi : i = 0 <;> simp [mixed,hi,twoZero,singleHundred,survive]

-- The actual selected population stays at zero despite the third candidate at 100.
example (i : Fin 2) : infiniteOffspringTransition (fun _ => 0) mixed mixed_good i ≤ 0 := by
  have h := infiniteOffspringTransition_le_of_bounded_children (fun _ => 0) mixed mixed_good
    (fun j => if j = 0 then {0,1} else ∅) 0 0 (fun _ => le_rfl)
    (by
      intro j k hk
      by_cases hj : j = 0
      · have hk' : k = 0 ∨ k = 1 := by simpa only [hj,ite_true,Finset.mem_insert,Finset.mem_singleton] using hk
        rcases hk' with rfl | rfl <;> simp [mixed,hj,twoZero,survive]
      · simp only [hj,ite_false,Finset.notMem_empty] at hk)
    (by
      intro j k hk
      by_cases hj : j = 0
      · have hk' : k = 0 ∨ k = 1 := by simpa only [hj,ite_true,Finset.mem_insert,Finset.mem_singleton] using hk
        rcases hk' with rfl | rfl <;> simp [mixed,hj,twoZero,value']
      · simp only [hj,ite_false,Finset.notMem_empty] at hk)
    (by norm_num [Fin.sum_univ_two]) i
  simpa using h

#print axioms BranchProc.Combinatorics.Selection.NSelection.IsFirstNBy.value_le_of_le_encard
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.infiniteOffspringTransition_le_of_bounded_children
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.transition_le_add_insufficientOffspringCost
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.integral_insufficientOffspringCost_eq
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.eventually_integral_insufficientOffspringCost_le_exp
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.event_integral_mark_pos_le_bounded_cost
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.eventually_event_integral_mark_pos_le_exp

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.Stepwise.binaryOffspringLaw_integral_childCount
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.exists_eventually_event_integral_mark_pos_le_exp
