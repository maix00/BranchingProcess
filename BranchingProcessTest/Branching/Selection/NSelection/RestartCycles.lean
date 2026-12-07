module

import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.Speed

open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped
open _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.ENNReal

-- Use the existing repair and its canonical one-child fallback; no second model.
private noncomputable def zeroBatch : GenerationBatch 2 :=
  repairGenerationBatch (fun _ _ => none)

private theorem zeroBatch_good : IsGoodInfiniteOffspringBatch zeroBatch :=
  repairGenerationBatch_isGood _

private theorem zeroBatch_value (i : Fin 2) (j : ℕ) : value' (zeroBatch i) j = 0 := by
  classical
  unfold zeroBatch repairGenerationBatch
  split_ifs <;> simp [fallbackGenerationBatch, fallbackOffspringStep, value']
  split_ifs <;> rfl

private theorem zero_transition (x : ℝ) :
    infiniteOffspringTransition (fun _ => x) zeroBatch zeroBatch_good = (fun _ => x) := by
  funext i
  simp [infiniteOffspringTransition, infiniteOffspringPosition, zeroBatch_value]

private theorem zero_run (x : ℝ) (n : ℕ) :
    infiniteOffspringRun (fun _ => zeroBatch) (fun _ => zeroBatch_good) (fun _ => x) n =
      (fun _ => x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [infiniteOffspringRun_succ, ih, zero_transition]

private theorem zero_cycle (x : ℝ) (k : ℕ) :
    cycleState (by decide) (fun _ => zeroBatch) (fun _ => zeroBatch_good) x (fun _ => 2) k =
      (2*k, x) := by
  induction k with
  | zero => simp
  | succ k ih => simp [cycleState, ih, zero_transition, Nat.mul_add]

-- A nonzero reset and two full cycles: the clock advances four generations.
example : cycleState (by decide) (fun _ => zeroBatch) (fun _ => zeroBatch_good)
    5 (fun _ => 2) 2 = (4, 5) := by simpa using zero_cycle 5 2

-- The initial cloud need only be dominated by the common reset level.
example (i : Fin 2) :
    infiniteOffspringRun (fun _ => zeroBatch) (fun _ => zeroBatch_good)
      (fun j => if j.val = 0 then 3 else 4) 4 i ≤ 5 := by
  have h := run_le_cycleState (by decide) (fun _ => zeroBatch) (fun _ => zeroBatch_good)
    5 (fun j => if j.val = 0 then 3 else 4)
    (by intro j; split_ifs <;> norm_num) (fun _ => 2) 2 i
  simpa [zero_cycle] using h

private noncomputable def zeroRows : GenerationEnvironment 2 := fun _ => zeroBatch

private theorem zero_maximum (j : ℕ) : maximum (by decide) j zeroRows = 0 := by
  change Finset.univ.sup' _ (run j (fun _ : ℕ => zeroBatch)) = 0
  rw [run_eq_infiniteOffspringRun (fun _ : ℕ => zeroBatch) (fun _ => zeroBatch_good)]
  rw [zero_run]
  simp

private theorem crossing_at_one : crossingTime (by decide) 1 zeroRows = (1 : WithTop ℕ) := by
  change firstDeclaredSuccess
    (fun j => {rows : GenerationEnvironment 2 | maximum (by decide) j rows < 1*(j : ℝ)})
    zeroRows = ((1 : ℕ) : WithTop ℕ)
  apply (firstDeclaredSuccess_eq_iff _ zeroRows 1).2
  constructor
  · norm_num [zero_maximum]
  · intro j hj
    have he : j = 0 := by omega
    subst j
    norm_num [zero_maximum]

-- Success exactly at the deadline is retained, and a longer deadline clips at tau.
example : mark (by decide) 1 1 zeroRows = (1, 0) := by
  simp [mark, duration, crossing_at_one, zero_maximum]

example : mark (by decide) 2 1 zeroRows = (1, 0) := by
  simp [mark, duration, crossing_at_one, zero_maximum]

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.run_le_cycleState
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.cycleState_increment
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.selectedPopulationRankPosition_le_cycleState
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.marks_independent
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.mark_identDistrib
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.stoppedShift_iterate_eq
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.mark_snd_eq_cycleState_increment
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.mark_fst_eq_cycleState_increment
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.displacement_integrable
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.event_integral_abs_displacement_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.generationEnvironmentLaw_ae_allGood
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.generationBatchLaw_ae_isGoodInfiniteOffspringBatch
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.measurableSet_isGoodInfiniteOffspringBatch
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.repairGenerationBatch_isGood

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.speed_le_cycle_mean
