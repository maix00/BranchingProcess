module
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.EndpointMoment

open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory
open scoped _root_.ENNReal

private def singleZero : Step ℕ ℝ := fun j => if j = 0 then some 0 else none

-- A critical, deterministic law: the exponential endpoint bound must not
-- silently require supercriticality, a positive variance or a stable limit.
private theorem singleZero_boundary : HasBoundaryNormalization realPotential (Measure.dirac singleZero) := by
  change (∫⁻ ξ, totalPotentialWeight realPotential (-1) ξ ∂Measure.dirac singleZero) = 1
  rw [lintegral_dirac, totalPotentialWeight_real_neg_one]
  rw [totalChildWeight,tsum_eq_single 0]
  · norm_num [realizedChildWeight,survive,value',singleZero]
  · intro j hj
    simp [realizedChildWeight,survive,singleZero,hj]

private theorem singleZero_nonempty : (Measure.dirac singleZero) nonemptySupport = 1 := by
  apply (mem_ae_iff_prob_eq_one nonemptySupport_measurable).mp
  rw [ae_dirac_eq]
  exact ⟨0,by simp [singleZero,survive]⟩

example (n : ℕ) :
    generationEnvironmentLaw (Measure.dirac singleZero) 1 {ω | ∃ i,
      measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i ≤ -(1 : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-1)) := by
  simpa only [Nat.cast_one,one_mul] using generationEnvironmentLaw_measure_run_below_le
    (by norm_num : 0 < 1) (Measure.dirac singleZero) singleZero_boundary singleZero_nonempty n 1

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.generationEnvironmentLaw_lintegral_exp_neg_rankZero_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.generationEnvironmentLaw_measure_run_below_le
