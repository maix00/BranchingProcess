/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.FirstMoment
public import BranchProc.Probability.Sequence.IID.Blocks.SpeedComparison

/-!
# Actual selected speed bounded by the mean stopped-cycle reward

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped`:

* `speed_le_cycle_mean`: if any coordinate of the actual selected run has an
  almost-sure speed v, then v <= E[D]/E[T]. Only the extreme-child absolute
  first moment, almost-sure finite family weight and nonempty ordered offspring
  are used. Neither cycle independence nor a square moment is an input.

The complete joint IID mark law is proved by `StoppedBatch`; the existing
`limit_le_expectedCycleReward_div_meanDuration` applies its native strong-law
argument to the same actual reset boundaries. The duration and displacement
may be dependent within a cycle. No stable-scale rare-failure estimate follows
from integrability alone.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2 §4.4, pp.18–19, reflected to left selection. The source's
square-moment input is unnecessary for this finite-deadline mean comparison.
The original source route is retained in Research's `SelectedCycleSpeed`.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
variable {N : ℕ}
theorem speed_le_cycle_mean (hN : 0 < N) (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (hfinite : ∀ᵐ ξ ∂μ, totalChildWeight ξ ≠ ∞)
    (hn : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ)
    (H : ℕ) (hH : 0 < H) (c v : ℝ) (i : Fin N)
    (hv : ∀ᵐ rows ∂generationEnvironmentLaw μ N,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * run n rows i)
        atTop (𝓝 v)) :
    v ≤ (∫ rows, (mark hN H c rows).2 ∂generationEnvironmentLaw μ N) /
      (∫ rows, (duration hN H c rows : ℝ) ∂generationEnvironmentLaw μ N) := by
  let P := generationEnvironmentLaw μ N
  let _ : IsProbabilityMeasure P := generationEnvironmentLaw_isProbability μ N
  let shift := fun (rows : GenerationEnvironment N) n => rows (duration hN H c rows+n)
  let M := fun k rows => mark hN H c (shift^[k] rows)
  let T := fun k rows => (M k rows).1
  let D := fun k rows => (M k rows).2
  have hi := marks_independent hN H c μ
  have hTmeas : Measurable (fun p : ℕ × ℝ => (p.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst
  have htind : Pairwise (fun i j => IndepFun
      (fun rows => (T i rows : ℝ)) (fun rows => (T j rows : ℝ)) P) :=
    fun i j hij => (hi.comp (fun _ p => (p.1 : ℝ)) (fun _ => hTmeas)).indepFun hij
  have hdind : Pairwise (fun i j => IndepFun (D i) (D j) P) :=
    fun i j hij => (hi.comp (fun _ p => p.2) (fun _ => measurable_snd)).indepFun hij
  have htident (k : ℕ) : IdentDistrib (fun rows => (T k rows : ℝ))
      (fun rows => (T 0 rows : ℝ)) P P := by
    simpa only [T,M,shift,P,Function.iterate_zero_apply,Function.comp_def] using
      (mark_identDistrib hN H c μ k).comp hTmeas
  have hdident (k : ℕ) : IdentDistrib (D k) (D 0) P P := by
    simpa only [D,M,shift,P,Function.iterate_zero_apply,Function.comp_def] using
      (mark_identDistrib hN H c μ k).comp measurable_snd
  have htint : Integrable (fun rows => (T 0 rows : ℝ)) P :=
    duration_integrable hN H c P
  have hdint : Integrable (D 0) P :=
    displacement_integrable hN μ hfinite hn ho hslot H c
  have hmean : 0 < ∫ rows, (T 0 rows : ℝ) ∂P := by
    have h := one_le_mean_duration hN H hH c P
    change 0 < ∫ rows, (duration hN H c rows : ℝ) ∂P
    linarith
  apply limit_le_expectedCycleReward_div_meanDuration P T D htint htind htident hmean
    hdint hdind hdident (fun rows n => run n rows i) v hv
  filter_upwards [generationEnvironmentLaw_ae_allGood μ hfinite hn N] with rows hg
  let length := fun s => duration hN H c (fun t => rows (s+t))
  let S := Restart.cycleState hN rows hg 0 length
  have htime (k : ℕ) : ∑ i ∈ Finset.range k, T i rows = (S k).1 := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      have ht : T k rows = length (S k).1 := by
        dsimp only [T,M,shift]
        rw [stoppedShift_iterate_eq hN H c 0 rows hg k]
        rfl
      rw [ht]
      rfl
  have hreward (k : ℕ) : ∑ i ∈ Finset.range k, D i rows = (S k).2 := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      have hd := mark_snd_eq_cycleState_increment hN H c 0 rows hg k
      change D k rows = (S (k+1)).2 - (S k).2 at hd
      linarith
  intro k
  rw [htime,hreward,run_eq_infiniteOffspringRun rows hg]
  exact Restart.run_le_cycleState hN rows hg 0 (fun _ => 0) (fun _ => le_rfl) length k i

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped
