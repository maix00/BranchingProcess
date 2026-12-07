/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Repair
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Kingman.Lemmas.ArrayBounds
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Uniform integrability of every selected rank

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.uniformIntegrable_normalized_repairedInfiniteOffspringRun`:
  for any fixed N>0 and rank i, the normalized zero-start selected positions
  X_n(i)/n are uniformly integrable in L¹ under a nonempty ordered offspring
  law with E Σ exp(−X_j)=1 and E|X_0|<∞. No supercriticality or second moment
  is needed. The existing generation-envelope bound and Mathlib's uniform
  integrability of identically distributed averages give the result.

This is the integrability step in B. Mallein, *N-branching random walk with
α-stable spine*, arXiv:1503.03762v2, Lemma 4.4, pp.14–15. It also supplies
this step for the rank-zero Kingman limit without a repeated proof.
-/

@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.Combinatorics.Branching
open scoped ENNReal Topology
/-- Every rank is dominated by the averages of the same integrable batch envelope. -/
theorem uniformIntegrable_normalized_repairedInfiniteOffspringRun
    {N : ℕ} (hN : 0 < N) (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization realPotential μ)
    (hnonempty : μ nonemptySupport = 1)
    (hordered : μ (orderedBySteps realPotential) = 1)
    (hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ) (i : Fin N) :
    UniformIntegrable (fun n : ℕ => fun ω : GenerationEnvironment N =>
      (n : ℝ)⁻¹ * measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i)
      (1 : ℝ≥0∞) (generationEnvironmentLaw μ N) := by
  let ν := generationEnvironmentLaw μ N
  let D : ℕ → GenerationEnvironment N → ℝ := fun t ω =>
    infiniteOffspringBatchSlotZeroNorm hN (repairGenerationBatch (ω t))
  let f : ℕ → GenerationEnvironment N → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i
  let g : ℕ → GenerationEnvironment N → ℝ := fun n ω =>
    (∑ t ∈ Finset.range n, D t ω) / (n : ℝ)
  have hν : IsProbabilityMeasure ν := generationEnvironmentLaw_isProbability μ N
  have := hν
  have hDint (t : ℕ) : Integrable (D t) ν := by
    exact integrable_repairedInfiniteOffspringBatchSlotZeroNorm_at
      hN μ hboundary hnonempty hslot t
  have hD0 : MemLp (D 0) (1 : ℝ≥0∞) ν :=
    MeasureTheory.memLp_one_iff_integrable.mpr (hDint 0)
  have hbatchMeas : Measurable
      (fun batch : GenerationBatch N =>
        infiniteOffspringBatchSlotZeroNorm hN (repairGenerationBatch batch)) :=
    (measurable_infiniteOffspringBatchSlotZeroNorm hN).comp
      measurable_repairGenerationBatch
  have hcoord (t : ℕ) : IdentDistrib (fun ω : GenerationEnvironment N => ω t)
      (fun ω : GenerationEnvironment N => ω 0) ν ν := by
    refine ⟨(measurable_pi_apply t).aemeasurable,
      (measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [generationEnvironmentLaw_generation_marginal μ N t,
      generationEnvironmentLaw_generation_marginal μ N 0]
  have hDident (t : ℕ) : IdentDistrib (D t) (D 0) ν ν := by
    simpa [D, Function.comp_def] using (hcoord t).comp hbatchMeas
  have hDui : UniformIntegrable D (1 : ℝ≥0∞) ν :=
    MemLp.uniformIntegrable_of_identDistrib (by norm_num) (by norm_num)
      hD0 hDident
  have havg : UniformIntegrable g (1 : ℝ≥0∞) ν := by
    have h := uniformIntegrable_average_real (p := (1 : ℝ≥0∞))
      (by norm_num) hDui
    convert h using 1
    ext n ω
    simp [g, D, div_eq_mul_inv, mul_comm]

  have hdom (n : ℕ) : ∀ᵐ ω ∂ν, |f n ω| ≤ g n ω := by
    filter_upwards [generationEnvironmentLaw_ae_allOrderedFirst μ hordered hnonempty N]
      with ω hω
    have horderedRepair : ∀ t j, ((repairGenerationBatch (ω t)) j).IsOrderedBy realPotential :=
      fun t j => (repairGenerationBatch_orderedFirst_of_orderedFirst (ω t) (hω t) j).1
    have hfirstRepair : ∀ t j, survive ((repairGenerationBatch (ω t)) j) 0 :=
      fun t j => (repairGenerationBatch_orderedFirst_of_orderedFirst (ω t) (hω t) j).2
    have hrun := infiniteOffspringRun_stateNorm_le hN (fun t => repairGenerationBatch (ω t))
      (fun t => repairGenerationBatch_isGood (ω t)) horderedRepair hfirstRepair (fun _ => 0) n
    have hcoord := abs_position_le_infiniteSelectionStateNorm hN
      (infiniteOffspringRun (fun t => repairGenerationBatch (ω t)) (fun t => repairGenerationBatch_isGood (ω t))
        (fun _ => 0) n) i
    have hnorm : |measurableRepairedInfiniteOffspringRun n ((fun _ => 0),ω) i| ≤
        ∑ t ∈ Finset.range n, D t ω := by
      rw [measurableRepairedInfiniteOffspringRun_eq_infiniteOffspringRun]
      simpa [infiniteSelectionStateNorm,abs_zero,Finset.sup'_const,zero_add,
        D] using hcoord.trans hrun
    dsimp [f,g]
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),div_eq_mul_inv]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hfmeas (n : ℕ) : AEStronglyMeasurable (f n) ν := by
    exact (measurable_const.mul (((measurable_pi_apply i).comp
      ((measurable_measurableRepairedInfiniteOffspringRun n).comp
        (measurable_const.prodMk measurable_id))))).aestronglyMeasurable
  have hd (n : ℕ) : ∀ᵐ ω ∂ν, ‖f n ω‖ₑ ≤ ‖g n ω‖ₑ := by
    filter_upwards [hdom n] with ω hω
    rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
    have hg : 0 ≤ g n ω := by
      dsimp [g,D,infiniteOffspringBatchSlotZeroNorm]
      apply div_nonneg _ (Nat.cast_nonneg n)
      apply Finset.sum_nonneg
      intro t ht
      exact (abs_nonneg (value' (repairGenerationBatch (ω t) ⟨0,hN⟩) 0)).trans
        (Finset.le_sup' (fun i : Fin N => |value' (repairGenerationBatch (ω t) i) 0|) (Finset.mem_univ ⟨0,hN⟩))
    rw [abs_of_nonneg hg]
    exact ENNReal.ofReal_le_ofReal hω
  exact ⟨havg.unifIntegrable.ae_mono hfmeas hd,
    (iSup_mono fun n => eLpNorm_mono_eNorm_ae (hfmeas n) (hd n)).trans_lt havg.iSup_eLpNorm_lt⟩
end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
