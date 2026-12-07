/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Envelope
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Displacement cost of bounded-family growth

## Internal proof declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.measure_growth_cost_ge_le`:
  for R≥0 and y>0,
  P(Σ_{t<n} max(R,D_t)≥y)≤(2n²R²+2n²N E[value'(ξ,0)²])/y².

The existing batch-envelope square moment controls ΣD_t. Mathlib's `MemLp.add`,
`MemLp.integrable_sq` and `Integrable.measure_le_integral` handle the deterministic
nR shift and Markov bound; the envelope estimate is not reproved. This is the
cost component in B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.3, equation (4.3), pp.13–14.
-/

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal

private lemma batch_envelope_nonneg {N : ℕ} (hN : 0 < N) (b : GenerationBatch N) :
    0 ≤ infiniteOffspringBatchSlotZeroNorm hN b :=
  (abs_nonneg (value' (b ⟨0,hN⟩) 0)).trans
    (Finset.le_sup' (fun i => |value' (b i) 0|) (Finset.mem_univ ⟨0,hN⟩))

lemma measure_growth_cost_ge_le {N : ℕ} (hN : 0 < N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ)
    (R : ℝ) (hR : 0 ≤ R) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    generationEnvironmentLaw μ N {ω | y ≤
      ∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN (ω t))} ≤
      ENNReal.ofReal ((2*(n : ℝ)^2*R^2 +
        2*(n : ℝ)^2*N*(∫ ξ, (value' ξ 0)^2 ∂μ))/y^2) := by
  have := generationEnvironmentLaw_isProbability μ N
  let S : GenerationEnvironment N → ℝ := fun ω =>
    ∑ t ∈ Finset.range n, infiniteOffspringBatchSlotZeroNorm hN (ω t)
  have hS : Measurable S := Finset.measurable_sum _ (fun t _ =>
    (measurable_infiniteOffspringBatchSlotZeroNorm hN).comp (measurable_pi_apply t))
  have hmem : MemLp S 2 (generationEnvironmentLaw μ N) :=
    (memLp_two_iff_integrable_sq hS.aestronglyMeasurable).mpr
      (integrable_sq_sum_infiniteOffspringBatchSlotZeroNorm hN μ hs n)
  have hshift : Integrable (fun ω => ((n : ℝ)*R+S ω)^2) (generationEnvironmentLaw μ N) :=
    ((memLp_const ((n : ℝ)*R)).add hmem).integrable_sq
  have hdom : Integrable (fun ω => 2*((n : ℝ)*R)^2+2*(S ω)^2) (generationEnvironmentLaw μ N) :=
    (integrable_const _).add (hmem.integrable_sq.const_mul _)
  have hmean : (∫ ω, ((n : ℝ)*R+S ω)^2 ∂generationEnvironmentLaw μ N) ≤
      2*(n : ℝ)^2*R^2 + 2*(n : ℝ)^2*N*(∫ ξ, (value' ξ 0)^2 ∂μ) := by
    calc
      _ ≤ ∫ ω, 2*((n : ℝ)*R)^2+2*(S ω)^2 ∂generationEnvironmentLaw μ N := by
        apply integral_mono_ae hshift hdom
        exact Filter.Eventually.of_forall fun ω => by nlinarith [sq_nonneg ((n : ℝ)*R-S ω)]
      _ = 2*((n : ℝ)*R)^2 + 2*(∫ ω, (S ω)^2 ∂generationEnvironmentLaw μ N) := by
        rw [integral_add (integrable_const _) (hmem.integrable_sq.const_mul _),
          integral_const, integral_const_mul]
        simp only [probReal_univ,one_smul]
      _ ≤ _ := by
        have hh := integral_sq_sum_infiniteOffspringBatchSlotZeroNorm_le hN μ hs n
        change (∫ ω, (S ω)^2 ∂generationEnvironmentLaw μ N) ≤ _ at hh
        nlinarith
  have hm := (hshift.div_const (y^2)).measure_le_integral
    (Filter.Eventually.of_forall fun ω => by positivity)
    (s := {ω | y ≤ ∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN (ω t))})
    (by
      intro ω hω
      have hcost : (∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN (ω t))) ≤
          (n : ℝ)*R+S ω := by
        calc
          _ ≤ ∑ t ∈ Finset.range n, (R+infiniteOffspringBatchSlotZeroNorm hN (ω t)) := by
            apply Finset.sum_le_sum
            intro t _
            exact max_le (le_add_of_nonneg_right (batch_envelope_nonneg hN (ω t)))
              (le_add_of_nonneg_left hR)
          _ = _ := by simp [Finset.sum_add_distrib,S,nsmul_eq_mul]
      have hge := hω.trans hcost
      apply (one_le_div (sq_pos_of_pos hy)).mpr
      nlinarith)
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  exact div_le_div_of_nonneg_right hmean (sq_nonneg y)

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
