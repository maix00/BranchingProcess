/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Repair
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Environment.Basic
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Growth.Lemmas.Iteration

/-!
# Growth to capacity in the actual selected population

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.infiniteOffspringRun_measure_above_growth_threshold_le`:
  let p_R=μ{slot 1 survives and its displacement is at most R}, and let
  D_t=max_i |value'(batch_t(i),0)|. For N≥2, if at least one initial particle
  is at most a, then
  P(∃i:X_n(i)>a+Σ_{t<n}max(R,D_t))≤N²(1−p_R/2)^n.
  The offspring law need only have a surviving slot zero and finite total
  exponential child weight almost surely. No offspring-count, displacement
  moment, ordering, normalization or stable-attraction assumption is used.

This is the growth-to-capacity component of B. Mallein, *N-branching random walk
with α-stable spine*, arXiv:1503.03762v2, proof of Lemma 4.3, pp.13–14.
The bounded-family growth and displacement-cost structure is retained; the
small-population bound follows directly from a reciprocal count contraction,
without constructing an auxiliary Galton–Watson process. This result alone is
not the complete diameter bound of Lemma 4.3.
-/

@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory
open scoped _root_.ENNReal
open _root_.BranchProc.Combinatorics.Branching

/-- A bounded second-child event amplifies the actual selected threshold count.
This implements the growth component of Mallein, *N-branching random walk with
α-stable spine*, arXiv:1503.03762v2, Lemma 4.3 (pp.13–14), by an elementary
count contraction. In particular, p_R>0 gives exponential decay in n without
a moment or finite-family-size assumption. -/
theorem infiniteOffspringRun_measure_above_growth_threshold_le
    {N : ℕ} (hN : 2 ≤ N) (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ ξ ∂μ, totalChildWeight ξ ≠ ∞)
    (hfirst : ∀ᵐ ξ ∂μ, survive ξ 0)
    (initial : Fin N → ℝ) (a R : ℝ) (hstart : ∃ i, initial i ≤ a) (n : ℕ) :
    generationEnvironmentLaw μ N {ω | ∃ i,
      a + ∑ t ∈ Finset.range n,
        max R (infiniteOffspringBatchSlotZeroNorm (by omega : 0 < N) (ω t)) <
          measurableRepairedInfiniteOffspringRun n (initial,ω) i} ≤
      ENNReal.ofReal ((N : ℝ)^2 *
        (1-μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ R}/2)^n) := by
  have hnonempty : μ nonemptySupport = 1 := by
    apply (mem_ae_iff_prob_eq_one nonemptySupport_measurable).mp
    filter_upwards [hfirst] with ξ hξ
    exact ⟨0,hξ⟩
  have hbatch : ∀ᵐ batch ∂generationBatchLaw μ N, ∀ i, survive (batch i) 0 := by
    apply ae_all_iff.mpr
    intro i
    have hmap : ∀ᵐ ξ ∂(generationBatchLaw μ N).map (fun batch => batch i), survive ξ 0 := by
      rw [generationBatchLaw_parent_marginal μ i]
      exact hfirst
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable (survive_measurableSet 0)).mp hmap
  have hcount : 0 < belowThresholdCount initial a := by
    rcases hstart with ⟨i,hi⟩
    unfold belowThresholdCount
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  exact measure_run_above_growth_threshold_le hN μ
    (generationBatchLaw_ae_isGoodInfiniteOffspringBatch μ hfinite hnonempty N)
    hbatch R n initial a hcount

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
