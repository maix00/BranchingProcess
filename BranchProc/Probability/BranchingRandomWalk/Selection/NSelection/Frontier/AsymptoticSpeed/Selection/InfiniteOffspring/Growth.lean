/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Repair
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Environment.Basic
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Growth.Lemmas.Iteration
import all BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Growth.Lemmas.Cost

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

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.infiniteOffspringRun_measure_above_initialThreshold_le`:
  for R≥0 and y>0, the probability that some endpoint exceeds a+y is at most
  N²(1−p_R/2)^n + (2n²R²+2n²N E[value'(ξ,0)²])/y².
  This additionally requires exactly the slot-zero square moment.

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

/-- The growth failure and its displacement cost bound the upper endpoint of
this same selected population. This is the reflected growth estimate used in
Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 4.3, equation (4.3), pp.13–14. The numerical growth term is supplied by
the count contraction; the displacement term uses only the slot-zero square
moment. No cross-child moment or stable-attraction assumption is needed. -/
theorem infiniteOffspringRun_measure_above_initialThreshold_le {N : ℕ} (hN : 2 ≤ N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ ξ ∂μ, totalChildWeight ξ ≠ ∞)
    (hfirst : ∀ᵐ ξ ∂μ, survive ξ 0)
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ)
    (R : ℝ) (hR : 0 ≤ R) (n : ℕ) (x : Fin N → ℝ)
    (a : ℝ) (hstart : ∃ i, x i ≤ a) {y : ℝ} (hy : 0 < y) :
    generationEnvironmentLaw μ N {ω | ∃ i,
      a+y ≤ measurableRepairedInfiniteOffspringRun n (x,ω) i} ≤
      ENNReal.ofReal ((N : ℝ)^2*(1-μ.real {ξ | survive ξ 1 ∧ value' ξ 1 ≤ R}/2)^n) +
      ENNReal.ofReal ((2*(n : ℝ)^2*R^2+2*(n : ℝ)^2*N*(∫ ξ, (value' ξ 0)^2 ∂μ))/y^2) := by
  have hN0 : 0 < N := by omega
  let G : Set (GenerationEnvironment N) := {ω | ∃ i,
    a + ∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN0 (ω t)) <
      measurableRepairedInfiniteOffspringRun n (x,ω) i}
  let C : Set (GenerationEnvironment N) := {ω | y ≤
    ∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN0 (ω t))}
  have hsub : {ω : GenerationEnvironment N | ∃ i,
      a+y ≤ measurableRepairedInfiniteOffspringRun n (x,ω) i} ⊆ G ∪ C := by
    intro ω hω
    obtain ⟨i,hi⟩ := hω
    by_cases hc : ω ∈ C
    · exact Or.inr hc
    · left
      refine ⟨i,?_⟩
      have hcost : (∑ t ∈ Finset.range n, max R (infiniteOffspringBatchSlotZeroNorm hN0 (ω t))) < y :=
        lt_of_not_ge hc
      linarith
  calc
    _ ≤ generationEnvironmentLaw μ N (G ∪ C) := measure_mono hsub
    _ ≤ generationEnvironmentLaw μ N G + generationEnvironmentLaw μ N C := measure_union_le G C
    _ ≤ _ := add_le_add
      (infiniteOffspringRun_measure_above_growth_threshold_le hN μ hfinite hfirst x a R hstart n)
      (measure_growth_cost_ge_le hN0 μ hs R hR n hy)

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
