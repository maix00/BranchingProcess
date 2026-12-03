/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.StableRangeUpper
public import BranchProc.Probability.Process.RandomWalk.Path.Block.Partition.Range
import Mathlib.Topology.Order.LeftRight

namespace BranchProc

/-!
# Stable upper costs for finite variable-length corridor partitions

## Public declarations

* `ProbabilityTheory.RandomWalk.SmallDeviation.Partition.eventually_closedCellsProbability_le_exp_of_stableDomain`:
  under scalar stable attraction, each cell j of length H_(n,j) has
  cost D_j>d C/((u_j−l_j)/2)^α. If a_n→∞, H_(n,j)>0 and
  κ_X(a_n)/H_(n,j)→0, the actual probability of all closed cell constraints
  is at most exp(∑_j D_j H_(n,j)/κ_X(a_n)), uniformly over all initial positions.
  Durations need not have a limiting ratio to a common horizon.

The source is B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Corollary 2.5 and proof of Lemmas 3.3–3.4, pp.5,9,11:
outer horizontal cells and disjoint independent increment blocks. The native
finite-cell range product is reused. No new Markov process, mark independence,
original increment moment or boundary atomlessness is introduced.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Partition
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal _root_.BigOperators
set_option backward.isDefEq.respectTransparency false

theorem eventually_closedCellsProbability_le_exp_of_stableDomain
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d))
    (m : ℕ) (lower upper rate : Fin m → ℝ)
    (hw : ∀ j, lower j < upper j)
    (hr : ∀ j, d * (C / (((upper j - lower j) / 2) ^ α)) < rate j)
    (scale : ℕ → ℝ) (length : ℕ → ℕ → ℕ)
    (hscale : Tendsto scale atTop atTop)
    (hpos : ∀ j : Fin m, ∀ᶠ n in atTop, 0 < length n j)
    (hsmall : ∀ j : Fin m, Tendsto (fun n => stableScaleTime α ν (scale n) /
      (length n j : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν {increment : ℕ → ℝ | ∀ j : Fin m, ∀ k ≤ length n j,
        lower j * scale n ≤ initial + AdditivePath.displacement
          (Combinatorics.Sequence.blockStart (length n) j + k) increment ∧
        initial + AdditivePath.displacement
          (Combinatorics.Sequence.blockStart (length n) j + k) increment ≤ upper j * scale n} ≤
      ENNReal.ofReal (Real.exp (∑ j : Fin m,
        rate j * (length n j : ℝ) / stableScaleTime α ν (scale n))) := by
  classical
  have hStable := hEscape.isStableClockProcessLaw.strictlyStable.isAlphaStable
  have hmargin (j : Fin m) : ∃ ε : ℝ, 0 < ε ∧
      d * (C / (((upper j - lower j + 2 * ε) / 2) ^ α)) < rate j := by
    have hc : ContinuousAt (fun ε : ℝ => d * (C /
        (((upper j - lower j + 2 * ε) / 2) ^ α))) 0 := by
      have hwj := hw j
      fun_prop (disch := first | positivity | exact Or.inr hStable.alpha_pos.le)
    exact (hc.tendsto.eventually (gt_mem_nhds (by simpa using hr j))).exists_gt
  choose ε hε hεr using hmargin
  have hlocal : ∀ᶠ n in atTop, ∀ j ∈ (Finset.univ : Finset (Fin m)),
      partialSumRangeOscillationLTProbability (iidSequenceLaw ν)
        ((upper j - lower j + 2 * ε j) * scale n) (length n j) ≤
        ENNReal.ofReal (Real.exp (rate j * (length n j : ℝ) /
          stableScaleTime α ν (scale n))) := by
    apply Finset.univ.eventually_all.2
    intro j hj
    exact Range.eventually_rangeProbability_le_exp_of_stableDomain ν hDOA hEscape hd hclock
      (by linarith [hw j, hε j]) (hεr j) scale (fun n => length n j) hscale (hpos j) (hsmall j)
  filter_upwards [hlocal, hscale.eventually_gt_atTop 0] with n hn hs
  intro initial
  have hp := measure_forall_partitionCellCorridors_le_prod_rangeProbability ν m (length n)
    (fun j => (lower j - ε j) * scale n - initial)
    (fun j => (upper j + ε j) * scale n - initial)
  have hprod : (∏ j : Fin m,
      partialSumRangeOscillationLTProbability (iidSequenceLaw ν)
        (((upper j + ε j) * scale n - initial) -
          ((lower j - ε j) * scale n - initial)) (length n j)) ≤
      ∏ j : Fin m, ENNReal.ofReal (Real.exp
        (rate j * (length n j : ℝ) / stableScaleTime α ν (scale n))) := by
    apply Finset.prod_le_prod
    intro j hj
    have heq : ((upper j + ε j) * scale n - initial) -
        ((lower j - ε j) * scale n - initial) =
        (upper j - lower j + 2 * ε j) * scale n := by ring
    rw [heq]
    exact hn j hj
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
    ← Real.exp_sum] at hprod
  refine (measure_mono ?_).trans (hp.trans hprod)
  intro increment h j k hk
  have hi := h j k hk
  constructor <;> nlinarith [hi.1, hi.2, mul_pos (hε j) hs]

end ProbabilityTheory.RandomWalk.SmallDeviation.Partition
end
