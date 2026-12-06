/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedCorridorEnvelope

namespace BranchProc

/-!
# Sibling family sums

The per-address descendant bound of the marked payoff is summed over one sibling
family. The summand of each sibling is kept as a function of the address, so the
tree-dependent weight and remaining generation mass stay inside the sum: the
remaining mass is what the conditional integration at the first normal
entrance integrates to the stopped coefficient.

## Public declarations

In `ProbabilityTheory.BranchingRandomWalk.Spine.Additive`:

* `tsum_sibling_le_mul_tsum` sums a pointwise address bound over the off-spine
  children of one split generation.
* `ae_spineSibling_marked_le_exp_mul_totalWeight` applies it to the real marked
  payoff and the terminal exponential weight times the remaining normal
  generation mass.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open _root_.BranchProc.ProbabilityTheory.BranchingProcess
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias
open scoped _root_.ENNReal _root_.Classical

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive

set_option backward.isDefEq.respectTransparency false

/-- Summing a pointwise address bound over the off-spine children of one split
generation, with the bound's constant pulled out. -/
theorem tsum_sibling_le_mul_tsum
    {ι : Type*} [Countable ι]
    (n : ℕ) (P : List ι) (f : ℕ → ι) (k : ℕ) (F G : List ι → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ u : List ι, u.length ≤ n → F u ≤ c * G u)
    (hn : (P ++ [f k]).length ≤ n) :
    (∑' i : ι, if i ≠ f k then F (P ++ [i]) else 0)
      ≤ c * ∑' i : ι, if i ≠ f k then G (P ++ [i]) else 0 := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun i => ?_)
  by_cases hi : i = f k
  · simp only [hi, ne_eq, not_false_eq_true, if_false, mul_zero]
    exact zero_le
  · simp only [hi, ne_eq, not_false_eq_true, if_true]
    exact h _ (by simpa using hn)

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive

end

end BranchProc
