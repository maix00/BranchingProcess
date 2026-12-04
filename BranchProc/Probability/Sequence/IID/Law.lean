/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Sequence.IID.Basic
public import BranchProc.MeasureTheory.Measure.Convolution.Power
public import Mathlib.Probability.HasLaw
import BranchProc.MeasureTheory.Measure.CharacteristicFunction.Convolution
import BranchProc.Probability.Sequence.IID.CharacteristicFunction

namespace BranchProc

/-!
# Laws of independent sequences and their finite sums

## Public declarations

- `BranchProc.ProbabilityTheory.iidSequenceLaw_map_sum_range_eq_convPower`: for a real
  probability measure $\nu$ and $n\in\mathbb N$, the sum of the first $n$
  canonical coordinates has law $\nu^{*n}$:
  \[
    \operatorname{Law}\!\left(\sum_{k<n}X_k\right)
      =\nu^{*n},\qquad (X_k)_{k\ge0}\sim\texttt{iidSequenceLaw}\,\nu.
  \]
Whole-sequence laws use Mathlib's `iIndepFun.hasLaw_infinitePi` directly,
including its weaker joint AEMeasurable hypothesis. The finite-sum identity combines the characteristic
function formula for IID sums with Mathlib's uniqueness theorem for
characteristic functions.
-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- The sum of the first `n` coordinates of the canonical i.i.d. sequence
has the `n`-fold convolution power of its common law. -/
theorem iidSequenceLaw_map_sum_range_eq_convPower
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (n : ℕ) :
    (iidSequenceLaw ν).map
      (fun sequence : ℕ → ℝ => ∑ k ∈ Finset.range n, sequence k) =
        MeasureTheory.Measure.convPower ν n := by
  apply Measure.ext_of_charFun
  ext t
  rw [iidSequenceLaw_charFun_sum, Measure.charFun_convPower]

end ProbabilityTheory

end
