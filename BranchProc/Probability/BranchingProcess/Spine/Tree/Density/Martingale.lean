/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Limit
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.Weight
import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Normalization

namespace BranchProc

/-!
# The ancestral density martingale

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine`:

* `martingale_totalWeight` proves that `M_n = (totalWeight h n H_n).toReal`
  is a native `Martingale` in `State.treeFiltration`, under the original
  canonical state-tree law started at a finite positive-weight state.

The weight is measurable and mean harmonic at finite positive-weight states.
Child slots are countable with measurable singletons; state spaces are arbitrary.
No second moment, uniform integrability or global density at infinity is assumed.
This packages Zhan Shi, *Branching Random Walks* (2015), §4.3, Lemma 4.1,
DOI 10.1007/978-3-319-25372-5. The theorem specializes the arbitrary local-bias
density martingale; no second conditional-expectation proof is maintained.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingProcess.Spine
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal

variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

/-- The finite-generation ancestral mass is the density martingale of the
existing changed tree law (Shi, Lemma 4.1), without uniform integrability. -/
theorem martingale_totalWeight
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞}) :
    Martingale (fun n t => (totalWeight h n (State.treeHistory n t)).toReal)
      (State.treeFiltration (ι := ι)) (State.treeKernel Q (some s.1)) := by
  exact LocalBias.martingale_totalWeight Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s

end ProbabilityTheory.BranchingProcess.Spine
