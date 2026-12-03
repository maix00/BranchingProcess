/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.Tree.Ray
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Observation

namespace BranchProc

/-!
# Realized-spine observations for harmonic weights

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine`:

* `ae_treeKernel_spineRay` proves this measurable observation is almost surely
  the actual realized spine: `distinguishedNodes t = range(prefix(spineRay t))`.
* `ae_treeKernel_spinePrefix` proves
  `spinePrefix t n = z ↔ t(ofFn z) has the distinguished role`, almost surely.


This reads the existing tagged tree in Zhan Shi, *Branching Random Walks*
(2015), Chapter 4, §4.4, Theorem 4.4(ii), (4.10),
DOI 10.1007/978-3-319-25372-5. It introduces no additional tree or ray law.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingProcess.Spine
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.Combinatorics.UlamHarris
open scoped _root_.ENNReal

/-- The canonical tree's measurable address observation is its actual distinguished ray. -/
theorem ae_treeKernel_spineRay {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : ProbabilityTheory.Kernel S (Combinatorics.Branching.Step ι S))
    [ProbabilityTheory.IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞}) (defaultChild : ι) :
    ∀ᵐ t ∂treeKernel Q hh harmonic (some (Sum.inr s)),
      IsRay (distinguishedNodes t) (spineRay defaultChild t) ∧
        distinguishedNodes t = Set.range (lineagePrefix (spineRay defaultChild t)) := by
  exact LocalBias.ae_treeKernel_spineRay Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s defaultChild

/-- The measurable prefix observation and distinguished-node event describe the same spine. -/
theorem ae_treeKernel_spinePrefix {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : ProbabilityTheory.Kernel S (Combinatorics.Branching.Step ι S))
    [ProbabilityTheory.IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞}) (defaultChild : ι) :
    ∀ᵐ t ∂treeKernel Q hh harmonic (some (Sum.inr s)), ∀ n (z : Fin n → ι),
      spinePrefix defaultChild t n = z ↔ (t (List.ofFn z)).any Sum.isRight = true := by
  exact LocalBias.ae_treeKernel_spinePrefix Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s defaultChild

end ProbabilityTheory.BranchingProcess.Spine

end
