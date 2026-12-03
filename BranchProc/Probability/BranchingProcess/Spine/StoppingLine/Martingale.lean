/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module


public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Martingale
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.FiniteGeneration

namespace BranchProc

/-!
# Harmonic specializations of locally biased line mass

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.StoppingLine`:

* `martingale_truncatedMass` specializes the frozen line-mass martingale.
* `ae_truncatedMass_eq` identifies the frozen and truncated line masses almost surely.
* `integral_truncatedMass` gives `E[S_n] = 1`.
* `ae_tendsto_truncatedMass` gives convergence to the native filtration limit process.

All constructions belong to `LocalBias.StoppingLine`; the local factor is
`LocalBias.ofWeight h`. These results specialize its single proof for general
measurable normalized family-dependent bias, preserving the harmonic interfaces
without another line-mass definition or probabilistic argument.
Membership in the line is observed at the node's generation; optionality,
bounded depth, path coverage and higher moments are not added.
See Biggins and Kyprianou, *Measure change in multitype branching* (2004),
Lemmas 14.1 and 14.3, pp. 577–579, DOI 10.1239/aap/1086957585.
The recovered harmonic route is retained in `LiteratureProofTest/BigginsKyprianou2004`.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.StoppingLine
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine (mass truncatedMass)
open scoped _root_.ENNReal
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]
set_option backward.isDefEq.respectTransparency false

/-- Harmonic specialization of `LocalBias.StoppingLine.martingale_truncatedMass`. -/
theorem martingale_truncatedMass
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List ι,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t}) :
    Martingale (truncatedMass (LocalBias.ofWeight h) L) (State.treeFiltration (ι := ι))
      (State.treeKernel Q (some s.1)) := by
  exact LocalBias.StoppingLine.martingale_truncatedMass Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hs

/-- Harmonic specialization of `LocalBias.StoppingLine.ae_truncatedMass_eq`. -/
theorem ae_truncatedMass_eq
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    (L : (List ι → Option S) → Set (Unit × List ι))
    (hL : ∀ t, RootIndexed.IsLine (L t)) (n : ℕ) :
    (fun t => truncatedMass (LocalBias.ofWeight h) L n t) =ᵐ[State.treeKernel Q (some s.1)]
      (fun t => (mass (LocalBias.ofWeight h) (fun x => RootIndexed.Line.truncate (L x) n) t).toReal) := by
  exact LocalBias.StoppingLine.ae_truncatedMass_eq Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s L hL n

/-- Harmonic specialization of `LocalBias.StoppingLine.integral_truncatedMass`. -/
theorem integral_truncatedMass
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List ι,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t}) (n : ℕ) :
    (∫ t, truncatedMass (LocalBias.ofWeight h) L n t ∂State.treeKernel Q (some s.1)) = 1 := by
  exact LocalBias.StoppingLine.integral_truncatedMass Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hs n

/-- Harmonic specialization of `LocalBias.StoppingLine.ae_tendsto_truncatedMass`. -/
theorem ae_tendsto_truncatedMass
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List ι,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t}) :
    ∀ᵐ t ∂State.treeKernel Q (some s.1),
      Filter.Tendsto (fun n => truncatedMass (LocalBias.ofWeight h) L n t) Filter.atTop
        (nhds (State.treeFiltration.limitProcess (truncatedMass (LocalBias.ofWeight h) L)
          (State.treeKernel Q (some s.1)) t)) := by
  exact LocalBias.StoppingLine.ae_tendsto_truncatedMass Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hs

end ProbabilityTheory.BranchingProcess.Spine.StoppingLine
