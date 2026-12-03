/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module


public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.ManyToOne
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.FiniteGeneration

namespace BranchProc

/-!
# Harmonic specializations of locally biased line mass

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.StoppingLine`:

* `lintegral_mass_eq` gives `E[W_L] = P_spine(hit L)`.
* `lintegral_mass_le_one` gives `E[W_L] ≤ 1`.
* `lintegral_mass_eq_one_iff` identifies expectation preservation with almost-sure spine entrance.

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
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching Combinatorics.UlamHarris
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine (mass truncatedMass spineHit)
open scoped _root_.ENNReal
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]
set_option backward.isDefEq.respectTransparency false

/-- Harmonic specialization of `LocalBias.StoppingLine.lintegral_mass_eq`. -/
theorem lintegral_mass_eq
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hsimple : ∀ u : List ι,
      MeasurableSet[State.treeFiltration u.length] {t | ((), u) ∈ L t}) :
    (∫⁻ t, mass (LocalBias.ofWeight h) L t ∂State.treeKernel Q (some s.1)) =
      (treeKernel Q hh harmonic (some (Sum.inr s))) (spineHit (bias := LocalBias.ofWeight h) L) := by
  exact LocalBias.StoppingLine.lintegral_mass_eq Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hsimple

/-- Harmonic specialization of `LocalBias.StoppingLine.lintegral_mass_le_one`. -/
theorem lintegral_mass_le_one
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hsimple : ∀ u : List ι,
      MeasurableSet[State.treeFiltration u.length] {t | ((), u) ∈ L t}) :
    (∫⁻ t, mass (LocalBias.ofWeight h) L t ∂State.treeKernel Q (some s.1)) ≤ 1 := by
  exact LocalBias.StoppingLine.lintegral_mass_le_one Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hsimple

/-- Harmonic specialization of `LocalBias.StoppingLine.lintegral_mass_eq_one_iff`. -/
theorem lintegral_mass_eq_one_iff
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hsimple : ∀ u : List ι,
      MeasurableSet[State.treeFiltration u.length] {t | ((), u) ∈ L t}) :
    (∫⁻ t, mass (LocalBias.ofWeight h) L t ∂State.treeKernel Q (some s.1)) = 1 ↔
      (treeKernel Q hh harmonic (some (Sum.inr s))) (spineHit (bias := LocalBias.ofWeight h) L) = 1 := by
  exact LocalBias.StoppingLine.lintegral_mass_eq_one_iff Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hsimple

end ProbabilityTheory.BranchingProcess.Spine.StoppingLine
