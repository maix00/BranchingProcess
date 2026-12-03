/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.FiniteGeneration
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Conditional

namespace BranchProc

/-!
# Conditional location of the spine given the untyped tree

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine`:

* `condLExp_treeKernel_fixedAddress` proves
  `P(wₙ=z | Hₙ) = W_z(Hₙ)/∑_u W_u(Hₙ)` almost surely for the canonical
  distinguished tree. Here `Hₙ = untypedHistory Subtype.val n`; the information includes
  the entire untyped tree through depth `n`, rather than only the spine path.
* `condLExp_treeKernel_spinePrefix` gives the same conditional location for
  the measurable address observation of the actual spine, using its almost
  sure identification with the tagged-node event.
* `ae_treeKernel_totalWeight` proves `0 < ∑_u W_u(Hₙ) < ∞` almost surely
  under the changed tree law, so this conditional ratio is well-defined.

This is Zhan Shi, *Branching Random Walks* (2015), §4.4, Theorem 4.4(i),
(4.9), proved in §4.5 using (4.12), DOI 10.1007/978-3-319-25372-5.
The entries specialize the general local-bias conditional formulas; the unique
finite-history RN argument is in `LocalBias.Density.Conditional`.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingProcess.Spine
open _root_.ProbabilityTheory

open _root_.Classical _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.Finset _root_.Preorder
open scoped _root_.ENNReal

/-- Shi Theorem 4.4(i), (4.9), conditioned on the full untyped finite tree. -/
theorem condLExp_treeKernel_fixedAddress {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞}) (n : ℕ) (z : Fin n → ι) :
    let P := treeKernel Q hh harmonic (some (Sum.inr s))
    P⁻[(fun t => if (t (List.ofFn z)).any Sum.isRight = true then 1 else 0) |
      MeasurableSpace.comap (untypedHistory Subtype.val n) inferInstance] =ᵐ[P]
      fun t => addressWeight h n z (untypedHistory Subtype.val n t) /
        totalWeight h n (untypedHistory Subtype.val n t) := by
  exact LocalBias.condLExp_treeKernel_fixedAddress Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s n z

/-- The denominator in Shi (4.9) is positive and finite under the changed tree law. -/
theorem ae_treeKernel_totalWeight {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞}) (n : ℕ) :
    ∀ᵐ t ∂treeKernel Q hh harmonic (some (Sum.inr s)),
      totalWeight h n (untypedHistory Subtype.val n t) ≠ 0 ∧
        totalWeight h n (untypedHistory Subtype.val n t) ≠ ∞ := by
  exact LocalBias.ae_treeKernel_totalWeight Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s n

/-- Shi (4.9), written with the measurable prefix of the actual realized spine. -/
theorem condLExp_treeKernel_spinePrefix {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞}) (defaultChild : ι) (n : ℕ) (z : Fin n → ι) :
    let P := treeKernel Q hh harmonic (some (Sum.inr s))
    P⁻[(fun t => if spinePrefix defaultChild t n = z then 1 else 0) |
      MeasurableSpace.comap (untypedHistory Subtype.val n) inferInstance] =ᵐ[P]
      fun t => addressWeight h n z (untypedHistory Subtype.val n t) /
        totalWeight h n (untypedHistory Subtype.val n t) := by
  exact LocalBias.condLExp_treeKernel_spinePrefix Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s defaultChild n z

end ProbabilityTheory.BranchingProcess.Spine

end
