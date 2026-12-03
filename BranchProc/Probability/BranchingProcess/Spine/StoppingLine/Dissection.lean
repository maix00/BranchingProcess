/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Dissection
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.FiniteGeneration

namespace BranchProc

/-!
# Harmonic specializations of weighted dissection

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.StoppingLine`:

* `isL1Dissecting_iff_lintegral_mass_eq_one` identifies weighted dissection
  with normalized expected mass one.
* `isL1Dissecting_iff_spineHit` identifies it with almost-sure spine entrance.
* `martingale_mass_of_isL1Dissecting` and `ae_tendsto_mass_of_isL1Dissecting`
  give the native mass martingale and its a.s. finite limit along increasing
  weighted-dissecting optional lines.

The predicate and proofs belong to `LocalBias.StoppingLine`; no parallel
harmonic dissection object is introduced. Weights are normalized by the initial
harmonic weight. This specializes Kyprianou, *Martingale convergence and the
stopped branching random walk* (2000), Definition 3, Theorem 6 and Corollaries
7–8, pp. 409–413, DOI 10.1007/s004409900036. Identification with the ordinary
generation limit requires additional hypotheses and is not asserted here.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.StoppingLine
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Filter
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine (mass IsL1Dissecting spineHit)
open scoped _root_.ENNReal _root_.Topology
variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
  [Countable α] [MeasurableSingletonClass α]
local notation "initialInformation" => MeasurableSpace.comap
  (State.rootStates (Root := Unit) (α := α) (S := S)) inferInstance
local notation "reproductionInformation" => fun u : Unit × List α =>
  MeasurableSpace.comap (State.offspringStates (S := S) u) inferInstance
local notation "readTree" => fun x : Π k : ℕ, (Unit × (Fin k → α)) → Option S =>
  fun u => State.stateAt ((), u) x
set_option backward.isDefEq.respectTransparency false

/-- Harmonic specialization of `LocalBias.StoppingLine.isL1Dissecting_iff_lintegral_mass_eq_one`. -/
theorem isL1Dissecting_iff_lintegral_mass_eq_one
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) :
    IsL1Dissecting (LocalBias.ofWeight h) L (State.treeKernel Q (some s.1)) ↔
      (∫⁻ t, mass (LocalBias.ofWeight h) L t ∂State.treeKernel Q (some s.1)) = 1 := by
  exact LocalBias.StoppingLine.isL1Dissecting_iff_lintegral_mass_eq_one Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL

/-- Harmonic specialization of `LocalBias.StoppingLine.isL1Dissecting_iff_spineHit`. -/
theorem isL1Dissecting_iff_spineHit
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x))) :
    IsL1Dissecting (LocalBias.ofWeight h) L (State.treeKernel Q (some s.1)) ↔
      (LocalBias.treeKernel Q (LocalBias.ofWeight h)
        (LocalBias.ofWeight_isAdmissible Q hh harmonic) (some (Sum.inr s))) (spineHit L) = 1 := by
  exact LocalBias.StoppingLine.isL1Dissecting_iff_spineHit Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL

/-- Harmonic specialization of `LocalBias.StoppingLine.martingale_mass_of_isL1Dissecting`. -/
theorem martingale_mass_of_isL1Dissecting
    {I : Type*} [Preorder I]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : I → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ i, Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L i (readTree x)))
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (hd : ∀ i, IsL1Dissecting (LocalBias.ofWeight h) (L i) (State.treeKernel Q (some s.1))) :
    Martingale (fun i x => (mass (LocalBias.ofWeight h) (L i) (readTree x)).toReal)
      (Tree.IsOptionalLine.filtration hL (fun i j hij x => hmono i j hij (readTree x)))
      (State.pathKernel Q (some s.1)) := by
  exact LocalBias.StoppingLine.martingale_mass_of_isL1Dissecting Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hmono hd

/-- Harmonic specialization of `LocalBias.StoppingLine.ae_tendsto_mass_of_isL1Dissecting`. -/
theorem ae_tendsto_mass_of_isL1Dissecting
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : ℕ → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ i, Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L i (readTree x)))
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t))
    (hd : ∀ i, IsL1Dissecting (LocalBias.ofWeight h) (L i) (State.treeKernel Q (some s.1))) :
    let F := Tree.IsOptionalLine.filtration hL (fun i j hij x => hmono i j hij (readTree x))
    let W := fun i x => (mass (LocalBias.ofWeight h) (L i) (readTree x)).toReal
    ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto (fun i => W i x) atTop
      (𝓝 (F.limitProcess W (State.pathKernel Q (some s.1)) x)) := by
  exact LocalBias.StoppingLine.ae_tendsto_mass_of_isL1Dissecting Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hmono hd

end ProbabilityTheory.BranchingProcess.Spine.StoppingLine
