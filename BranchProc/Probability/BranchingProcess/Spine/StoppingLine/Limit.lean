/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.Generation
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Limit.Sampling
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.FiniteGeneration

namespace BranchProc

/-!
# Harmonic line-mass limits and optional sampling

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.StoppingLine`:

* `tendsto_eLpNorm_one_truncatedMass` and `ae_tendsto_truncatedMass_of_mean_one`
  specialize mean and almost-sure convergence of generation-observable frozen mass.
* `truncatedMass_eq_condExp` gives `W_(L∧n)=E[W_L | F_n]`.
* `tendsto_eLpNorm_one_truncateMass` gives mean convergence for arbitrary optional lines.
* `condExp_optionalMass_le` requires no expected-mass preservation.
* `ae_tendsto_optionalMass` gives a finite a.s. mass limit without mean preservation.
* `condExp_optionalMass` gives `E[W_M | F_L]=W_L` when `L≤M` and `E W_M=1`.

These are specializations of the single general local-bias proof, not new mass
objects or independent arguments. Mass is normalized by the initial harmonic
weight; mean one is explicit. See Biggins–Kyprianou, *Measure change in multitype
branching* (2004), Lemmas 14.3–14.4, pp. 578–579, DOI 10.1239/aap/1086957585.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.StoppingLine
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Filter
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine (mass truncatedMass)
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

/-- Harmonic specialization of `LocalBias.StoppingLine.tendsto_eLpNorm_one_truncatedMass`. -/
theorem tendsto_eLpNorm_one_truncatedMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List α,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t})
    (hmean : (∫⁻ t, mass (LocalBias.ofWeight h) L t ∂State.treeKernel Q (some s.1)) = 1) :
    Tendsto (fun n => eLpNorm (fun t => truncatedMass (LocalBias.ofWeight h) L n t - (mass (LocalBias.ofWeight h) L t).toReal)
      1 (State.treeKernel Q (some s.1))) atTop (𝓝 0) := by
  exact LocalBias.StoppingLine.tendsto_eLpNorm_one_truncatedMass Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hs hmean

/-- Harmonic specialization of `LocalBias.StoppingLine.ae_tendsto_truncatedMass_of_mean_one`. -/
theorem ae_tendsto_truncatedMass_of_mean_one
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List α,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t})
    (hmean : (∫⁻ t, mass (LocalBias.ofWeight h) L t ∂State.treeKernel Q (some s.1)) = 1) :
    ∀ᵐ t ∂State.treeKernel Q (some s.1),
      Tendsto (fun n => truncatedMass (LocalBias.ofWeight h) L n t) atTop (𝓝 (mass (LocalBias.ofWeight h) L t).toReal) := by
  exact LocalBias.StoppingLine.ae_tendsto_truncatedMass_of_mean_one Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hs hmean

/-- Harmonic specialization of `LocalBias.StoppingLine.truncatedMass_eq_condExp`. -/
theorem truncatedMass_eq_condExp
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List α,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t})
    (hmean : (∫⁻ t, mass (LocalBias.ofWeight h) L t ∂State.treeKernel Q (some s.1)) = 1) (n : ℕ) :
    truncatedMass (LocalBias.ofWeight h) L n =ᵐ[State.treeKernel Q (some s.1)]
      (State.treeKernel Q (some s.1))[(fun t => (mass (LocalBias.ofWeight h) L t).toReal) | State.treeFiltration n] := by
  exact LocalBias.StoppingLine.truncatedMass_eq_condExp Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hs hmean n

/-- Harmonic specialization of `LocalBias.StoppingLine.tendsto_eLpNorm_one_truncateMass`. -/
theorem tendsto_eLpNorm_one_truncateMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x)))
    (hmean : (∫⁻ x, mass (LocalBias.ofWeight h) L (readTree x) ∂State.pathKernel Q (some s.1)) = 1) :
    Tendsto (fun n => eLpNorm (fun x =>
      (mass (LocalBias.ofWeight h) (fun t => RootIndexed.Line.truncate (L t) n) (readTree x)).toReal -
        (mass (LocalBias.ofWeight h) L (readTree x)).toReal) 1 (State.pathKernel Q (some s.1)))
      atTop (𝓝 0) := by
  exact LocalBias.StoppingLine.tendsto_eLpNorm_one_truncateMass Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hmean

/-- Harmonic specialization of `LocalBias.StoppingLine.condExp_optionalMass`. -/
theorem condExp_optionalMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L M : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x)))
    (hM : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => M (readTree x)))
    (hle : ∀ᵐ x ∂State.pathKernel Q (some s.1),
      RootIndexed.Line.Precedes (L (readTree x)) (M (readTree x)))
    (hmean : (∫⁻ x, mass (LocalBias.ofWeight h) M (readTree x) ∂State.pathKernel Q (some s.1)) = 1) :
    (State.pathKernel Q (some s.1))[
      (fun x => (mass (LocalBias.ofWeight h) M (readTree x)).toReal) | hL.measurableSpace]
      =ᵐ[State.pathKernel Q (some s.1)] fun x => (mass (LocalBias.ofWeight h) L (readTree x)).toReal := by
  exact LocalBias.StoppingLine.condExp_optionalMass Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hM hle hmean

/-- Harmonic specialization of `LocalBias.StoppingLine.condExp_optionalMass_le`. -/
theorem condExp_optionalMass_le
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L M : (List α → Option S) → Set (Unit × List α)}
    (hL : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L (readTree x)))
    (hM : Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => M (readTree x)))
    (hle : ∀ᵐ x ∂State.pathKernel Q (some s.1),
      RootIndexed.Line.Precedes (L (readTree x)) (M (readTree x))) :
    (State.pathKernel Q (some s.1))[
      (fun x => (mass (LocalBias.ofWeight h) M (readTree x)).toReal) | hL.measurableSpace]
      ≤ᵐ[State.pathKernel Q (some s.1)] fun x => (mass (LocalBias.ofWeight h) L (readTree x)).toReal := by
  exact LocalBias.StoppingLine.condExp_optionalMass_le Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hM hle

/-- Harmonic specialization of `LocalBias.StoppingLine.ae_tendsto_optionalMass`. -/
theorem ae_tendsto_optionalMass
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : ℕ → (List α → Option S) → Set (Unit × List α)}
    (hL : ∀ i, Tree.IsOptionalLine (Tree.linePast initialInformation reproductionInformation)
      (fun x => L i (readTree x)))
    (hmono : ∀ i j, i ≤ j → ∀ t, RootIndexed.Line.Precedes (L i t) (L j t)) :
    let F := Tree.IsOptionalLine.filtration hL (fun i j hij x => hmono i j hij (readTree x))
    let W := fun i x => (mass (LocalBias.ofWeight h) (L i) (readTree x)).toReal
    ∀ᵐ x ∂State.pathKernel Q (some s.1), Tendsto (fun i => W i x) atTop
      (𝓝 (F.limitProcess W (State.pathKernel Q (some s.1)) x)) := by
  exact LocalBias.StoppingLine.ae_tendsto_optionalMass Q (LocalBias.ofWeight h)
    (LocalBias.ofWeight_isAdmissible Q hh harmonic) s hL hmono

end ProbabilityTheory.BranchingProcess.Spine.StoppingLine
