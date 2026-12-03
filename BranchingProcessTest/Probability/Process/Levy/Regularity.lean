/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.Regularity

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

/-!
Regression for the source right-continuous model. The first interface permits
an arbitrary random starting value; the second derives coordinate measurability
from zero start and stationary increment laws. Neither test supplies a moment,
scalar attraction, a measurable path map, left limits or state-space separability.
-/

example {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → E}
    (h : HasIndepIncrements X P) (hs : HasStationaryIncrements X P)
    (hm : ∀ t, AEMeasurable (X t) P)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ l, Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 l) :=
  (BranchProc.ProbabilityTheory.HasIndepIncrements.ae_isCadlag_of_rightContinuous (h := h) hs hm hr).mono fun _ hc => hc.tendsto_nhdsLT

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (h : HasIndepIncrements X P) (hs : HasStationaryIncrements X P)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) : IsLevyProcess X P :=
  IsLevyProcess.of_rightContinuous h0 h hs hr

-- The maximum estimate itself does not require completeness, zero start or moments.
example {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → E}
    (h : HasIndepIncrements X P) (hs : HasStationaryIncrements X P)
    (hm : ∀ t, AEMeasurable (X t) P)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s d : ℝ≥0, d ≤ δ →
      P {ω | ∃ t ∈ Set.Icc s (s + d), a < ‖X t ω - X s ω‖} ≤
        ENNReal.ofReal (C * d) :=
  BranchProc.ProbabilityTheory.HasIndepIncrements.exists_linear_shortMaximum_bound (h := h) hs hm hr ha

#print axioms BranchProc.Skorokhod.exists_leftLimit_of_doubleExcursionBounds
#print axioms BranchProc.Skorokhod.isCadlag_of_rightContinuous_of_doubleExcursionBounds
#print axioms BranchProc.IsCadlag.of_unitInterval_restrictions
#print axioms BranchProc.ProbabilityTheory.ae_isCadlag_of_doubleExcursionFailure_tendsto_zero
#print axioms BranchProc.ProbabilityTheory.exists_shortIncrement_probability_bound_of_rightContinuous
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_boundedMaximum_le_incrementBound_pow
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalMaximum_le_of_incrementBound
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.exists_linear_shortIncrement_bound
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.exists_linear_shortMaximum_bound
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_doubleExcursionFailure_le_of_shortMaximum
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.ae_isCadlag_of_linear_shortMaximum
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.ae_isCadlag_of_rightContinuous
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.of_rightContinuous
