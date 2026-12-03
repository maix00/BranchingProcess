/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.IndepIncrements.Corridor.Blocks
public import BranchProc.Probability.Process.IndepIncrements.Corridor.EndpointBlocks
public import BranchProc.Probability.Process.IndepIncrements.Corridor.Concatenation

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.NNReal _root_.ENNReal

-- No zero-start, stable-law, path-regularity, or initial-measurability input.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hs : HasStationaryIncrements X P) (T ℓ : ℝ≥0) (hℓ : 0 < ℓ) (l u : ℝ) :
    P (fullSegmentCorridorEvent X 0 T l u) ≤
      P (rationalHorizonTubeEvent X ℓ (u - l)) ^ ⌊(T : ℝ) / ℓ⌋₊ :=
  BranchProc.ProbabilityTheory.HasIndepIncrements.measure_fullCorridor_le_pow_floor_div (h := h) hs T ℓ hℓ l u

-- The lower bound pays for complete blocks covering the requested horizon.
-- T<ℓ and a zero-length requested horizon are both permitted.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hs : HasStationaryIncrements X P) (hm : ∀ t, AEMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (T ℓ : ℝ≥0) (N : ℕ) (hN : 0 < N) (hcover : T ≤ (N : ℝ≥0) * ℓ)
    (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    (⨅ i : Fin 7, P (fullSegmentCorridorIocReturnEvent X 0 ℓ (-a) a
      ((Corridor.EndpointBlocks.shift i - 1) * ε * a)
      ((Corridor.EndpointBlocks.shift i + 1) * ε * a))) ^ N ≤
      P (fullSegmentCorridorEvent X 0 T (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε))) :=
  BranchProc.ProbabilityTheory.HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor_of_cover (h := h) hs hm hc T ℓ N hN hcover a ε ha hε

-- Fractional-prefix identity includes total=0 and never assumes regularity.
example {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (start : ℝ≥0)
    (f : unitInterval) (l u : ℝ) (ω : Ω) :
    ω ∈ fullSegmentCorridorEvent X start 0 l u ↔
      ∃ margin > 0, ∀ t : unitInterval, t ≤ f →
        l + margin ≤ segmentIncrement X start 0 ω t ∧
          segmentIncrement X start 0 ω t ≤ u - margin := by
  simpa only [zero_mul] using mem_fullSegmentCorridorEvent_prefix_iff X start 0 f l u ω

#print axioms BranchProc.ProbabilityTheory.mem_fullSegmentCorridorEvent_iff_forall_le
#print axioms BranchProc.ProbabilityTheory.mem_fullSegmentCorridorEvent_prefix_iff
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.rationalSegment_identDistrib
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_fullCorridor_le_pow_rangeBlocks
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_fullCorridor_le_pow_floor_div
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_fullEntrance_inter_continuation
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_fullReturn_inter_return
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_fullCorridor_ge_entrance_mul_fullCorridor
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.pow_le_measure_prefixCorridorReturn_of_bins
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor_of_cover
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor_of_horizon

#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_corridor_mul_le_card_mul_return
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.exists_card_mul_return_bound_of_uniform_continuation
