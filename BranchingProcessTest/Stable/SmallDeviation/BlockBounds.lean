module

public import Probability.Process.IndepIncrements.Corridor.EndpointBlocks
public import Probability.Process.IndepIncrements.Corridor.Blocks
public import Probability.Process.Stable.SmallDeviation.Blocks.Upper.ArbitraryHorizon

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

#check ProbabilityTheory.IsStableLevyProcess.measure_rationalTube_le_pow_floor_inv_horizon
#check ProbabilityTheory.HasIndepIncrements.measure_fullCorridor_le_pow_floor_div
#check
  ProbabilityTheory.HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor_of_horizon

example {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ} {μ : Measure ℝ} {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : ProbabilityTheory.IsStableLevyProcess α μ X P)
    (a c : ℝ) (hc : 0 < c) :
    P (ProbabilityTheory.fullSegmentCorridorEvent X 0 1 (-a) a) ≤
      (P (ProbabilityTheory.rationalHorizonTubeEvent X
        ⟨c, hc.le⟩ (2 * a))) ^ ⌊c⁻¹⌋₊ :=
  by
    let duration : ℝ≥0 := ⟨c, hc.le⟩
    have hduration : (duration : ℝ) = c := rfl
    have hbound := h.increments.indepIncrements.measure_fullCorridor_le_pow_floor_div
      h.toIsLevyProcess.stationaryIncrements 1 duration (show 0 < duration from hc) (-a) a
    simpa only [NNReal.coe_one, hduration, one_div, sub_neg_eq_add, ← two_mul] using hbound

example {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ} {μ : Measure ℝ} {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : ProbabilityTheory.IsStableLevyProcess α μ X P)
    (a ε c : ℝ) (ha : 0 < a) (hε : 0 < ε)
    (hc : 0 < c) :
    (⨅ i : Fin 7, P (ProbabilityTheory.fullSegmentCorridorIocReturnEvent X 0
      ⟨c, hc.le⟩ (-a) a
      ((ProbabilityTheory.Corridor.EndpointBlocks.shift i - 1) * ε * a)
      ((ProbabilityTheory.Corridor.EndpointBlocks.shift i + 1) * ε * a))) ^
        (⌊c⁻¹⌋₊ + 1) ≤
      P (ProbabilityTheory.fullSegmentCorridorEvent X 0 1
        (-(a * (1 + 4 * ε))) (a * (1 + 4 * ε))) :=
  h.increments.indepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor_of_horizon
    h.toIsLevyProcess.stationaryIncrements
    (fun t => h.increments.aemeasurable_eval t) h.ae_cadlag a ε c ha hε hc

#print axioms ProbabilityTheory.IsStableLevyProcess.measure_rationalTube_le_pow_floor_inv_horizon
#print axioms ProbabilityTheory.HasIndepIncrements.measure_fullCorridor_le_pow_floor_div
#print axioms ProbabilityTheory.HasIndepIncrements.iInf_sevenBlockEndpointProbability_pow_le_corridor_of_horizon
