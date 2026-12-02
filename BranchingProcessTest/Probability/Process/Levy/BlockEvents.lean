/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

import Probability.Process.Levy.DomainOfAttraction.Corridor.BlockEvents
import Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Endpoint

open Filter MeasureTheory ProbabilityTheory Skorokhod
open scoped Topology NNReal

/-!
The moving-scale mapping theorem includes zero and negative limiting factors;
positivity belongs only to event-coordinate division. The horizon-law bridge
also includes the zero physical horizon. Named axiom reports cover the common
path-law transfer, both event bounds and the open stable endpoint rate.
-/

example {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (CadlagPath unitInterval ℝ)}
    {μ : ProbabilityMeasure (CadlagPath unitInterval ℝ)}
    (hμ : Tendsto μs l (nhds μ)) {c : ι → ℝ}
    (hc : Tendsto c l (nhds 0)) :
    Tendsto (fun i => (μs i).map (scalePath (c i))) l
      (nhds (μ.map (scalePath 0))) :=
  ProbabilityMeasure.tendsto_map_scalePath hμ hc

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P) :
    (h.unitIntervalPathLaw 0 : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenIntervalEndsIn (-1) 1 (-1) 1) = 1 := by
  rw [h.unitIntervalPathLaw_measure_rangeInOpenIntervalEndsIn]
  have hevent : fullSegmentCorridorReturnEvent X 0 0 (-1) 1 (-1) 1 = Set.univ := by
    ext ω
    simp only [fullSegmentCorridorReturnEvent, segmentCorridorEndpointEvent,
      fullSegmentCorridorEvent, segmentIncrement, zero_mul, zero_add, sub_self,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_univ, iff_true]
    refine ⟨⟨1 / 2, by norm_num, fun _ => by norm_num⟩, by norm_num⟩
  rw [hevent, measure_univ]

#print axioms MeasureTheory.ProbabilityMeasure.tendsto_map_scalePath
#print axioms ProbabilityTheory.IsLevyProcess.tendsto_scaledPathLaw_of_timeRatio
#print axioms ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_oscillationInOpenTube
#print axioms ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_scaled_oscillationInOpenTube
#print axioms ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_rangeInOpenIntervalEndsIn
#print axioms ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_scaled_rangeInOpenIntervalEndsIn
#print axioms ProbabilityTheory.IsLevyProcess.endpoint_probability_liminf_of_timeRatio
#print axioms ProbabilityTheory.IsLevyProcess.range_probability_limsup_of_timeRatio
#print axioms ProbabilityTheory.IsStableClockProcessLaw.tendsto_inv_rpow_mul_log_openEndpoint
