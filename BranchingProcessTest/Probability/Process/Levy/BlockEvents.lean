/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Corridor.BlockEvents
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Endpoint

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Skorokhod
open scoped _root_.Topology _root_.NNReal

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

/- Both physical-time comparisons accept a bounded noninteger perturbation.
The reference mass need not be positive and no two-sided CDF hypothesis is used. -/
example
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    {a : ℝ} (ha : 0 < a) {m : ℕ → ℕ}
    (hmratio : Tendsto (fun n => (m n : ℝ) /
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (a ^ α)))
    (lower upper l u : ℝ) :
    (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenIntervalEndsIn (lower / a) (upper / a) (l / a) (u / a)) ≤
      atTop.liminf (fun n => P (fullSegmentCorridorReturnEvent X 0 ((m n : ℝ≥0) + 1 / 2)
        (lower * scale n) (upper * scale n) (l * scale n) (u * scale n))) ∧
    atTop.limsup (fun n => P (rationalHorizonTubeEvent X ((m n : ℝ≥0) + 1 / 2) (2 * scale n))) ≤
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ))
        (rangeTubeStartingAtZero ((2 + 1 / 2) / (2 * a))) := by
  let time (n : ℕ) : ℝ≥0 := (m n : ℝ≥0) + 1 / 2
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable hY.increments.strictlyStable
  have hκtop := (stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hY.increments.strictlyStable.isAlphaStable.alpha_pos
    hY.increments.strictlyStable.isAlphaStable.alpha_le_two hslow).comp hscale
  have hsmallTime := (tendsto_inv_atTop_zero.comp hκtop).const_mul (1 / 2 : ℝ)
  have hratio : Tendsto (fun n => (time n : ℝ) /
      stableScaleTime α (ν : Measure ℝ) (scale n)) atTop (nhds (a ^ α)) := by
    have hsum := hmratio.add hsmallTime
    simp only [mul_zero, add_zero] at hsum
    apply hsum.congr'
    filter_upwards [] with n
    change (m n : ℝ) / _ + (1 / 2 : ℝ) * _⁻¹ = ((m n : ℝ) + 1 / 2) / _
    dsimp only [Function.comp_def]
    ring
  exact ⟨h.endpoint_probability_liminf_of_timeRatio ν μ hν hY hDOA hcenter
      hinverse hscale ha hratio lower upper l u,
    h.range_probability_limsup_of_timeRatio ν μ hν hY hDOA hcenter
      hinverse hscale ha hratio 2 (by norm_num : (0 : ℝ) < 1 / 2)⟩

/- Only right continuity is required for the dense range-clock inclusion. -/
example {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : IsRightContinuous (fun t => X t ω)) {short long : ℝ≥0}
    (ht : short ≤ long) (width : ℝ) :
    ω ∈ rationalHorizonTubeEvent X long width → ω ∈ rationalHorizonTubeEvent X short width :=
  mem_rationalHorizonTubeEvent_mono_horizon X ω hc ht width

/- Restriction preserves a corridor, but need not preserve its terminal
window unless the terminal increment is controlled. -/
example : let X (t : ℝ≥0) (_ : Unit) : ℝ := t
    () ∈ fullSegmentCorridorReturnEvent X 0 1 (-1) 2 (1 / 2) (3 / 2) ∧
      () ∉ fullSegmentCorridorReturnEvent X 0 0 (-1) 2 (1 / 2) (3 / 2) := by
  dsimp only
  constructor
  · refine ⟨⟨1 / 2, by norm_num, ?_⟩, ?_⟩
    · intro t
      simp only [segmentIncrement, zero_add, one_mul, NNReal.coe_zero, sub_zero]
      change -1 + (1 / 2 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 - 1 / 2
      constructor <;> linarith [t.property.1, t.property.2]
    · norm_num [segmentIncrement]
  · intro hh
    have hx := hh.2.1
    norm_num [segmentIncrement] at hx

#print axioms BranchProc.MeasureTheory.ProbabilityMeasure.tendsto_map_scalePath
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.tendsto_scaledPathLaw_of_timeRatio
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_oscillationInOpenTube
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_scaled_oscillationInOpenTube
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_rangeInOpenIntervalEndsIn
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_scaled_rangeInOpenIntervalEndsIn
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.endpoint_probability_liminf_of_timeRatio
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.range_probability_limsup_of_timeRatio
#print axioms BranchProc.ProbabilityTheory.IsStableClockProcessLaw.tendsto_inv_rpow_mul_log_openEndpoint

#print axioms BranchProc.ProbabilityTheory.fullReturn_inter_small_terminalIncrement_subset_prefixReturn
#print axioms BranchProc.ProbabilityTheory.mem_rationalHorizonTubeEvent_mono_horizon
#print axioms BranchProc.IsRightContinuous.dist_le_of_dense
