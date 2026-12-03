/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.MeasureTheory.FiniteProduct
public import BranchProc.Probability.Process.Levy.PathLaw.Partition.Range
public import BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Partition.Lower
public import BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Partition.Scaling

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Partition.Energy

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

/- Actual source law, strict knot constraints, extended boundaries and native
energy normalization. No source moment or boundary-nullity input. -/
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
    (hsmall : Tendsto (fun n => scale n / normalization n) atTop (nhds 0))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    {C : ℝ} (hRange : HasStableProcessEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)
    (c : ContinuousAdmissibleStepCorridor)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      0 < (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ)) ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet c.upper c.lower) ∧
      C * 2 ^ α * (c.energy α).toReal - ε ≤
        stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
          (((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ)) ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet c.upper c.lower)).toReal) := by
  exact h.eventually_corridorLog_ge_energyRate ν μ hν hY hDOA hcenter hinverse
    hscale hsmall hcdf hRange c hε


/- The exact step-corridor rate has no moment, boundary atom, positive-event,
start-admissibility or trace-separation premise beyond its native source and
continuous-admissible corridor objects. The stable index remains arbitrary. -/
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
    (hsmall : Tendsto (fun n => scale n / normalization n) atTop (nhds 0))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    {C : ℝ} (hRange : HasStableProcessEscapeRate α (μ : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C)
    (c : ContinuousAdmissibleStepCorridor) :
    (∀ᶠ n : ℕ in atTop,
      0 < (h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
        ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet c.upper c.lower)) ∧
    Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) * Real.log
      ((h.unitIntervalPathLaw (n : ℝ≥0) : Measure (CadlagPath unitInterval ℝ))
        ((Skorokhod.scalePath (scale n)⁻¹) ⁻¹' corridorSet c.upper c.lower)).toReal)
      atTop (nhds (C * 2 ^ α * (c.energy α).toReal)) := by
  exact h.tendsto_corridorLog_eq_energyRate ν μ hν hY hDOA hcenter hinverse
    hscale hsmall hcdf hRange c

#print axioms BranchProc.ProbabilityTheory.eventually_mul_log_measure_ge_sum_of_product_le
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.iIndepFun_scaledNormalizedCommonPartitionCellPaths
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_scalePath_preimage_corridorSet_ge_coreReturnProduct
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_cellIocReturn
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.cellIocReturn_logRate_of_stable_attraction
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.eventually_corridorLog_ge_energyRate
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_set_le_pow_rangeBlocks
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.measure_range_le_pow_rangeBlocks
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.identDistrib_cellIncrements
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_cellRange_le
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.eventually_corridorLog_le_energyRate
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.tendsto_corridorLog_eq_energyRate
