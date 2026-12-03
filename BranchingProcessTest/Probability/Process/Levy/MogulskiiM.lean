/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Theorems

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Skorokhod _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.Topology _root_.NNReal _root_.ENNReal

/- Index two is included without a source finite-variance assumption. The
source is only a.e. right continuous, and the arbitrary relative-M target
has no measurability, boundary-nullity or assumed energy-limit premise. -/
example
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hstationary : HasStationaryIncrements X P)
    (hstart : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess (2 : ℝ) (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hinverse : Tendsto (fun n => stableScaleTime (2 : ℝ) (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / normalization n) atTop (nhds 0))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    {G : Set (CadlagPath unitInterval ℝ)}
    (hG : HasRelativeVanishingEnergyGapApproximation (2 : ℝ) terminalLeftPathSpace G) :
    let paths := fun n ω => Skorokhod.scalePath (scale n)⁻¹
      (Process.Path.Cadlag.pathMap (fun t ω => X ((n : ℝ≥0) * unitInterval.toNNReal t) ω) ω)
    ∃ C : ℝ, C < 0 ∧ HasStableProcessEscapeRate (2 : ℝ) (μ : Measure ℝ)
        (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      ∃! H : ℝ,
        ∃ A : RelativeFiniteCorridorUnionApproximation (2 : ℝ) terminalLeftPathSpace G,
          ∃ hLimits : RelativeFiniteCorridorUnionEnergyLimits A,
            H = hLimits.commonEnergy ∧
            (0 < H ∧ H ≤ (A.inner 0).realEnergy) ∧
            (∀ᶠ n : ℕ in atTop, 0 < (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | paths n ω ∈ G}).toReal) ∧
            (∀ᶠ n : ℕ in atTop, 0 < (P {ω | paths n ω ∈ G}).toReal) ∧
            Tendsto (fun n => stableScaleTime (2 : ℝ) (ν : Measure ℝ) (scale n) / (n : ℝ) *
              Real.log (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | paths n ω ∈ G}).toReal)
              atTop (nhds (C * 2 ^ (2 : ℝ) * H)) ∧
            Tendsto (fun n => stableScaleTime (2 : ℝ) (ν : Measure ℝ) (scale n) / (n : ℝ) *
              Real.log (P {ω | paths n ω ∈ G}).toReal)
              atTop (nhds (C * 2 ^ (2 : ℝ) * H)) := by
  exact BranchProc.ProbabilityTheory.HasIndepIncrements.approximableSet_innerOuterRate_of_stable_attraction (h := h) hstationary hstart hright ν μ hν hY hDOA
    (by intro hbad; norm_num at hbad) hinverse hscale hsmall hcdf hG

#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.finiteCorridorUnion_rate
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.approximableSet_innerOuterRate_of_stable_attraction
