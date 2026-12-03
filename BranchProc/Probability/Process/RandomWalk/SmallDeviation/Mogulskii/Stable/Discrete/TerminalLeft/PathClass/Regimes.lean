/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.TerminalLeft.PathClass.Rate
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Stable.Normalization
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Normal.PositiveNormalization
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLimit.RandomWalk
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Centering
import BranchProc.Probability.Distributions.Scaling
public import BranchProc.Probability.Distributions.Stable.Operations.Scaling
public import BranchProc.Probability.Distributions.Stable.Attraction.NormingRatios.Tauberian
import all BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Normal.Tightness.Basic
public import BranchProc.Probability.Distributions.Gaussian.Interval
public import BranchProc.Probability.Process.Stable.Brownian.PathLaw
public import BranchProc.Probability.Process.Stable.Levy
public import BranchProc.Probability.MeasureTheory.Asymptotics.SmallDeviation

import BranchProc.Probability.Distributions.Stable.Attraction.Normal.QuadraticTail
import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer

namespace BranchProc

/-!
# Terminal-left stable-domain Mogul'skii theorem

## Public declarations

This file assembles the terminal-left random-walk path convention from
the proved stable-domain inputs. The reference path law is induced from the
actual stable Lévy process, so callers do not supply a second path-law witness.

The public theorems in this module are:

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_sourceStableInputs`:
  the terminal-left path rate when the scale, tightness, and escape-rate inputs are
  given.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_source_index_lt_one`,
  `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_source_index_one`,
  `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_source_index_gt_one`, and
  `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_source_index_two`:
  the rate derived in the four stable-index regimes.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_rawSource_index_lt_one`,
  `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_rawSource_index_one`,
  `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_rawSource_index_gt_one`, and
  `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_rawSource_index_two`:
  the same conclusions from a raw attraction normalization.

For each result, the finite-step terminal-left path event has the rate
$\frac{\log\mathbb P_{\nu^{\otimes\mathbb N}}\{\omega:
\mathrm{terminalLeftNormalizedStepCadlagPathIcc}(\mathrm{scale},n,\omega)\in G\}}
{\mathrm{stableRateNormalization}(\alpha,\nu,\mathrm{scale},n)}
\to C2^\alpha H$, with a unique corridor energy $H$. The raw-normalization
results also provide the positive spatial rescaling of the reference stable
process.

These are stable-domain forms of A. A. Mogul'skii, “Small deviations in the
sample function space,” Theorem 1, equation (15), *Teoriya
Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765; English translation,
“Small Deviations in a Space of Trajectories,” *Theory of Probability and
Its Applications* 19(4) (1975), 726--736, DOI 10.1137/1119081.
-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

@[expose] public section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory

open ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable

/-- Terminal-left path-class theorem with slowly varying and tightness inputs
made explicit. The exact target event is measurable when `G` is Borel. -/
theorem tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_sourceStableInputs
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {normalization scale : ℕ → ℝ}
    (hscale : IsStableMogulskiiScale α ν normalization scale)
    (hα : 0 < α) (hα₂ : α ≤ 2)
    (hslow : Asymptotics.IsSlowlyVaryingAtTop
      (stableSlowVariation α ν))
    {XΩ : Type*} [MeasurableSpace XΩ]
    {X : ℝ≥0 → XΩ → ℝ} {Q : Measure XΩ} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (htightBase : IsTightMeasureSet
      (Set.range fun n => RandomWalk.normalizedStepPathLaw ν normalization n))
    {G : Set (CadlagPath unitInterval ℝ)} (hG : HasVanishingEnergyGapApproximation α G)
    (hGmeas : MeasurableSet G) :
    ∃ C, HasStableProcessEscapeRate α μ
      (hX.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      (∀ n : ℕ,
        NullMeasurableSet
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}
          (iidSequenceLaw ν)) ∧
      ∃! H : ℝ,
        (∃ A : FiniteCorridorUnionApproximation α G, ∃ hLimits : FiniteCorridorUnionEnergyLimits A,
          H = hLimits.commonEnergy) ∧
        Tendsto
          (fun n : ℕ => Real.log
            ((iidSequenceLaw ν {increment : ℕ → ℝ |
              RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
              stableRateNormalization α ν scale n)
          atTop (𝓝 (C * 2 ^ α * H)) := by
  have hP := hX.isStableClockProcessLaw_unitIntervalPathLaw
  obtain ⟨C, hEscape⟩ :=
    IsStableClockProcessLaw.hasStableProcessEscapeRate_of_isStableLevyProcess
      hP hX hcdf
  have hGnull : ∀ n : ℕ,
      NullMeasurableSet
        {increment : ℕ → ℝ |
          RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}
        (iidSequenceLaw ν) := by
    intro n
    exact (hGmeas.preimage
      (RandomWalk.measurable_terminalLeftNormalizedStepCadlagPathIcc scale n)).nullMeasurableSet
  have hresult := tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_sourceDiscreteStepCorridorRates
    hscale hα hα₂ hslow hEscape hX hcdf hDOA htightBase hG hGnull
  rcases hresult.2 with ⟨H, hH, hUnique⟩
  have hratePos := stableSmallDeviationRate_pos_eventually hscale hslow
  have hsource := tendsto_log_div_stableRateNormalization_of_neg hratePos hH.2
  have hcoef : -(smallDeviationEnergyCoefficient α C * H) = C * 2 ^ α * H := by
    dsimp [smallDeviationEnergyCoefficient]
    ring
  refine ⟨C, hEscape, hresult.1, H, ⟨hH.1, ?_⟩, ?_⟩
  · simpa [hcoef] using hsource
  · intro H' hH'
    apply hUnique H'
    refine ⟨hH'.1, ?_⟩
    have hnegative :=
      tendsto_log_div_probabilityRateDenominator_of_stableRateNormalization
        hratePos hH'.2
    have hcoef' : -(C * 2 ^ α * H') = smallDeviationEnergyCoefficient α C * H' := by
      dsimp [smallDeviationEnergyCoefficient]
      ring
    simpa [hcoef'] using hnegative

/-- Terminal-left stable-domain Mogul'skii theorem below index one. -/
theorem tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_source_index_lt_one
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {normalization scale : ℕ → ℝ}
    (hscale : IsStableMogulskiiScale α ν normalization scale)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    {XΩ : Type*} [MeasurableSpace XΩ]
    {X : ℝ≥0 → XΩ → ℝ} {Q : Measure XΩ} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    {G : Set (CadlagPath unitInterval ℝ)} (hG : HasVanishingEnergyGapApproximation α G)
    (hGmeas : MeasurableSet G) :
    ∃ C, HasStableProcessEscapeRate α μ
      (hX.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      (∀ n : ℕ,
        NullMeasurableSet
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}
          (iidSequenceLaw ν)) ∧
      ∃! H : ℝ,
        (∃ A : FiniteCorridorUnionApproximation α G, ∃ hLimits : FiniteCorridorUnionEnergyLimits A,
          H = hLimits.commonEnergy) ∧
        Tendsto
          (fun n : ℕ => Real.log
            ((iidSequenceLaw ν {increment : ℕ → ℝ |
              RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
              stableRateNormalization α ν scale n)
          atTop (𝓝 (C * 2 ^ α * H)) := by
  have hP := hX.isStableClockProcessLaw_unitIntervalPathLaw
  have hlimit : IsAlphaStable α μ := hP.strictlyStable.isAlphaStable
  have hα₂ : α < 2 := by linarith
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation hlimit hα₀ hα₂
  have htail := hDOA.isRegularlyVarying_twoSidedTail hlimit hα₀ hα₂
  have htightBase :=
    FunctionalLimit.Stable.isTightMeasureSet_range_normalizedStepPathLaw_of_index_lt_one
      hscale.stableNorming hα₀ hα₁ htail
  exact tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_sourceStableInputs
    hscale hα₀ (by linarith) hslow hX hcdf hDOA htightBase hG hGmeas

/-- The stable-domain rate for `0 < α < 1` from a raw attraction normalization
and an independent small-deviation scale. Reindexing the norming sequence
internally gives the canonical time normalization; the limiting law and
reference process receive the matching spatial rescaling. -/
theorem tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_rawSource_index_lt_one
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {normalization scale : ℕ → ℝ}
    (hsmall : Asymptotics.IsSmallDeviationScale scale normalization)
    {XΩ : Type*} [MeasurableSpace XΩ]
    {X : ℝ≥0 → XΩ → ℝ} {Q : Measure XΩ} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hα₀ : 0 < α) (hα₁ : α < 1)
    {G : Set (CadlagPath unitInterval ℝ)}
    (hG : HasVanishingEnergyGapApproximation α G)
    (hGmeas : MeasurableSet G) :
    ∃ q : ℝ, ∃ hq : 0 < q, ∃ C,
      HasStableProcessEscapeRate α (μ.map fun x => q * x)
        (((hX.spatialScale q hq).unitIntervalPathLaw) : Measure (CadlagPath unitInterval ℝ)) C ∧
      (∀ n : ℕ,
        NullMeasurableSet
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}
          (iidSequenceLaw ν)) ∧
      ∃! H : ℝ,
        (∃ A : FiniteCorridorUnionApproximation α G,
          ∃ hLimits : FiniteCorridorUnionEnergyLimits A,
            H = hLimits.commonEnergy) ∧
        Tendsto
          (fun n : ℕ => Real.log
            ((iidSequenceLaw ν {increment : ℕ → ℝ |
              RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
              stableRateNormalization α ν scale n)
          atTop (𝓝 (C * 2 ^ α * H)) := by
  have hα₂ : α < 2 := by linarith
  obtain ⟨_d, q, _hd, _hqEq, hq, _m, _hmPos, _hmratio, _normalization',
      hscale', _heq, hmap, _hlimit', hX', hDOA'⟩ :=
    exists_source_reindexed_mogulskii_inputs hsmall hX hDOA hα₂
  have hcdf' : 0 < cdf (μ.map fun x => q * x) 0 ∧
      cdf (μ.map fun x => q * x) 0 < 1 := by
    rw [cdf_map_mul (μ := μ) (r := q) (x := 0) hq, zero_div]
    exact hcdf
  obtain ⟨C, hEscape, hNull, H, hH, hUnique⟩ :=
    tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_source_index_lt_one
      hscale' hα₀ hα₁ hX' hcdf' hDOA' hG hGmeas
  exact ⟨q, hq, C, hEscape, hNull, H, hH, hUnique⟩

/-- Terminal-left stable-domain theorem at index one under the sine-centering
condition in Theorem 1, equation (15), of A. A. Mogul'skii. -/
theorem tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_source_index_one
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {normalization scale : ℕ → ℝ}
    (hscale : IsStableMogulskiiScale 1 ν normalization scale)
    {XΩ : Type*} [MeasurableSpace XΩ]
    {X : ℝ≥0 → XΩ → ℝ} {Q : Measure XΩ} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess 1 μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hcenter : IsMogulskiiIndexOneCentered ν normalization)
    {G : Set (CadlagPath unitInterval ℝ)} (hG : HasVanishingEnergyGapApproximation 1 G)
    (hGmeas : MeasurableSet G) :
    ∃ C, HasStableProcessEscapeRate 1 μ
      (hX.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      (∀ n : ℕ,
        NullMeasurableSet
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}
          (iidSequenceLaw ν)) ∧
      ∃! H : ℝ,
        (∃ A : FiniteCorridorUnionApproximation 1 G, ∃ hLimits : FiniteCorridorUnionEnergyLimits A,
          H = hLimits.commonEnergy) ∧
        Tendsto
          (fun n : ℕ => Real.log
            ((iidSequenceLaw ν {increment : ℕ → ℝ |
              RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
              stableRateNormalization 1 ν scale n)
          atTop (𝓝 (C * 2 ^ (1 : ℝ) * H)) := by
  have hP := hX.isStableClockProcessLaw_unitIntervalPathLaw
  have hlimit : IsAlphaStable 1 μ := hP.strictlyStable.isAlphaStable
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation hlimit (by norm_num) (by norm_num)
  have htail := hDOA.isRegularlyVarying_twoSidedTail hlimit (by norm_num) (by norm_num)
  have htightBase :=
    FunctionalLimit.Stable.isTightMeasureSet_range_normalizedStepPathLaw_of_index_one
      hscale.stableNorming htail hcenter
  exact tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_sourceStableInputs
    hscale (by norm_num) (by norm_num) hslow hX hcdf hDOA htightBase hG hGmeas

/-- Terminal-left stable-domain theorem for indices strictly between one and
two. -/
theorem tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_source_index_gt_one
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {normalization scale : ℕ → ℝ}
    (hscale : IsStableMogulskiiScale α ν normalization scale)
    (hα₀ : 0 < α) (hα₁ : 1 < α) (hα₂ : α < 2)
    {XΩ : Type*} [MeasurableSpace XΩ]
    {X : ℝ≥0 → XΩ → ℝ} {Q : Measure XΩ} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    {G : Set (CadlagPath unitInterval ℝ)} (hG : HasVanishingEnergyGapApproximation α G)
    (hGmeas : MeasurableSet G) :
    ∃ C, HasStableProcessEscapeRate α μ
      (hX.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      (∀ n : ℕ,
        NullMeasurableSet
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}
          (iidSequenceLaw ν)) ∧
      ∃! H : ℝ,
        (∃ A : FiniteCorridorUnionApproximation α G, ∃ hLimits : FiniteCorridorUnionEnergyLimits A,
          H = hLimits.commonEnergy) ∧
        Tendsto
          (fun n : ℕ => Real.log
            ((iidSequenceLaw ν {increment : ℕ → ℝ |
              RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
              stableRateNormalization α ν scale n)
          atTop (𝓝 (C * 2 ^ α * H)) := by
  have hP := hX.isStableClockProcessLaw_unitIntervalPathLaw
  have hlimit : IsAlphaStable α μ := hP.strictlyStable.isAlphaStable
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation hlimit hα₀ hα₂
  have htail := hDOA.isRegularlyVarying_twoSidedTail hlimit hα₀ hα₂
  have hint : Integrable (fun x : ℝ => x) ν :=
    integrable_id_of_twoSidedTail_regularlyVarying hα₁ htail
  have hmean := hDOA.integral_eq_zero_of_index_gt_one
    hlimit hscale.stableNorming hα₁ hα₂
  have htightBase :=
    FunctionalLimit.Stable.isTightMeasureSet_range_normalizedStepPathLaw_of_index_gt_one
      hscale.stableNorming hα₀ hα₁ hα₂ htail hint hmean
  exact tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_sourceStableInputs
    hscale hα₀ (le_of_lt hα₂) hslow hX hcdf hDOA htightBase hG hGmeas

/-- Terminal-left normal-domain theorem at `α = 2`, including infinite-
variance increment laws. -/
theorem tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_source_index_two
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization scale : ℕ → ℝ}
    (hscale : IsStableMogulskiiScale 2 ν normalization scale)
    {XΩ : Type*} [MeasurableSpace XΩ]
    {X : ℝ≥0 → XΩ → ℝ}
    {Q : Measure XΩ} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess 2 (gaussianReal 0 1) X Q)
    (hDOA : IsInDomainOfAttractionAlong ν (gaussianReal 0 1)
      normalization (fun _ => 0))
    {G : Set (CadlagPath unitInterval ℝ)} (hG : HasVanishingEnergyGapApproximation 2 G)
    (hGmeas : MeasurableSet G) :
    ∃ C, HasStableProcessEscapeRate 2 (gaussianReal 0 1)
      (hX.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      (∀ n : ℕ,
        NullMeasurableSet
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}
          (iidSequenceLaw ν)) ∧
      ∃! H : ℝ,
        (∃ A : FiniteCorridorUnionApproximation 2 G, ∃ hLimits : FiniteCorridorUnionEnergyLimits A,
          H = hLimits.commonEnergy) ∧
        Tendsto
          (fun n : ℕ => Real.log
            ((iidSequenceLaw ν {increment : ℕ → ℝ |
              RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
              stableRateNormalization 2 ν scale n)
          atTop (𝓝 (C * 2 ^ (2 : ℝ) * H)) := by
  have hslow := hDOA.stableSlowVariation_two_isSlowlyVarying_of_gaussian
  have htightBase :=
    FunctionalLimit.Normal.isTightMeasureSet_range_normalizedStepPathLaw_of_gaussian
      hDOA
  have hcdf : 0 < cdf (gaussianReal 0 1) 0 ∧
      cdf (gaussianReal 0 1) 0 < 1 :=
    cdf_gaussianReal_zero_lt_one (v := 1) (by norm_num)
  exact tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_sourceStableInputs
    hscale (by norm_num) (by norm_num) hslow hX hcdf hDOA htightBase hG hGmeas

/-- The Gaussian-domain path-class rate from a raw attraction normalization.
Only a finite prefix of the normalization is repaired to obtain the strict
positivity required by `IsStableNorming`; the path event and rate still use
the caller's original corridor scale. -/
theorem tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_rawSource_index_two
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization scale : ℕ → ℝ}
    (hsmall : Asymptotics.IsSmallDeviationScale scale normalization)
    {XΩ : Type*} [MeasurableSpace XΩ]
    {X : ℝ≥0 → XΩ → ℝ} {Q : Measure XΩ} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess 2 (gaussianReal 0 1) X Q)
    (hDOA : IsInDomainOfAttractionAlong ν (gaussianReal 0 1)
      normalization (fun _ => 0))
    {G : Set (CadlagPath unitInterval ℝ)}
    (hG : HasVanishingEnergyGapApproximation 2 G)
    (hGmeas : MeasurableSet G) :
    ∃ C, HasStableProcessEscapeRate 2 (gaussianReal 0 1)
      (hX.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      (∀ n : ℕ,
        NullMeasurableSet
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}
          (iidSequenceLaw ν)) ∧
      ∃! H : ℝ,
        (∃ A : FiniteCorridorUnionApproximation 2 G,
          ∃ hLimits : FiniteCorridorUnionEnergyLimits A,
            H = hLimits.commonEnergy) ∧
        Tendsto
          (fun n : ℕ => Real.log
            ((iidSequenceLaw ν {increment : ℕ → ℝ |
              RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
              stableRateNormalization 2 ν scale n)
          atTop (𝓝 (C * 2 ^ (2 : ℝ) * H)) := by
  obtain ⟨normalization', hscale', _heq, hDOA'⟩ :=
    exists_source_gaussian_mogulskii_inputs hsmall hDOA
  exact tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_source_index_two
    hscale' hX hDOA' hG hGmeas

/-- The stable-domain path-class rate at index one from a raw attraction normalization.
Reindexing preserves the source sine-centering condition, and the reference
stable process receives the matching positive spatial rescaling. -/
theorem tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_rawSource_index_one
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {normalization scale : ℕ → ℝ}
    (hsmall : Asymptotics.IsSmallDeviationScale scale normalization)
    {XΩ : Type*} [MeasurableSpace XΩ]
    {X : ℝ≥0 → XΩ → ℝ} {Q : Measure XΩ} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess 1 μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hcenter : IsMogulskiiIndexOneCentered ν normalization)
    {G : Set (CadlagPath unitInterval ℝ)}
    (hG : HasVanishingEnergyGapApproximation 1 G)
    (hGmeas : MeasurableSet G) :
    ∃ q : ℝ, ∃ hq : 0 < q, ∃ C,
      HasStableProcessEscapeRate 1 (μ.map fun x => q * x)
        (((hX.spatialScale q hq).unitIntervalPathLaw) : Measure (CadlagPath unitInterval ℝ)) C ∧
      (∀ n : ℕ,
        NullMeasurableSet
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}
          (iidSequenceLaw ν)) ∧
      ∃! H : ℝ,
        (∃ A : FiniteCorridorUnionApproximation 1 G,
          ∃ hLimits : FiniteCorridorUnionEnergyLimits A,
            H = hLimits.commonEnergy) ∧
        Tendsto
          (fun n : ℕ => Real.log
            ((iidSequenceLaw ν {increment : ℕ → ℝ |
              RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
              stableRateNormalization 1 ν scale n)
          atTop (𝓝 (C * 2 ^ (1 : ℝ) * H)) := by
  obtain ⟨d, q, hd, _hqEq, hq, m, hmPos, hmratio, normalization', hscale', heq,
      hmap, _hlimit, hX', hDOA'⟩ :=
    exists_source_reindexed_mogulskii_inputs hsmall hX hDOA (by norm_num)
  have hcenter' := IsMogulskiiIndexOneCentered.of_reindexedNorming
    hd m hmratio hmPos heq hcenter
  let : IsProbabilityMeasure (μ.map fun x => q * x) := hmap
  have hcdf' : 0 < cdf (μ.map fun x => q * x) 0 ∧
      cdf (μ.map fun x => q * x) 0 < 1 := by
    rw [cdf_map_mul (μ := μ) (r := q) (x := 0) hq, zero_div]
    exact hcdf
  obtain ⟨C, hEscape, hNull, H, hH, hUnique⟩ :=
    tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_source_index_one
      hscale' hX' hcdf' hDOA' hcenter' hG hGmeas
  exact ⟨q, hq, C, hEscape, hNull, H, hH, hUnique⟩

/-- The stable-domain path-class rate for `1 < α < 2` from a raw attraction normalization.
The canonical norming and small-deviation scale are aligned internally, and
the reference stable process receives the matching spatial rescaling. -/
theorem tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_rawSource_index_gt_one
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {normalization scale : ℕ → ℝ}
    (hsmall : Asymptotics.IsSmallDeviationScale scale normalization)
    (hα₀ : 0 < α) (hα₁ : 1 < α) (hα₂ : α < 2)
    {XΩ : Type*} [MeasurableSpace XΩ]
    {X : ℝ≥0 → XΩ → ℝ} {Q : Measure XΩ} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    {G : Set (CadlagPath unitInterval ℝ)}
    (hG : HasVanishingEnergyGapApproximation α G)
    (hGmeas : MeasurableSet G) :
    ∃ q : ℝ, ∃ hq : 0 < q, ∃ C,
      HasStableProcessEscapeRate α (μ.map fun x => q * x)
        (((hX.spatialScale q hq).unitIntervalPathLaw) : Measure (CadlagPath unitInterval ℝ)) C ∧
      (∀ n : ℕ,
        NullMeasurableSet
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}
          (iidSequenceLaw ν)) ∧
      ∃! H : ℝ,
        (∃ A : FiniteCorridorUnionApproximation α G,
          ∃ hLimits : FiniteCorridorUnionEnergyLimits A,
            H = hLimits.commonEnergy) ∧
        Tendsto
          (fun n : ℕ => Real.log
            ((iidSequenceLaw ν {increment : ℕ → ℝ |
              RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
              stableRateNormalization α ν scale n)
          atTop (𝓝 (C * 2 ^ α * H)) := by
  obtain ⟨_d, q, _hd, _hqEq, hq, _m, _hmPos, _hmratio, _normalization',
      hscale', _heq, hmap, _hlimit, hX', hDOA'⟩ :=
    exists_source_reindexed_mogulskii_inputs hsmall hX hDOA hα₂
  let : IsProbabilityMeasure (μ.map fun x => q * x) := hmap
  have hcdf' : 0 < cdf (μ.map fun x => q * x) 0 ∧
      cdf (μ.map fun x => q * x) 0 < 1 := by
    rw [cdf_map_mul (μ := μ) (r := q) (x := 0) hq, zero_div]
    exact hcdf
  obtain ⟨C, hEscape, hNull, H, hH, hUnique⟩ :=
    tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_source_index_gt_one
      hscale' hα₀ hα₁ hα₂ hX' hcdf' hDOA' hG hGmeas
  exact ⟨q, hq, C, hEscape, hNull, H, hH, hUnique⟩


end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete

end
