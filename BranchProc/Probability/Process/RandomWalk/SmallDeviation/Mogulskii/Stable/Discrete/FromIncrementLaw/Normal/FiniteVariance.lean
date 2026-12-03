/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.Moments.Truncated.Basic
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Normal.Domain
public import BranchProc.Probability.MeasureTheory.Asymptotics.SmallDeviation

namespace BranchProc
/-!
# Finite-variance source rates

Let $G$ be a path class in the terminal-left path space of the random-walk
interpolation, and let $x_n$ be a small-deviation width.

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.centeredUnitVariance_sourceRelativePathClassRate`: under centered
  unit variance, the relative inner and outer logarithmic rates have a
  unique common energy $H$, with coefficient $-\pi^2H/2$ after scaling
  by $x_n^2/n$.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.HasSourceFiniteVarianceScaledRelativeRate`: records this energy, the
  relative corridor approximation, positivity, and both limits
  $\frac{x_n^2}{n}\log P_n^{\rm in/out}(G)\to-\frac{\pi^2}{2}H$.
- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.sourceScaledInnerOuterLogRate_of_centered_unitVariance`:
  constructs that record from the centered unit-variance increment law.
- `HasSourceFiniteVarianceScaledRelativeRate.probabilityRate`:
  if every source-path preimage of $G$ is null-measurable, then
  $\frac{x_n^2}{n}\log\mathbb P_\nu(G)\to-\frac{\pi^2}{2}H$.

These results formalize Theorem 3, Section 4, p. 764 of A. A. Mogul'skii,
“Small deviations in the sample function space,” *Teoriya Veroyatnostei i ee
Primeneniya* 19(4) (1974), 755–765; its English translation is “Small
Deviations in a Space of Trajectories,” *Theory of Probability and Its
Applications* 19(4) (1975), 726–736, DOI 10.1137/1119081. The
ordinary-probability form identifies the inner measure with the event measure
using the stated null-measurability premise.
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.MeasureTheory.Measure _root_.BranchProc.MeasureTheory.Measure
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

@[expose] public section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory

open ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor

/-- The centered finite-variance unit-variance specialization has the exact
standard-normal rate coefficient in Theorem 3, Section 4, p. 764 of A. A.
Mogul'skii, “Small deviations in the sample function space,” *Teoriya
Veroyatnostei i ee Primeneniya* 19(4) (1974), 755–765; English translation,
“Small Deviations in a Space of Trajectories,” DOI 10.1137/1119081. -/
theorem centeredUnitVariance_sourceRelativePathClassRate
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {scale : ℕ → ℝ}
    (hsmall : Asymptotics.IsSmallDeviationScale scale (fun n => Real.sqrt n))
    (hcentered : ∫ x, x ∂ν = 0)
    (hvariance : ∫ x, x ^ 2 ∂ν = 1)
    {G : Set (CadlagPath unitInterval ℝ)}
    (hG : HasRelativeVanishingEnergyGapApproximation 2
      Skorokhod.terminalLeftPathSpace G) :
    ∃! H : ℝ, HasSourceRelativePathClassRate (ν := ν) 2 scale G
      (smallDeviationEnergyCoefficient 2 (-(Real.pi ^ 2) / 8)) H := by
  let source := rawNormalSourceRateData_of_centered_unitVariance
    hsmall hcentered hvariance
  simpa [source, RawNormalSourceRateData.normalizedEscape_eq] using
    source.relativePathClassRate hG

/-- Theorem 3's relative path-class conclusion in its displayed
`scale² / n` normalization. Named fields expose the common energy and the
inner and outer limits without requiring measurability of `G`. -/
structure HasSourceFiniteVarianceScaledRelativeRate
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (scale : ℕ → ℝ)
    (G : Set (CadlagPath unitInterval ℝ)) where
  energy : ℝ
  approximation : RelativeFiniteCorridorUnionApproximation 2
    Skorokhod.terminalLeftPathSpace G
  energyLimits : RelativeFiniteCorridorUnionEnergyLimits approximation
  energy_eq : energy = energyLimits.commonEnergy
  innerPositive : ∀ᶠ n : ℕ in atTop,
    0 < (BranchProc.MeasureTheory.Measure.innerMeasure (μ := (iidSequenceLaw ν))
      {increment : ℕ → ℝ |
        RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal
  outerPositive : ∀ᶠ n : ℕ in atTop,
    0 < (iidSequenceLaw ν
      {increment : ℕ → ℝ |
        RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal
  innerRate : Tendsto
    (fun n : ℕ => (scale n) ^ 2 / (n : ℝ) * Real.log
      ((BranchProc.MeasureTheory.Measure.innerMeasure (μ := (iidSequenceLaw ν))
        {increment : ℕ → ℝ |
          RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal))
    atTop (𝓝 (-(Real.pi ^ 2) / 2 * energy))
  outerRate : Tendsto
    (fun n : ℕ => (scale n) ^ 2 / (n : ℝ) * Real.log
      ((iidSequenceLaw ν
        {increment : ℕ → ℝ |
          RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal))
    atTop (𝓝 (-(Real.pi ^ 2) / 2 * energy))

/-- Centered unit-variance increments prove the finite-variance normal-domain
rate for every relative `D₀` path class, without an external Brownian witness
or a measurable-target assumption. -/
noncomputable def sourceScaledInnerOuterLogRate_of_centered_unitVariance
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {scale : ℕ → ℝ}
    (hsmall : Asymptotics.IsSmallDeviationScale scale (fun n => Real.sqrt n))
    (hcentered : ∫ x, x ∂ν = 0)
    (hvariance : ∫ x, x ^ 2 ∂ν = 1)
    {G : Set (CadlagPath unitInterval ℝ)}
    (hG : HasRelativeVanishingEnergyGapApproximation 2
      Skorokhod.terminalLeftPathSpace G) :
    HasSourceFiniteVarianceScaledRelativeRate (ν := ν) scale G := by
  let source := rawNormalSourceRateData_of_centered_unitVariance
    hsmall hcentered hvariance
  have hsquare : Integrable (fun x : ℝ => x ^ 2) ν :=
    Integrable.of_integral_ne_zero (by rw [hvariance]; norm_num)
  have hslowMoment := (tendsto_truncatedSecondMoment ν hsquare).comp
    source.scale_tendsto_atTop
  have hslow : Tendsto (fun n : ℕ => stableSlowVariation 2 ν (scale n))
      atTop (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def, stableSlowVariation_two, hvariance] using hslowMoment
  have hslowPos : ∀ᶠ n : ℕ in atTop,
      0 < stableSlowVariation 2 ν (scale n) :=
    hslow.eventually (Ioi_mem_nhds (by norm_num))
  have hratePos : ∀ᶠ n : ℕ in atTop,
      0 < stableSmallDeviationRate 2 ν scale n := by
    have hdenomNeg : ∀ᶠ n : ℕ in atTop,
        probabilityRateDenominator 2 ν scale n < 0 :=
      source.denominator_tendsto_atBot.eventually
        (eventually_lt_atBot (0 : ℝ))
    filter_upwards [hdenomNeg] with n hn
    rw [probabilityRateDenominator] at hn
    have hinv : 0 < (stableSmallDeviationRate 2 ν scale n)⁻¹ := by linarith
    exact inv_pos.mp hinv
  have hsourceUnique := source.relativePathClassRate hG
  have hsourceUnique' : ∃! H : ℝ,
      HasSourceRelativePathClassRate (ν := ν) 2 scale G
        (smallDeviationEnergyCoefficient 2 (-(Real.pi ^ 2) / 8)) H := by
    simpa [source.normalizedEscape_eq] using hsourceUnique
  let H : ℝ := Classical.choose hsourceUnique'
  have hsourceRate : HasSourceRelativePathClassRate (ν := ν) 2 scale G
      (smallDeviationEnergyCoefficient 2 (-(Real.pi ^ 2) / 8)) H :=
    (Classical.choose_spec hsourceUnique').1
  let A : RelativeFiniteCorridorUnionApproximation 2
      Skorokhod.terminalLeftPathSpace G := Classical.choose hsourceRate
  have hA := Classical.choose_spec hsourceRate
  let hLimits : RelativeFiniteCorridorUnionEnergyLimits A := Classical.choose hA
  have hPieces := Classical.choose_spec hA
  rcases hPieces with ⟨hEnergyEq, hInnerPos, hOuterPos, hInnerRate, hOuterRate⟩
  have hcoefficient :
      -(smallDeviationEnergyCoefficient 2 (-(Real.pi ^ 2) / 8) * H) =
        -(Real.pi ^ 2) / 2 * H := by
    have hpow : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num [Real.rpow_natCast]
    rw [smallDeviationEnergyCoefficient, hpow]
    ring
  have hInnerStable : Tendsto
      (fun n : ℕ => Real.log
        ((BranchProc.MeasureTheory.Measure.innerMeasure (μ := (iidSequenceLaw ν))
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
          stableRateNormalization 2 ν scale n)
      atTop (𝓝 (-(Real.pi ^ 2) / 2 * H)) := by
    have h := tendsto_log_div_stableRateNormalization_of_neg hratePos hInnerRate
    simpa [hcoefficient] using h
  have hOuterStable : Tendsto
      (fun n : ℕ => Real.log
        ((iidSequenceLaw ν
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
          stableRateNormalization 2 ν scale n)
      atTop (𝓝 (-(Real.pi ^ 2) / 2 * H)) := by
    have h := tendsto_log_div_stableRateNormalization_of_neg hratePos hOuterRate
    simpa [hcoefficient] using h
  have hInnerScaled : Tendsto
      (fun n : ℕ => (scale n) ^ 2 / (n : ℝ) * Real.log
        ((BranchProc.MeasureTheory.Measure.innerMeasure (μ := (iidSequenceLaw ν))
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal))
      atTop (𝓝 (-(Real.pi ^ 2) / 2 * H)) := by
    have hproduct := hInnerStable.mul hslow
    have hEq : (fun n : ℕ =>
        (Real.log ((BranchProc.MeasureTheory.Measure.innerMeasure (μ := (iidSequenceLaw ν))
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
          stableRateNormalization 2 ν scale n) * stableSlowVariation 2 ν (scale n)) =ᶠ[atTop]
        fun n => (scale n) ^ 2 / (n : ℝ) * Real.log
          ((BranchProc.MeasureTheory.Measure.innerMeasure (μ := (iidSequenceLaw ν))
            {increment : ℕ → ℝ |
              RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) := by
      filter_upwards [eventually_gt_atTop (0 : ℕ), hsmall.eventually_pos, hslowPos]
        with n hn hscalePos hmomentPos
      rw [stableRateNormalization_eq, stableSlowVariation_two]
      have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hmomentNe : truncatedSecondMoment ν (scale n) ≠ 0 := by
        have hmomentPos' : 0 < truncatedSecondMoment ν (scale n) := by
          simpa only [stableSlowVariation_two] using hmomentPos
        exact ne_of_gt hmomentPos'
      rw [Real.rpow_two]
      field_simp [hnReal, hmomentNe]
    have hfinal := hproduct.congr' hEq
    convert hfinal using 1; ring_nf
  have hOuterScaled : Tendsto
      (fun n : ℕ => (scale n) ^ 2 / (n : ℝ) * Real.log
        ((iidSequenceLaw ν
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal))
      atTop (𝓝 (-(Real.pi ^ 2) / 2 * H)) := by
    have hproduct := hOuterStable.mul hslow
    have hEq : (fun n : ℕ =>
        (Real.log ((iidSequenceLaw ν
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
          stableRateNormalization 2 ν scale n) * stableSlowVariation 2 ν (scale n)) =ᶠ[atTop]
        fun n => (scale n) ^ 2 / (n : ℝ) * Real.log
          ((iidSequenceLaw ν
            {increment : ℕ → ℝ |
              RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) := by
      filter_upwards [eventually_gt_atTop (0 : ℕ), hsmall.eventually_pos, hslowPos]
        with n hn hscalePos hmomentPos
      rw [stableRateNormalization_eq, stableSlowVariation_two]
      have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hmomentNe : truncatedSecondMoment ν (scale n) ≠ 0 := by
        have hmomentPos' : 0 < truncatedSecondMoment ν (scale n) := by
          simpa only [stableSlowVariation_two] using hmomentPos
        exact ne_of_gt hmomentPos'
      rw [Real.rpow_two]
      field_simp [hnReal, hmomentNe]
    have hfinal := hproduct.congr' hEq
    convert hfinal using 1; ring_nf
  exact {
    energy := H
    approximation := A
    energyLimits := hLimits
    energy_eq := hEnergyEq
    innerPositive := hInnerPos
    outerPositive := hOuterPos
    innerRate := hInnerScaled
    outerRate := hOuterScaled }

/-- Null-measurability turns the finite-variance inner-measure limit in
Mogul'skii, Theorem 3, Section 4, p. 764 of “Small deviations in the sample
function space,” *Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974),
755–765 (English translation, DOI 10.1137/1119081), into an ordinary
probability limit. -/
theorem HasSourceFiniteVarianceScaledRelativeRate.probabilityRate
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {scale : ℕ → ℝ}
    {G : Set (CadlagPath unitInterval ℝ)}
    (rates : HasSourceFiniteVarianceScaledRelativeRate (ν := ν) scale G)
    (hnull : ∀ n : ℕ, NullMeasurableSet
      {increment : ℕ → ℝ |
        RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}
      (iidSequenceLaw ν)) :
    (∀ᶠ n : ℕ in atTop,
      0 < (iidSequenceLaw ν
        {increment : ℕ → ℝ |
          RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) ∧
    Tendsto
      (fun n : ℕ => (scale n) ^ 2 / (n : ℝ) * Real.log
        ((iidSequenceLaw ν
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal))
      atTop (𝓝 (-(Real.pi ^ 2) / 2 * rates.energy)) := by
  let P := iidSequenceLaw ν
  have hmeasureEq : ∀ n : ℕ,
      BranchProc.MeasureTheory.Measure.innerMeasure (μ := P)
        {increment : ℕ → ℝ |
          RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G} =
      P {increment : ℕ → ℝ |
        RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G} := by
    intro n
    exact innerMeasure_eq_measure_of_nullMeasurableSet P (hnull n)
  have hprobPos : ∀ᶠ n : ℕ in atTop,
      0 < (P
        {increment : ℕ → ℝ |
          RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal := by
    filter_upwards [rates.innerPositive] with n hn
    simpa [P, hmeasureEq n] using hn
  have hprobRate : Tendsto
      (fun n : ℕ => (scale n) ^ 2 / (n : ℝ) * Real.log
        (P {increment : ℕ → ℝ |
          RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal)
      atTop (𝓝 (-(Real.pi ^ 2) / 2 * rates.energy)) := by
    have heq : (fun n : ℕ => (scale n) ^ 2 / (n : ℝ) * Real.log
        (P {increment : ℕ → ℝ |
          RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) =
        fun n => (scale n) ^ 2 / (n : ℝ) * Real.log
          (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P)
            {increment : ℕ → ℝ |
              RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal := by
      funext n
      rw [← hmeasureEq n]
    rw [heq]
    exact rates.innerRate
  exact ⟨hprobPos, hprobRate⟩
end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete

end
