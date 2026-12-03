/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Path.Realization
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Stable.Domain
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Centering
public import BranchProc.MeasureTheory.Measure.InnerMeasure
public import BranchProc.Probability.MeasureTheory.Asymptotics.SmallDeviation

namespace BranchProc

/-!
# Increment-law rates for arbitrary i.i.d. realizations

This module combines raw stable-domain inputs with the general realization
transfer. Callers provide the coordinate process, but finite-corridor rates are obtained by applying
`tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_sourceStableInputs`.

## Public declarations

- `SourceIidRelativePathClassRate`: a record containing a positive time
  factor, a negative source escape constant, a finite-corridor energy, and
  inner and outer rates. For
  $E_n(G)=\{\omega\mid
  \mathrm{terminalLeftNormalizedStepCadlagPathIcc}(\mathrm{scale},n,
    (k\mapsto\mathrm{coordinate}(k,\omega)))\in G\}$, define
  $p_n^{\mathrm{in}}=(P.\mathrm{innerMeasure}(E_n(G))).\mathrm{toReal}$,
  $p_n^{\mathrm{out}}=(P(E_n(G))).\mathrm{toReal}$, and
  $D_n=\mathrm{probabilityRateDenominator}(\alpha,\nu,\mathrm{scale},n)$.
  Both rates satisfy
  $\log p_n^{\mathrm{in}}/D_n,\log p_n^{\mathrm{out}}/D_n\to
  \operatorname{smallDeviationEnergyCoefficient}(\alpha,dC)H$.
- `sourceIidRelativePathClassRate_of_rawSource`: constructs this record from
  raw stable domain-of-attraction inputs and an i.i.d. coordinate process
  with law $\nu$.
- `SourceIidRelativePathClassRate.probabilityRate`: when every realized
  event $E_n(G)$ is null-measurable, its ordinary probability is eventually
  positive and has the same logarithmic rate as its inner measure.

The stable-domain rate input is the $0<\alpha\le2$ stable-domain case of A. A. Mogul'skii,
Theorem 1, equation (15), “Small deviations in the sample function space,”
*Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765; English
translation, “Small Deviations in a Space of Trajectories,” *Theory of
Probability and Its Applications* 19(4) (1975), 726--736, DOI 10.1137/1119081.
The transfer to an arbitrary i.i.d. realization uses equality in law of the
coordinate sequence and the canonical product sequence.
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.MeasureTheory.Measure _root_.BranchProc.MeasureTheory.Measure
open scoped _root_.ENNReal _root_.Topology

@[expose] public section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor

/-- The relative path-class rate for a source random walk realized by an
arbitrary i.i.d. coordinate process. The record carries its normalization,
the common energy, and named inner/outer rate fields. -/
structure SourceIidRelativePathClassRate
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (α : ℝ) (scale : ℕ → ℝ) (coordinate : ℕ → Ω → ℝ)
    (G : Set (CadlagPath unitInterval ℝ)) where
  timeFactor : ℝ
  sourceEscapeConstant : ℝ
  energy : ℝ
  approximation : RelativeFiniteCorridorUnionApproximation α
    Skorokhod.terminalLeftPathSpace G
  energyLimits : RelativeFiniteCorridorUnionEnergyLimits approximation
  energy_eq : energy = energyLimits.commonEnergy
  timeFactor_pos : 0 < timeFactor
  sourceEscapeConstant_neg : sourceEscapeConstant < 0
  denominator_tendsto_atBot :
    Tendsto (probabilityRateDenominator α ν scale) atTop atBot
  innerPositive : ∀ᶠ n : ℕ in atTop,
    0 < (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P)
      {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
        (fun k => coordinate k ω) ∈ G}).toReal
  outerPositive : ∀ᶠ n : ℕ in atTop,
    0 < (P
      {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
        (fun k => coordinate k ω) ∈ G}).toReal
  innerRate : Tendsto
    (fun n : ℕ => Real.log
      ((BranchProc.MeasureTheory.Measure.innerMeasure (μ := P)
        {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
          (fun k => coordinate k ω) ∈ G}).toReal) /
        probabilityRateDenominator α ν scale n)
    atTop (𝓝 (smallDeviationEnergyCoefficient α (timeFactor * sourceEscapeConstant) * energy))
  outerRate : Tendsto
    (fun n : ℕ => Real.log
      ((P
        {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
          (fun k => coordinate k ω) ∈ G}).toReal) /
        probabilityRateDenominator α ν scale n)
    atTop (𝓝 (smallDeviationEnergyCoefficient α (timeFactor * sourceEscapeConstant) * energy))

/-- Raw source assumptions produce the relative inner/outer rate for any
i.i.d. realization. The finite-corridor rates are derived internally; no
canonical-rate family is an input. -/
noncomputable def sourceIidRelativePathClassRate_of_rawSource
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {normalization scale : ℕ → ℝ}
    (hsmall : Asymptotics.IsSmallDeviationScale scale normalization)
    (hStable : IsAlphaStable α μ)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hα₀ : 0 < α)
    {coordinate : ℕ → Ω → ℝ}
    (hindep : iIndepFun coordinate P)
    (hmeasurable : ∀ k, Measurable (coordinate k))
    (hlaw : ∀ k, HasLaw (coordinate k) ν P)
    {G : Set (CadlagPath unitInterval ℝ)}
    (hG : HasRelativeVanishingEnergyGapApproximation α
      Skorokhod.terminalLeftPathSpace G) :
    SourceIidRelativePathClassRate (ν := ν) P α scale coordinate G := by
  let hsource := exists_source_finiteCorridorUnion_rates_of_rawSource
    hsmall hStable hDOA hcdf hα₀
  let d : ℝ := Classical.choose hsource
  have hsourceQ := Classical.choose_spec hsource
  have hsourceC := Classical.choose_spec hsourceQ
  let Csource : ℝ := Classical.choose hsourceC
  have hsourceFields := Classical.choose_spec hsourceC
  have hd : 0 < d := hsourceFields.1
  have hsourceP := Classical.choose_spec hsourceFields.2.2.2.2
  have hsourceRest := Classical.choose_spec hsourceP
  have hCsource : Csource < 0 := hsourceRest.2.1
  have hdenominator : Tendsto (probabilityRateDenominator α ν scale) atTop atBot :=
    hsourceRest.2.2.1
  have hFiniteCorridorRate := hsourceRest.2.2.2
  have hdCsource : d * Csource < 0 := mul_neg_of_pos_of_neg hd hCsource
  have hκ : 0 < smallDeviationEnergyCoefficient α (d * Csource) :=
    smallDeviationEnergyCoefficient_pos hdCsource
  have hcanonicalFiniteCorridorRate : ∀ C : FiniteCorridorUnion α,
      (∀ᶠ n : ℕ in atTop, 0 < (iidSequenceLaw ν
        {increment : ℕ → ℝ |
          terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ C.toSet}).toReal) ∧
      Tendsto (fun n : ℕ => Real.log (iidSequenceLaw ν
        {increment : ℕ → ℝ |
          terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ C.toSet}).toReal /
            probabilityRateDenominator α ν scale n)
        atTop (𝓝 (smallDeviationEnergyCoefficient α (d * Csource) * C.realEnergy)) := by
    intro C
    exact ⟨(hFiniteCorridorRate C).2.1, (hFiniteCorridorRate C).2.2⟩
  have hresult := existsUnique_inner_outer_log_probability_ratio_of_hasRelativeVanishingEnergyGapApproximation_of_iid
    (P := P) (ν := ν) (α := α) (κ := smallDeviationEnergyCoefficient α (d * Csource))
    (g := probabilityRateDenominator α ν scale)
    hdenominator hκ hindep hmeasurable hlaw scale hcanonicalFiniteCorridorRate hG
  let H : ℝ := Classical.choose hresult
  have hH := (Classical.choose_spec hresult).1
  let A : RelativeFiniteCorridorUnionApproximation α
      Skorokhod.terminalLeftPathSpace G := Classical.choose hH
  have hA := Classical.choose_spec hH
  let hLimits : RelativeFiniteCorridorUnionEnergyLimits A := Classical.choose hA
  have hRates := Classical.choose_spec hA
  have hEnergyEq := hRates.1
  have hInnerPositive := hRates.2.1
  have hOuterPositive := hRates.2.2.1
  have hInnerRate := hRates.2.2.2.1
  have hOuterRate := hRates.2.2.2.2
  exact {
    timeFactor := d
    sourceEscapeConstant := Csource
    energy := H
    approximation := A
    energyLimits := hLimits
    energy_eq := hEnergyEq
    timeFactor_pos := hd
    sourceEscapeConstant_neg := hCsource
    denominator_tendsto_atBot := hdenominator
    innerPositive := hInnerPositive
    outerPositive := hOuterPositive
    innerRate := hInnerRate
    outerRate := hOuterRate }

/-- If the realized path-class event is null-measurable for every `n`, the
relative inner rate is the ordinary event-probability rate. This wrapper
states the measurability requirement explicitly. -/
theorem SourceIidRelativePathClassRate.probabilityRate
    {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {α : ℝ} {scale : ℕ → ℝ} {coordinate : ℕ → Ω → ℝ}
    {G : Set (CadlagPath unitInterval ℝ)}
    (rates : SourceIidRelativePathClassRate (ν := ν) P α scale coordinate G)
    (hnull : ∀ n : ℕ, NullMeasurableSet
      {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
        (fun k => coordinate k ω) ∈ G} P) :
    (∀ᶠ n : ℕ in atTop,
      0 < (P
        {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
          (fun k => coordinate k ω) ∈ G}).toReal) ∧
    Tendsto
      (fun n : ℕ => Real.log
        ((P
          {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
            (fun k => coordinate k ω) ∈ G}).toReal) /
          probabilityRateDenominator α ν scale n)
      atTop (𝓝 (smallDeviationEnergyCoefficient α
        (rates.timeFactor * rates.sourceEscapeConstant) * rates.energy)) := by
  have heq (n : ℕ) : BranchProc.MeasureTheory.Measure.innerMeasure (μ := P)
      {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
        (fun k => coordinate k ω) ∈ G} =
      P {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
        (fun k => coordinate k ω) ∈ G} :=
    innerMeasure_eq_measure_of_nullMeasurableSet P (hnull n)
  have hpositive : ∀ᶠ n : ℕ in atTop,
      0 < (P
        {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
          (fun k => coordinate k ω) ∈ G}).toReal := by
    filter_upwards [rates.innerPositive] with n hn
    simpa [heq n] using hn
  have heqLog : (fun n : ℕ => Real.log
      ((P
        {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
          (fun k => coordinate k ω) ∈ G}).toReal) /
        probabilityRateDenominator α ν scale n) =
      fun n : ℕ => Real.log
        ((BranchProc.MeasureTheory.Measure.innerMeasure (μ := P)
          {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
            (fun k => coordinate k ω) ∈ G}).toReal) /
          probabilityRateDenominator α ν scale n := by
    funext n
    rw [← heq n]
  rw [heqLog]
  exact ⟨hpositive, rates.innerRate⟩

end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete

end
