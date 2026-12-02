/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.Process.Levy.DomainOfAttraction.Corridor.InverseTime
public import Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer
public import Probability.Process.Stable.PathLaw.UnitInterval
import all Probability.Process.Levy.DomainOfAttraction.Corridor.Lemmas.LogarithmicRate.Diagonal

/-!
# Actual corridor logarithmic rate on a slow inverse time scale

## Public declarations

- `ProbabilityTheory.IsLevyProcess.exists_slow_inverseTime_corridor_logRate`:
  scalar stable attraction, its source inverse normalization, index-one sine
  centering, `xₙ→∞`, `xₙ/Bₙ→0`, and `0<Fα(0)<1` give a reference escape
  constant `C<0` and a positive monotone integer multiplier `kₙ→∞`.
  Write `aₙ=kₙ^(1/α)` and `mₙ=kₙ⌊κ(xₙ)⌋=aₙ^α⌊κ(xₙ)⌋`. Then
  `aₙxₙ/Bₙ→0`, `⌊κ(aₙxₙ)⌋/(aₙ^ακ(xₙ))→1`, and the times
  satisfy `mₙ/n→0` and eventually `mₙ≤n`; the source probabilities
  are eventually positive, their log ratio to the stable corridor at radius
  `1/aₙ` tends to one, and both
  `aₙ⁻ᵅ log P(corridor to mₙ)→C` and
  `κ(xₙ)/mₙ * log P(corridor to mₙ)→C`.

The reference escape constant is derived from the existing stable process
rate, not supplied as a new assumption. No increment moment, finite-prefix
positivity, boundary-nullity or target-tightness premise is added. The proof
keeps open and closed corridor probabilities distinct and uses widths
`1/(a+1)` and `1/(a-1)` before choosing the slow diagonal. Thus exact
fixed-width log equivalence is not needed for this rate conclusion.

This is the block-rate core of A. A. Mogul'skii, “Small deviations in the
sample function space”, Theorem 4, §5, reusing (42)--(44), pp. 762--763,
*Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765;
English translation, *Theory of Probability and Its Applications* 19(4)
(1975), 726--736, DOI:10.1137/1119081. It concerns the actual càdlàg Lévy
model. Choosing `aₙ^α` to be integer is an allowed slow parameter choice; no
probability event is changed merely because two horizons have ratio one.
Original-model modification existence, prefix identification, the
full-horizon corridor rate and path-class geometry remain separate steps;
this is not stated as the whole Theorem 4.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology NNReal

namespace ProbabilityTheory.IsLevyProcess

/-- The slow inverse-time block rate in Mogul'skii (1974), Theorem 4,
§5, equations (42)--(44), with the stable escape constant identified. -/
theorem exists_slow_inverseTime_corridor_logRate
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
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1) :
    ∃ C : ℝ, C < 0 ∧ HasStableCenteredCorridorEscapeRate α (μ : Measure ℝ)
        (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      ∃ k : ℕ → ℕ, (∀ n, 0 < k n) ∧ Monotone k ∧ Tendsto k atTop atTop ∧
      let a (n : ℕ) := (k n : ℝ) ^ (1 / α)
      let time (n : ℕ) := k n * Asymptotics.floorBlockLength
        (fun n => stableScaleTime α (ν : Measure ℝ) (scale n)) n
      Monotone a ∧ Tendsto a atTop atTop ∧
      Tendsto (fun n => a n * (scale n / normalization n)) atTop (nhds 0) ∧
      Tendsto (fun n =>
        (Asymptotics.floorBlockLength
          (fun n => stableScaleTime α (ν : Measure ℝ) (a n * scale n)) n : ℝ) /
          (a n ^ α * stableScaleTime α (ν : Measure ℝ) (scale n))) atTop (nhds 1) ∧
      Tendsto (fun n => (time n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
      (∀ᶠ n : ℕ in atTop, time n ≤ n) ∧
      (∀ᶠ n : ℕ in atTop, 0 < P (fullSegmentCorridorEvent X 0
        (time n : ℝ≥0) (-scale n) (scale n))) ∧
      Tendsto (fun n =>
        Real.log (P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
          (-scale n) (scale n))).toReal /
        Real.log ((hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ))
          (stableProcessCenteredCorridor (1 / a n))).toReal) atTop (nhds 1) ∧
      Tendsto (fun n => (a n)⁻¹ ^ α *
        Real.log (P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
          (-scale n) (scale n))).toReal) atTop (nhds C) ∧
      Tendsto (fun n =>
        (stableScaleTime α (ν : Measure ℝ) (scale n) / (time n : ℝ)) *
          Real.log (P (fullSegmentCorridorEvent X 0 (time n : ℝ≥0)
            (-scale n) (scale n))).toReal) atTop (nhds C) := by
  have hQ := hY.isStableClockProcessLaw_unitIntervalPathLaw
  obtain ⟨C, hC, hEscape⟩ := hQ.exists_centeredCorridorEscapeRate_of_isStableLevyProcess hY hcdf
  exact ⟨C, hC, hEscape, h.exists_slow_inverseTime_logRate ν μ hν hY hDOA hcenter
    hinverse hscale hsmall hcdf hEscape⟩

end ProbabilityTheory.IsLevyProcess

end
