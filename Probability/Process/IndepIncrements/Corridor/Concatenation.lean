/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Probability.Process.StationaryIncrements.Basic
public import Probability.Process.Path.Skorokhod.Corridor.UniformBlocks.Basic
public import Probability.Process.Path.Skorokhod.Corridor.UniformBlocks.Gluing
public import Probability.Process.Path.Skorokhod.Corridor.RationalCoordinate
public import Probability.Process.Path.Skorokhod.Corridor.Segment
import Probability.Process.Path.Skorokhod.Corridor.SegmentStationarity
import Probability.Process.IndepIncrements.FiniteObservations.DisjointPaths

/-!
# Fixed-cut corridor factorization and concatenation

The complete rational-coordinate increment paths on adjacent intervals are
independent. Hence a corridor-and-endpoint event on the first interval and a
translated corridor event on the second have product probability.
## Public declarations

- `HasIndepIncrements.measure_entrance_inter_continuation` factors adjacent
  rational-coordinate corridor/return events under measurable independent
  increments alone.
- `HasIndepIncrements.measure_fullEntrance_inter_continuation` and
  `HasIndepIncrements.measure_fullReturn_inter_return` give the complete-path
  product identities under a.s. càdlàg regularity.
- `HasIndepIncrements.measure_fullReturn_ge_return_mul_return` and
  `HasIndepIncrements.measure_fullCorridor_ge_entrance_mul_continuation`
  combine the product identities with deterministic path gluing.
- `HasIndepIncrements.measure_fullCorridor_ge_entrance_mul_fullCorridor`
  additionally uses stationary increments to replace the continuation by the
  same corridor over the longer horizon.

No zero-start, stable law, moment, scaling or Markov assumption is used.
These are the fixed-cut ingredients in A. A. Mogul'skii, “Small deviations
in the sample function space”, Lemma 3 (33)--(34), pp. 761--762, and
Theorem 4, §5, *Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974),
755--765; English translation, *Theory of Probability and Its Applications*
19(4) (1975), 726--736, DOI:10.1137/1119081.

-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped NNReal

/-- Independence of the entrance segment from its translated continuation,
used internally by the event-factorization results below. -/
private theorem HasIndepIncrements.indepFun_entranceAndContinuation
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (cut remaining : ℝ≥0) :
    (fun ω q => X (cut * RationalCoordinate.toNNReal q) ω - X 0 ω) ⟂ᵢ[P]
    (fun ω q => X (cut + remaining * RationalCoordinate.toNNReal q) ω - X cut ω) := by
  apply h.indepFun_adjacentPaths hmeas
    0 cut (cut + remaining)
    (fun q => cut * RationalCoordinate.toNNReal q)
    (fun q => cut + remaining * RationalCoordinate.toNNReal q)
  · intro q
    constructor
    · exact bot_le
    · simpa using mul_le_mul_of_nonneg_left (RationalCoordinate.toNNReal_le_one q)
        cut.property
  · intro q
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · simpa using add_le_add_left
        (mul_le_mul_of_nonneg_left (RationalCoordinate.toNNReal_le_one q)
          remaining.property) cut

/-- The probability of an endpoint-constrained entrance block and an
independent translated continuation is exactly the product of their
probabilities. -/
theorem HasIndepIncrements.measure_entrance_inter_continuation
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (cut remaining : ℝ≥0)
    (lower upper coreLower coreUpper nextLower nextUpper : ℝ) :
    P (((fun ω q => X (cut * RationalCoordinate.toNNReal q) ω - X 0 ω) ⁻¹'
        rationalCoordinateCorridorReturn lower upper coreLower coreUpper) ∩
      ((fun ω q => X (cut + remaining * RationalCoordinate.toNNReal q) ω - X cut ω) ⁻¹'
        rationalCoordinateCorridor nextLower nextUpper)) =
      P ((fun ω q => X (cut * RationalCoordinate.toNNReal q) ω - X 0 ω) ⁻¹'
        rationalCoordinateCorridorReturn lower upper coreLower coreUpper) *
      P ((fun ω q => X (cut + remaining * RationalCoordinate.toNNReal q) ω - X cut ω) ⁻¹'
        rationalCoordinateCorridor nextLower nextUpper) := by
  exact (h.indepFun_entranceAndContinuation hmeas cut remaining).measure_inter_preimage_eq_mul
    _ _ (measurableSet_rationalCoordinateCorridorReturn
      lower upper coreLower coreUpper)
      (measurableSet_rationalCoordinateCorridor nextLower nextUpper)

/-- The fixed-cut product identity for complete càdlàg corridor events.
Countable coordinates occur only inside the measurability and independence
proof; the event in the statement constrains every time in each segment. -/
theorem HasIndepIncrements.measure_fullEntrance_inter_continuation
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (cut remaining : ℝ≥0)
    (lower upper coreLower coreUpper nextLower nextUpper : ℝ) :
    P (fullSegmentCorridorReturnEvent X 0 cut
        lower upper coreLower coreUpper ∩
      fullSegmentCorridorEvent X cut remaining nextLower nextUpper) =
      P (fullSegmentCorridorReturnEvent X 0 cut
        lower upper coreLower coreUpper) *
      P (fullSegmentCorridorEvent X cut remaining nextLower nextUpper) := by
  let A : Set Ω :=
    (fun ω q => X (cut * RationalCoordinate.toNNReal q) ω - X 0 ω) ⁻¹'
      Skorokhod.rationalCoordinateCorridorReturnWithMargin
        lower upper coreLower coreUpper
  let B : Set Ω :=
    (fun ω q => X (cut + remaining * RationalCoordinate.toNNReal q) ω - X cut ω) ⁻¹'
      Skorokhod.rationalCoordinateCorridorWithMargin nextLower nextUpper
  have hprod : P (A ∩ B) = P A * P B := by
    exact (h.indepFun_entranceAndContinuation hmeas cut remaining).measure_inter_preimage_eq_mul
      _ _ (Skorokhod.measurableSet_rationalCoordinateCorridorReturnWithMargin
        lower upper coreLower coreUpper)
        (Skorokhod.measurableSet_rationalCoordinateCorridorWithMargin
          nextLower nextUpper)
  have haeA : A =ᵐ[P] fullSegmentCorridorReturnEvent X 0 cut
      lower upper coreLower coreUpper := by
    filter_upwards [hcadlag] with ω hω
    have hiff := mem_fullSegmentCorridorReturnEvent_iff_rational
      X 0 cut lower upper coreLower coreUpper ω hω
    simpa [A, zero_add] using hiff.symm
  have haeB : B =ᵐ[P]
      fullSegmentCorridorEvent X cut remaining nextLower nextUpper := by
    filter_upwards [hcadlag] with ω hω
    exact (mem_fullSegmentCorridorEvent_iff_rational
      X cut remaining nextLower nextUpper ω hω).symm
  have haeInter : A ∩ B =ᵐ[P]
      fullSegmentCorridorReturnEvent X 0 cut
        lower upper coreLower coreUpper ∩
      fullSegmentCorridorEvent X cut remaining nextLower nextUpper := by
    filter_upwards [haeA, haeB] with ω hA hB
    simp [hA, hB]
  rw [measure_congr haeInter, measure_congr haeA, measure_congr haeB] at hprod
  exact hprod

/-- Adjacent complete-path corridor events with endpoint windows have
product probability. -/
theorem HasIndepIncrements.measure_fullReturn_inter_return
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (cut remaining : ℝ≥0)
    (lower upper firstLower firstUpper nextLower nextUpper
      secondLower secondUpper : ℝ) :
    P (fullSegmentCorridorReturnEvent X 0 cut
        lower upper firstLower firstUpper ∩
      fullSegmentCorridorReturnEvent X cut remaining
        nextLower nextUpper secondLower secondUpper) =
      P (fullSegmentCorridorReturnEvent X 0 cut
        lower upper firstLower firstUpper) *
      P (fullSegmentCorridorReturnEvent X cut remaining
        nextLower nextUpper secondLower secondUpper) := by
  let A : Set Ω :=
    (fun ω q => X (cut * RationalCoordinate.toNNReal q) ω - X 0 ω) ⁻¹'
      Skorokhod.rationalCoordinateCorridorReturnWithMargin
        lower upper firstLower firstUpper
  let B : Set Ω :=
    (fun ω q => X (cut + remaining * RationalCoordinate.toNNReal q) ω - X cut ω) ⁻¹'
      Skorokhod.rationalCoordinateCorridorReturnWithMargin
        nextLower nextUpper secondLower secondUpper
  have hprod : P (A ∩ B) = P A * P B := by
    exact (h.indepFun_entranceAndContinuation hmeas cut remaining).measure_inter_preimage_eq_mul
      _ _ (Skorokhod.measurableSet_rationalCoordinateCorridorReturnWithMargin
        lower upper firstLower firstUpper)
        (Skorokhod.measurableSet_rationalCoordinateCorridorReturnWithMargin
          nextLower nextUpper secondLower secondUpper)
  have haeA : A =ᵐ[P] fullSegmentCorridorReturnEvent X 0 cut
      lower upper firstLower firstUpper := by
    filter_upwards [hcadlag] with ω hω
    have hiff := mem_fullSegmentCorridorReturnEvent_iff_rational
      X 0 cut lower upper firstLower firstUpper ω hω
    simpa [A, zero_add] using hiff.symm
  have haeB : B =ᵐ[P] fullSegmentCorridorReturnEvent X cut remaining
      nextLower nextUpper secondLower secondUpper := by
    filter_upwards [hcadlag] with ω hω
    exact (mem_fullSegmentCorridorReturnEvent_iff_rational
      X cut remaining nextLower nextUpper secondLower secondUpper ω hω).symm
  have haeInter : A ∩ B =ᵐ[P]
      fullSegmentCorridorReturnEvent X 0 cut
        lower upper firstLower firstUpper ∩
      fullSegmentCorridorReturnEvent X cut remaining
        nextLower nextUpper secondLower secondUpper := by
    filter_upwards [haeA, haeB] with ω hA hB
    simp [hA, hB]
  rw [measure_congr haeInter, measure_congr haeA, measure_congr haeB] at hprod
  exact hprod

/-- A two-block lower bound retaining both the corridor and final endpoint
window. -/
theorem HasIndepIncrements.measure_fullReturn_ge_return_mul_return
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (cut remaining : ℝ≥0) (hcut : 0 < cut) (hremaining : 0 < remaining)
    (lower upper firstLower firstUpper secondLower secondUpper : ℝ) :
    P (fullSegmentCorridorReturnEvent X 0 cut
        lower upper firstLower firstUpper) *
      P (fullSegmentCorridorReturnEvent X cut remaining
        (lower - firstLower) (upper - firstUpper)
        secondLower secondUpper) ≤
      P (fullSegmentCorridorReturnEvent X 0 (cut + remaining)
        lower upper (firstLower + secondLower) (firstUpper + secondUpper)) := by
  rw [← h.measure_fullReturn_inter_return hmeas hcadlag cut remaining]
  exact measure_mono (fullReturn_inter_return_subset_fullReturn X
    cut remaining hcut hremaining lower upper firstLower firstUpper
    secondLower secondUpper)

/-- The fixed-cut lower bound for the full path corridor. The first factor
requires an endpoint window; the second is a translated corridor for the
continuation. -/
theorem HasIndepIncrements.measure_fullCorridor_ge_entrance_mul_continuation
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (cut remaining : ℝ≥0) (hcut : 0 < cut) (hremaining : 0 < remaining)
    (lower upper endpointLower endpointUpper : ℝ) :
    P (fullSegmentCorridorReturnEvent X 0 cut
        lower upper endpointLower endpointUpper) *
      P (fullSegmentCorridorEvent X cut remaining
        (lower - endpointLower) (upper - endpointUpper)) ≤
      P (fullSegmentCorridorEvent X 0 (cut + remaining) lower upper) := by
  rw [← h.measure_fullEntrance_inter_continuation hmeas hcadlag cut remaining]
  exact measure_mono
    (fullEntrance_inter_continuation_subset_fullCorridor X cut remaining
      hcut hremaining lower upper endpointLower endpointUpper)

/-- The complete-path form of the first inequality in Mogulskii's proof of
the interval comparison: after entering a smaller endpoint window, the
continuation is compared with a corridor over the whole horizon. -/
theorem HasIndepIncrements.measure_fullCorridor_ge_entrance_mul_fullCorridor
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hstationary : HasStationaryIncrements X P)
    (cut remaining : ℝ≥0) (hcut : 0 < cut) (hremaining : 0 < remaining)
    (lower upper endpointLower endpointUpper : ℝ) :
    P (fullSegmentCorridorReturnEvent X 0 cut
        lower upper endpointLower endpointUpper) *
      P (fullSegmentCorridorEvent X 0 (cut + remaining)
        (lower - endpointLower) (upper - endpointUpper)) ≤
      P (fullSegmentCorridorEvent X 0 (cut + remaining) lower upper) := by
  have hshort := h.measure_fullCorridor_ge_entrance_mul_continuation hmeas hcadlag
    cut remaining hcut hremaining lower upper endpointLower endpointUpper
  rw [← h.measure_fullSegmentCorridor_shift
    hstationary hcadlag
    cut remaining
    (lower - endpointLower) (upper - endpointUpper)] at hshort
  have hmono :
      P (fullSegmentCorridorEvent X 0 (cut + remaining)
        (lower - endpointLower) (upper - endpointUpper)) ≤
      P (fullSegmentCorridorEvent X 0 remaining
        (lower - endpointLower) (upper - endpointUpper)) := by
    apply measure_mono
    exact fullSegmentCorridorEvent_mono_length X 0 remaining
      (cut + remaining) (by positivity) (by exact le_add_of_nonneg_left cut.property)
      (lower - endpointLower) (upper - endpointUpper)
  calc
    _ ≤ P (fullSegmentCorridorReturnEvent X 0 cut
          lower upper endpointLower endpointUpper) *
        P (fullSegmentCorridorEvent X 0 remaining
          (lower - endpointLower) (upper - endpointUpper)) := by gcongr
    _ ≤ _ := hshort

end ProbabilityTheory

end
