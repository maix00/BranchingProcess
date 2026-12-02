/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.Process.Levy.PathLaw.UnitInterval
public import Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Partition.Return
public import Probability.Process.Path.Skorokhod.Corridor.SegmentStationarity

/-!
# Source-process law of endpoint-return events on partition cells

## Public declarations

- `ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_cellIocReturn`:
  under the existing canonical horizon law, a power-normalized nonuniform
  cell return event with the cancelling cell scale has the probability of
  the original process over physical duration `T * cellLength`, with all four
  bounds divided by the outer spatial factor. Only stationary independent
  increments and càdlàg paths are used, with no stable law or moments.

This is law transport for the existing path and event constructions; no
second path law or endpoint kernel is introduced.
-/

@[expose] public section

open MeasureTheory Skorokhod.PathClass.StepCorridor
open scoped NNReal Topology

namespace ProbabilityTheory.IsLevyProcess

/-- The normalized cell factors cancel before applying the source increment
law. The right endpoint is included in the left-open/right-closed window. -/
theorem unitIntervalPathLaw_measure_cellIocReturn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (T : ℝ≥0) (upper lower : StepBoundary)
    (i : Fin ((StepBoundary.commonKnots upper lower).card - 1))
    (α scale lo hi coreLo coreHi : ℝ) (hscale : 0 < scale) :
    (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ))
      (scaledNormalizedCellIocReturnEvent (α := α) upper lower i
        (scale / commonPartitionCellSpatialScale α upper lower i) lo hi coreLo coreHi) =
      P (fullSegmentCorridorIocReturnEvent X 0
        (T * (commonPartitionCellLength upper lower i).toNNReal)
        (lo / scale) (hi / scale) (coreLo / scale) (coreHi / scale)) := by
  let spatial := commonPartitionCellSpatialScale α upper lower i
  let start := T * unitInterval.toNNReal (StepBoundary.commonPartitionGrid upper lower i.val)
  let duration := T * (commonPartitionCellLength upper lower i).toNNReal
  let observe (f : CadlagPath unitInterval ℝ) (q : RationalCoordinate.UnitInterval) :=
    scale / spatial * normalizedCommonPartitionCellPath (α := α) upper lower i q f
  let S := Skorokhod.rationalCoordinateCorridorIocReturnWithMargin lo hi coreLo coreHi
  have hS : MeasurableSet S :=
    Skorokhod.measurableSet_rationalCoordinateCorridorIocReturnWithMargin ..
  have hobs : Measurable observe := by
    rw [measurable_pi_iff]
    intro q
    dsimp only [observe, normalizedCommonPartitionCellPath]
    exact (((Skorokhod.measurable_apply _).sub (Skorokhod.measurable_apply _)).const_mul _).const_mul _
  have hpath : HasLaw (Process.Path.Cadlag.pathMap
      (fun t ω => X (T * unitInterval.toNNReal t) ω))
      (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ)) P :=
    Process.Path.Cadlag.hasLaw_pathMap _ (fun _ => h.aemeasurable_eval _)
  have hclock (q : RationalCoordinate.UnitInterval) :
      T * unitInterval.toNNReal (StepBoundary.commonPartitionCellTime upper lower i.val
        (RationalCoordinate.toUnitInterval q)) = start + duration * RationalCoordinate.toNNReal q := by
    apply NNReal.coe_injective
    change (T : ℝ) * (StepBoundary.commonPartitionCellTime upper lower i.val
      (RationalCoordinate.toUnitInterval q) : ℝ) =
      (T : ℝ) * (StepBoundary.commonPartitionGrid upper lower i.val : ℝ) +
        ((T : ℝ) * ((commonPartitionCellLength upper lower i).toNNReal : ℝ)) * (q : ℚ)
    rw [Real.coe_toNNReal _ (commonPartitionCellLength_pos upper lower i).le,
      StepBoundary.coe_commonPartitionCellTime]
    dsimp only [commonPartitionCellLength, RationalCoordinate.toUnitInterval]
    ring
  have hae : ((observe ∘ Process.Path.Cadlag.pathMap
      (fun t ω => X (T * unitInterval.toNNReal t) ω)) ⁻¹' S) =ᵐ[P]
      ((fun ω q => scale * (X (start + duration * RationalCoordinate.toNNReal q) ω - X start ω)) ⁻¹' S) := by
    filter_upwards [h.ae_unitIntervalPath_eq T] with ω hω
    have heq : observe (Process.Path.Cadlag.pathMap
        (fun t ω => X (T * unitInterval.toNNReal t) ω) ω) =
        fun q => scale * (X (start + duration * RationalCoordinate.toNNReal q) ω - X start ω) := by
      funext q
      dsimp only [observe, normalizedCommonPartitionCellPath]
      rw [hω, hω, hclock]
      dsimp only [start, spatial]
      field_simp [(commonPartitionCellSpatialScale_pos α upper lower i).ne']
    simp only [Function.comp_apply, Set.mem_preimage, heq]
  let multiply : (RationalCoordinate.UnitInterval → ℝ) → RationalCoordinate.UnitInterval → ℝ :=
    fun f q => scale * f q
  have hm : Measurable multiply := by rw [measurable_pi_iff]; intro q; fun_prop
  have hshift := (h.indepIncrements.rationalSegment_identDistrib h.stationaryIncrements start duration).comp hm
  have hshiftP := hshift.measure_mem_eq hS
  have hzero : ((fun ω q => scale * (X (duration * RationalCoordinate.toNNReal q) ω - X 0 ω)) ⁻¹' S) =ᵐ[P]
      fullSegmentCorridorIocReturnEvent X 0 duration
        (lo / scale) (hi / scale) (coreLo / scale) (coreHi / scale) := by
    filter_upwards [h.ae_cadlag] with ω hω
    exact (Skorokhod.mem_rationalCoordinateCorridorIocReturnWithMargin_smul_iff scale hscale
      (fun q => X (duration * RationalCoordinate.toNNReal q) ω - X 0 ω) lo hi coreLo coreHi).trans
        (by simpa only [zero_add] using (mem_fullSegmentCorridorIocReturnEvent_iff_rational X 0 duration
          (lo / scale) (hi / scale) (coreLo / scale) (coreHi / scale) ω hω).symm)
  calc
    _ = P ((observe ∘ Process.Path.Cadlag.pathMap
        (fun t ω => X (T * unitInterval.toNNReal t) ω)) ⁻¹' S) :=
      (hpath.measure_eq (hS.preimage hobs)).symm
    _ = P ((fun ω q => scale * (X (start + duration * RationalCoordinate.toNNReal q) ω - X start ω)) ⁻¹' S) :=
      measure_congr hae
    _ = P ((fun ω q => scale * (X (duration * RationalCoordinate.toNNReal q) ω - X 0 ω)) ⁻¹' S) := by
      simpa only [multiply, Function.comp_def] using hshiftP.symm
    _ = _ := measure_congr hzero

end ProbabilityTheory.IsLevyProcess

end
