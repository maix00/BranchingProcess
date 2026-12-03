/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.PathLaw.Partition.Increment
public import BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Partition.Return
public import BranchProc.Probability.Process.Path.Skorokhod.Corridor.SegmentStationarity

namespace BranchProc

/-!
# Source-process law of endpoint-return events on partition cells

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_cellIocReturn`:
  under the existing canonical horizon law, a power-normalized nonuniform
  cell return event with the cancelling cell scale has the probability of
  the original process over physical duration `T * cellLength`, with all four
  bounds divided by the outer spatial factor. Only stationary independent
  increments and càdlàg paths are used, with no stable law or moments.

This is law transport for the existing path and event constructions; no
second path law or endpoint kernel is introduced.
-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.NNReal _root_.Topology

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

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
  let duration := T * (commonPartitionCellLength upper lower i).toNNReal
  let S := Skorokhod.rationalCoordinateCorridorIocReturnWithMargin lo hi coreLo coreHi
  have hS : MeasurableSet S :=
    Skorokhod.measurableSet_rationalCoordinateCorridorIocReturnWithMargin ..
  let multiply : (RationalCoordinate.UnitInterval → ℝ) → RationalCoordinate.UnitInterval → ℝ :=
    fun f q => scale * f q
  have hm : Measurable multiply := by rw [measurable_pi_iff]; intro q; fun_prop
  have hid := (h.identDistrib_cellIncrements T upper lower i).comp hm
  have heq : scaledNormalizedCellIocReturnEvent (α := α) upper lower i
      (scale / commonPartitionCellSpatialScale α upper lower i) lo hi coreLo coreHi =
      ((multiply ∘ (fun (f : CadlagPath unitInterval ℝ) q =>
        f (StepBoundary.commonPartitionCellTime upper lower i.val
          (RationalCoordinate.toUnitInterval q)) -
          f (StepBoundary.commonPartitionGrid upper lower i.val))) ⁻¹' S) := by
    dsimp only [scaledNormalizedCellIocReturnEvent]
    congr 1
    funext f q
    dsimp only [Function.comp_def, multiply, normalizedCommonPartitionCellPath]
    field_simp [(commonPartitionCellSpatialScale_pos α upper lower i).ne']
  have hzero : ((fun ω q => scale * (X (duration * RationalCoordinate.toNNReal q) ω - X 0 ω)) ⁻¹' S) =ᵐ[P]
      fullSegmentCorridorIocReturnEvent X 0 duration
        (lo / scale) (hi / scale) (coreLo / scale) (coreHi / scale) := by
    filter_upwards [h.ae_cadlag] with ω hω
    exact (Skorokhod.mem_rationalCoordinateCorridorIocReturnWithMargin_smul_iff scale hscale
      (fun q => X (duration * RationalCoordinate.toNNReal q) ω - X 0 ω) lo hi coreLo coreHi).trans
        (by simpa only [zero_add] using (mem_fullSegmentCorridorIocReturnEvent_iff_rational X 0 duration
          (lo / scale) (hi / scale) (coreLo / scale) (coreHi / scale) ω hω).symm)
  rw [heq]
  exact (hid.measure_mem_eq hS).trans (measure_congr hzero)

end ProbabilityTheory.IsLevyProcess

end
