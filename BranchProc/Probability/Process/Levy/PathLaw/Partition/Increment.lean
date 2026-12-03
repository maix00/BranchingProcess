/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.PathLaw.UnitInterval
public import BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Partition.Scaling
public import BranchProc.Probability.Process.Path.Skorokhod.Corridor.SegmentStationarity

namespace BranchProc

/-!
# Stationary laws of canonical partition-cell increments

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.identDistrib_cellIncrements`: the complete
  rational-coordinate increments on a nonuniform canonical horizon-T cell
  have the original zero-based increment law through duration `T*Δᵢ`.
  This uses the existing canonical path law, not another law construction.
-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.NNReal _root_.Topology

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- Canonical cell observations have the native stationary source increment law. -/
theorem identDistrib_cellIncrements
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (T : ℝ≥0) (upper lower : StepBoundary)
    (i : Fin ((StepBoundary.commonKnots upper lower).card - 1)) :
    IdentDistrib
      (fun (f : CadlagPath unitInterval ℝ) (q : RationalCoordinate.UnitInterval) =>
        f (StepBoundary.commonPartitionCellTime upper lower i.val
          (RationalCoordinate.toUnitInterval q)) -
          f (StepBoundary.commonPartitionGrid upper lower i.val))
      (fun ω (q : RationalCoordinate.UnitInterval) =>
        X ((T * (commonPartitionCellLength upper lower i).toNNReal) *
          RationalCoordinate.toNNReal q) ω - X 0 ω)
      (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ)) P := by
  let start := T * unitInterval.toNNReal (StepBoundary.commonPartitionGrid upper lower i.val)
  let duration := T * (commonPartitionCellLength upper lower i).toNNReal
  let observe (f : CadlagPath unitInterval ℝ) (q : RationalCoordinate.UnitInterval) :=
    f (StepBoundary.commonPartitionCellTime upper lower i.val
      (RationalCoordinate.toUnitInterval q)) - f (StepBoundary.commonPartitionGrid upper lower i.val)
  have hobs : Measurable observe := by
    rw [measurable_pi_iff]
    intro q
    exact (Skorokhod.measurable_apply _).sub (Skorokhod.measurable_apply _)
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
  have hae : (observe ∘ Process.Path.Cadlag.pathMap
      (fun t ω => X (T * unitInterval.toNNReal t) ω)) =ᵐ[P]
      fun ω q => X (start + duration * RationalCoordinate.toNNReal q) ω - X start ω := by
    filter_upwards [h.ae_unitIntervalPath_eq T] with ω hω
    funext q
    dsimp only [Function.comp_def, observe]
    rw [hω, hω, hclock]
  have hcomp := (hasLaw_map hobs.aemeasurable).comp hpath
  have hi : IdentDistrib observe
      (fun ω q => X (start + duration * RationalCoordinate.toNNReal q) ω - X start ω)
      (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ)) P :=
    ⟨hobs.aemeasurable, hcomp.aemeasurable.congr hae,
      hcomp.map_eq.symm.trans (Measure.map_congr hae)⟩
  exact hi.trans (BranchProc.ProbabilityTheory.HasIndepIncrements.rationalSegment_identDistrib (hindep := h.indepIncrements)
    h.stationaryIncrements start duration).symm

end ProbabilityTheory.IsLevyProcess

end
