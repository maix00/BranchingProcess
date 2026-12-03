/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.PathLaw.Partition.Increment
public import BranchProc.Probability.Process.Levy.PathContinuity
public import BranchProc.Probability.Process.Corridor.Range
public import BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Partition.Range

namespace BranchProc

/-!
# Canonical half-open cell ranges and source range tubes

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_cellRange_le`:
  the canonical horizon-T half-open cell closed range of width w has probability
  at most the source range tube of width w+δ at duration T*Δᵢ, for δ>0.
  Stationarity transports the cell law. The already-proved fixed-time no-jump
  property extends the closed bound to the endpoint; no atom assumption is added.
-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.BranchProc.ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability
open scoped _root_.NNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- Close a half-open cell at its deterministic terminal time a.s., then
add an arbitrary positive range margin. -/
theorem unitIntervalPathLaw_measure_cellRange_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (T : ℝ≥0) (upper lower : StepBoundary)
    (i : Fin ((StepBoundary.commonKnots upper lower).card - 1))
    (width margin : ℝ) (hm : 0 < margin) :
    (h.unitIntervalPathLaw T : Measure (CadlagPath unitInterval ℝ))
      (commonPartitionCellRangeEvent
        (X := fun t (f : CadlagPath unitInterval ℝ) => f t) upper lower i width) ≤
      P (rationalHorizonTubeEvent X
        (T * (commonPartitionCellLength upper lower i).toNNReal) (width + margin)) := by
  let duration := T * (commonPartitionCellLength upper lower i).toNNReal
  let restrict : (RationalCoordinate.UnitInterval → ℝ) → CellInteriorCoordinate → ℝ :=
    fun f q => f q.val
  have hr : Measurable restrict := by
    rw [measurable_pi_iff]; intro q; exact measurable_pi_apply q.val
  have hid := (h.identDistrib_cellIncrements T upper lower i).comp hr
  have heq := hid.measure_mem_eq (measurableSet_commonPartitionCellRangeBound width)
  let Y (t : ℝ≥0) (ω : Ω) := X (duration * t) ω
  have hY : IsLevyProcess Y P := h.comp_time (AddMonoidHom.mulLeft duration)
    (by change Continuous (fun t : ℝ≥0 => duration * t); fun_prop)
  calc
    _ = P {ω | ∀ s t : CellInteriorCoordinate,
        |Y (RationalCoordinate.toNNReal s.val) ω -
          Y (RationalCoordinate.toNNReal t.val) ω| ≤ width} := by
      simpa only [commonPartitionCellRangeEvent, commonPartitionCellPath,
        commonPartitionCellRangeBound, restrict, Function.comp_def, Set.preimage, Set.mem_ofPred_eq,
        Y, duration, sub_sub_sub_cancel_right] using heq
    _ ≤ P ((fun ω q => Y (RationalCoordinate.toNNReal q) ω) ⁻¹'
        Skorokhod.rationalCoordinateOscillationLe width) := by
      apply measure_mono_ae
      filter_upwards [ae_rationalInteriorOscillationLe_implies_rationalCoordinateOscillationLe
        hY.ae_cadlag (hY.ae_leftLim_eq_eval 1 (by norm_num)) width] with ω hω hlocal
      exact hω (fun s t hs ht => hlocal ⟨s, hs⟩ ⟨t, ht⟩)
    _ ≤ _ := by
      apply measure_mono
      intro ω hω
      exact Skorokhod.rationalCoordinateOscillationLe_subset_tube width margin hm hω

end ProbabilityTheory.IsLevyProcess

end
