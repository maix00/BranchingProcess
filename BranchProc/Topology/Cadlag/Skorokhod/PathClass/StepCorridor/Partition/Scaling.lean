/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Partition.LowerCores
public import BranchProc.Order.Interval.RationalCoordinate.UnitInterval
public import BranchProc.Topology.Order.UnitInterval.Rational
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace BranchProc

/-!
# Power normalization of finite partition cells

## Public declarations

- `BranchProc.Skorokhod.PathClass.StepCorridor.commonPartitionCellSpatialScale`: cell
  length to power `-1/α`, with no process or probability-law hypothesis.
- `BranchProc.Skorokhod.PathClass.StepCorridor.commonPartitionCellSpatialScale_pos`:
  positivity follows from positive cell duration, for every real α.
- `BranchProc.Skorokhod.PathClass.StepCorridor.normalizedCommonPartitionCellPath`:
  the rational-coordinate cell path translated at its left endpoint and
  multiplied by that power factor.
-/

@[expose] public section

namespace Skorokhod.PathClass.StepCorridor

/-- Power normalization for one partition cell. -/
noncomputable def commonPartitionCellSpatialScale (α : ℝ)
    (upper lower : StepBoundary)
    (i : Fin ((StepBoundary.commonKnots upper lower).card - 1)) : ℝ :=
  commonPartitionCellLength upper lower i ^ (-(1 / α))

/-- The power normalization of a common partition cell is positive,
for every real exponent parameter. -/
theorem commonPartitionCellSpatialScale_pos (α : ℝ)
    (upper lower : StepBoundary)
    (i : Fin ((StepBoundary.commonKnots upper lower).card - 1)) :
    0 < commonPartitionCellSpatialScale α upper lower i := by
  exact Real.rpow_pos_of_pos (commonPartitionCellLength_pos upper lower i) _

/-- A common boundary cell, translated to its left endpoint and normalized
by the cell power factor. -/
noncomputable def normalizedCommonPartitionCellPath
    {α : ℝ} (upper lower : StepBoundary)
    (i : Fin ((StepBoundary.commonKnots upper lower).card - 1)) :
    RationalCoordinate.UnitInterval → CadlagPath unitInterval ℝ → ℝ := by
  let left := StepBoundary.commonPartitionGrid upper lower i.val
  let scale := commonPartitionCellSpatialScale α upper lower i
  let φ : RationalCoordinate.UnitInterval → unitInterval := fun q =>
    StepBoundary.commonPartitionCellTime upper lower i.val
      (RationalCoordinate.toUnitInterval q)
  exact fun q f => scale * (f (φ q) - f left)

end Skorokhod.PathClass.StepCorridor

end
