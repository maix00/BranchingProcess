/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Partition.LowerCores

namespace BranchProc

/-!
# Core-return interval inequalities

## Internal proof declarations

- `BranchProc.Skorokhod.PathClass.StepCorridor.commonPartitionCellCoreReturnBounds`:
  the increasing-core and trace-separation data make the contracted return
  window nonempty and internal. This is finite-partition proof support.
-/

namespace Skorokhod.PathClass.StepCorridor

/-- The strict trace separation between neighboring cores makes the local
return interval a nonempty subinterval of the contracted cell corridor. -/
lemma commonPartitionCellCoreReturnBounds
    (upper lower : StepBoundary)
    (center radius : Fin (StepBoundary.commonKnots upper lower).card → ℝ)
    (innerLower innerUpper :
      Fin ((StepBoundary.commonKnots upper lower).card - 1) → ℝ)
    (i : Fin ((StepBoundary.commonKnots upper lower).card - 1))
    (hgeometry :
      lower.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val) <
          innerLower i ∧
        innerLower i <
          center (commonPartitionCellLeftKnotIndex upper lower i) -
            radius (commonPartitionCellLeftKnotIndex upper lower i) ∧
        innerLower i <
          center (commonPartitionCellRightKnotIndex upper lower i) -
            radius (commonPartitionCellRightKnotIndex upper lower i) ∧
        center (commonPartitionCellLeftKnotIndex upper lower i) +
            radius (commonPartitionCellLeftKnotIndex upper lower i) <
          innerUpper i ∧
        center (commonPartitionCellRightKnotIndex upper lower i) +
            radius (commonPartitionCellRightKnotIndex upper lower i) <
          innerUpper i ∧
        innerUpper i <
          upper.rightTrace (StepBoundary.commonPartitionGrid upper lower i.val))
    (hradius : radius (commonPartitionCellLeftKnotIndex upper lower i) <
      radius (commonPartitionCellRightKnotIndex upper lower i)) :
    let i₀ := commonPartitionCellLeftKnotIndex upper lower i
    let i₁ := commonPartitionCellRightKnotIndex upper lower i
    let lo := innerLower i + radius i₀ - center i₀
    let hi := innerUpper i - radius i₀ - center i₀
    let band := (radius i₁ - radius i₀) / 2
    lo < 0 ∧ 0 < hi ∧ lo < center i₁ - center i₀ - band ∧
      center i₁ - center i₀ - band < center i₁ - center i₀ + band ∧
      center i₁ - center i₀ + band < hi := by
  dsimp
  constructor
  · linarith [hgeometry.2.1]
  constructor
  · linarith [hgeometry.2.2.2.1]
  constructor
  · linarith [hgeometry.2.2.1, hradius]
  constructor
  · have hband : 0 <
        (radius (commonPartitionCellRightKnotIndex upper lower i) -
          radius (commonPartitionCellLeftKnotIndex upper lower i)) / 2 :=
      half_pos (sub_pos.mpr hradius)
    linarith
  · linarith [hgeometry.2.2.2.2.1, hradius]

end Skorokhod.PathClass.StepCorridor
