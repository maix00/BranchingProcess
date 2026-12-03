/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.MeasurableSpace.CadlagPath.Basic
public import BranchProc.Topology.Cadlag.Skorokhod.Path.Prefix

namespace BranchProc

/-!
# Measurability of path prefixes

## Public declarations

- `BranchProc.MeasureTheory.CadlagPath.measurable_prefixPath`: for every fixed
  `r∈[0,1]`, the prefix operation `f ↦ (u ↦ f(ru))` is Borel measurable
  on real càdlàg path space with its J₁ Borel structure.

The existing rational-evaluation measurable embedding reduces the proof to
measurability of evaluations. Continuity of the restriction map at paths
jumping at `r` is neither assumed nor asserted.
-/

@[expose] public section

namespace MeasureTheory.CadlagPath
open _root_.MeasureTheory

/-- Restriction through a fixed time is Borel measurable, including its
terminal value even if the path jumps at that time. -/
theorem measurable_prefixPath (r : unitInterval) :
    Measurable (Skorokhod.prefixPath r :
      CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ) := by
  apply Skorokhod.measurableEmbedding_rationalEvaluation.measurable_comp_iff.1
  apply Measurable.of_eval
  intro q
  exact Skorokhod.measurable_apply (r * RationalCoordinate.toUnitInterval q)

end MeasureTheory.CadlagPath

end
