/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Partition.Independence
public import BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Partition.Scaling
public import BranchProc.MeasureTheory.MeasurableSpace.CadlagPath.Basic

namespace BranchProc

/-!
# Independence of power-normalized partition paths

Independent increments make the translated paths on disjoint cells
independent. Applying the cell-specific power normalization and any
additional positive scale preserves this independence.

## Public declarations

* `HasIndepIncrements.iIndepFun_scaledNormalizedCommonPartitionCellPaths`
  states that the family `q ↦ scale i * normalizedCommonPartitionCellPath i q`
  is mutually independent under the independent coordinate-path law.

For every finite partition and every coordinatewise spatial scale, the
normalized paths on its disjoint cells remain mutually independent:

\[
\left(q\longmapsto
  \operatorname{scale}(i)\,
  \operatorname{normalizedCommonPartitionCellPath}(i,q)\right)_{i\in I}
\quad\text{are mutually independent under }P.
\]
-/

open _root_.MeasureTheory
open _root_.BranchProc.ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability
open scoped _root_.NNReal

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.BranchProc.Skorokhod.PathClass.StepCorridor

/-- Independent normalized cell paths, each multiplied by its own spatial
scale. This is the family of local paths used by the lower partition bound.
-/
theorem HasIndepIncrements.iIndepFun_scaledNormalizedCommonPartitionCellPaths
    {α : ℝ} {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hP : HasIndepIncrements (fun t (f : CadlagPath unitInterval ℝ) => f t) P)
    (upper lower : StepBoundary)
    (scale : Fin ((StepBoundary.commonKnots upper lower).card - 1) → ℝ) :
    iIndepFun
      (fun (i : Fin ((StepBoundary.commonKnots upper lower).card - 1))
          (f : CadlagPath unitInterval ℝ) q =>
        scale i * normalizedCommonPartitionCellPath (α := α)
          upper lower i q f) P := by
  have hindepRaw := HasIndepIncrements.iIndepFun_commonStepBoundaryCells
    hP (fun t => (Skorokhod.measurable_apply t).aemeasurable) upper lower
  have hspatialMeas : ∀ i, Measurable (fun path :
      RationalCoordinate.UnitInterval → ℝ =>
        fun q => commonPartitionCellSpatialScale α upper lower i * path q) := by
    intro i
    rw [measurable_pi_iff]
    intro q
    fun_prop
  have hindepNormalized := hindepRaw.comp
    (fun i path => fun q => commonPartitionCellSpatialScale α upper lower i * path q)
    hspatialMeas
  have hscaleMeas : ∀ i, Measurable (fun path :
      RationalCoordinate.UnitInterval → ℝ => fun q => scale i * path q) := by
    intro i
    rw [measurable_pi_iff]
    intro q
    fun_prop
  have hindepScaled := hindepNormalized.comp
    (fun i path => fun q => scale i * path q) hscaleMeas
  convert hindepScaled using 1
  funext i f q
  simp [normalizedCommonPartitionCellPath, commonPartitionCellSpatialScale,
    commonPartitionCellLength, StepBoundary.commonPartitionCellTime,
    Function.comp_def]


end ProbabilityTheory

end
