/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.ConvergenceInDistribution.CadlagPath.Corridor
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Algebra.Module.Cardinality

namespace BranchProc

/-!
# Continuity widths for Skorokhod corridors

## Public declarations

- `BranchProc.MeasureTheory.Measure.countable_centeredCorridorBoundary`: for any s-finite
  path measure and fixed center `c`, only countably many radii `r` have
  `μ(C(c-r,c+r) ∖ O(c-r,c+r)) ≠ 0`.
- `BranchProc.MeasureTheory.ProbabilityMeasure.centeredCorridor_probability_bounds_of_tendsto_scale_of_lt`:
  at every width, weak convergence gives the open-corridor liminf bound and
  an open-corridor limsup bound at any strictly wider width, without a
  boundary-null premise.
- `BranchProc.MeasureTheory.ProbabilityMeasure.dense_tendsto_measure_centeredCorridor`:
  under weak convergence of path laws and positive spatial factors tending to
  one, radii at which the moving corridor probabilities converge to the open
  limiting corridor probability form a dense set.

`O` has a positive uniform margin, whereas `C` imposes non-strict inequalities.
The proof uses Mathlib's countability theorem for disjoint positive-measure
sets, not an atomlessness assumption. These continuity widths isolate the
Portmanteau step in A. A. Mogul'skii, “Small deviations in the sample function
space”, Theorem 4, §5, reusing (38)--(41), p. 762 of the Russian original,
*Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765; English
translation, *Theory of Probability and Its Applications* 19(4) (1975),
726--736, DOI:10.1137/1119081. No claim of zero boundary mass at every radius
is made, even for a measure carried by paths with no fixed-time jumps.
-/

@[expose] public section

open _root_.Filter _root_.Function _root_.Set _root_.BranchProc.Skorokhod
open scoped _root_.Topology

namespace MeasureTheory.Measure
open _root_.MeasureTheory _root_.MeasureTheory.Measure

/-- The closed-minus-open centered corridor shells are disjoint as the radius
varies. Consequently an s-finite path law can charge only countably many.
This supplies continuity widths for Mogul'skii (1974), Theorem 4, §5,
(38)--(41), without presupposing that every width is a continuity width. -/
theorem countable_centeredCorridorBoundary
    (μ : Measure (CadlagPath unitInterval ℝ)) [SFinite μ] (center : ℝ) :
    Set.Countable {r : ℝ | μ
      (rangeInClosedInterval (center - r) (center + r) \
        rangeInOpenInterval (center - r) (center + r)) ≠ 0} := by
  have hnested {r s : ℝ} (hrs : r < s) :
      rangeInClosedInterval (center - r) (center + r) ⊆
        rangeInOpenInterval (center - s) (center + s) := by
    exact rangeInClosedInterval_subset_rangeInOpenInterval (by linarith) (by linarith)
  have hdisjoint : Pairwise (Disjoint on fun r : ℝ =>
      rangeInClosedInterval (center - r) (center + r) \
        rangeInOpenInterval (center - r) (center + r)) := by
    intro r s hrs
    apply Set.disjoint_left.2
    intro f hr hs
    rcases lt_or_gt_of_ne hrs with hrs | hsr
    · exact hs.2 (hnested hrs hr.1)
    · exact hr.2 (hnested hsr hs.1)
  simpa only [pos_iff_ne_zero] using countable_meas_pos_of_disjoint_iUnion
    (μ := μ) (fun r => (measurableSet_rangeInClosedInterval _ _).diff
      (measurableSet_rangeInOpenInterval _ _)) hdisjoint

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure
open _root_.MeasureTheory _root_.MeasureTheory.ProbabilityMeasure

/-- Widening only the upper comparison corridor removes the need to assume
boundary nullity. This open/open squeeze is available at every radius and is
sufficient before a later width squeeze in Mogul'skii (1974), (38)--(41). -/
theorem centeredCorridor_probability_bounds_of_tendsto_scale_of_lt
    {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (CadlagPath unitInterval ℝ)}
    {μ : ProbabilityMeasure (CadlagPath unitInterval ℝ)}
    (hμ : Tendsto μs l (nhds μ))
    {scales : ι → ℝ} {scale : ℝ} (hc : Tendsto scales l (nhds scale))
    (hscale : 0 < scale) {r s : ℝ} (hrs : r < s) :
    (μ : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval (-r / scale) (r / scale)) ≤
      l.liminf (fun i => (μs i : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval (-r / scales i) (r / scales i))) ∧
    l.limsup (fun i => (μs i : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval (-r / scales i) (r / scales i))) ≤
      (μ : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval (-s / scale) (s / scale)) := by
  have hbounds := corridor_probability_bounds_of_tendsto_scale hμ hc hscale (-r) r
  exact ⟨hbounds.1, hbounds.2.trans (measure_mono
    (rangeInClosedInterval_subset_rangeInOpenInterval
      ((div_lt_div_iff_of_pos_right hscale).2 (neg_lt_neg hrs))
      ((div_lt_div_iff_of_pos_right hscale).2 hrs)))⟩

/-- Exact moving-corridor probability convergence is available on a dense set
of widths, for every limiting path law. There is no boundary-null premise.
This is the continuity-width form of the transfer in Mogul'skii (1974),
Theorem 4, §5, equations (38)--(41). -/
theorem dense_tendsto_measure_centeredCorridor
    {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (CadlagPath unitInterval ℝ)}
    {μ : ProbabilityMeasure (CadlagPath unitInterval ℝ)}
    (hμ : Tendsto μs l (nhds μ))
    {scales : ι → ℝ} (hc : Tendsto scales l (nhds 1)) (center : ℝ) :
    Dense {r : ℝ | Tendsto
      (fun i => (μs i : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval ((center - r) / scales i) ((center + r) / scales i))) l
      (nhds ((μ : Measure (CadlagPath unitInterval ℝ))
        (rangeInOpenInterval (center - r) (center + r))))} := by
  apply (BranchProc.MeasureTheory.Measure.countable_centeredCorridorBoundary (μ := (μ : Measure _)) center).dense_compl ℝ |>.mono
  intro r hr
  have hz : (μ : Measure (CadlagPath unitInterval ℝ))
      (rangeInClosedInterval (center - r) (center + r) \
        rangeInOpenInterval (center - r) (center + r)) = 0 := by
    simpa only [mem_compl_iff, mem_ofPred_eq, not_not] using hr
  simpa only [mem_ofPred_eq, div_one] using
    tendsto_measure_corridor_of_tendsto_scale hμ hc (by norm_num : (0 : ℝ) < 1)
      (center - r) (center + r) (by simpa only [div_one] using hz)

end MeasureTheory.ProbabilityMeasure

end
