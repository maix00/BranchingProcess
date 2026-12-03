/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import BranchProc.Probability.Distributions.DomainOfAttraction.Support
import BranchProc.MeasureTheory.Measure.Windows.Marked

/-!
Regression for negative support inherited from an arbitrary uncentered
attraction limit, followed by a positive joint entrance box. Neither
coordinate independence nor a moment or stable-law assumption is used.
-/
open BranchProc BranchProc.ProbabilityTheory _root_.MeasureTheory

example (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℕ → ℝ}
    (h : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hneg : 0 < μ (Set.Iio 0)) :
    ∃ x y A : ℝ, 0 < x ∧ x < y ∧ 0 < A ∧
      0 < ν {z | z.1 ∈ Set.Icc (-y) (-x) ∧ z.2 ≤ A} := by
  have hn := h.measure_Iio_pos_of_limit hneg
  rw [Measure.map_apply measurable_fst measurableSet_Iio] at hn
  exact BranchProc.MeasureTheory.Measure.exists_negativeWindow_with_bounded_mark ν hn

#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.measure_Iio_pos_of_limit
#print axioms BranchProc.MeasureTheory.Measure.exists_negativeWindow_with_bounded_mark
