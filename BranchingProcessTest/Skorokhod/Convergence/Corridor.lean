/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.PathLaw.Corridor

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Skorokhod
open scoped _root_.Topology

set_option backward.isDefEq.respectTransparency false

/-!
The linear path `t ↦ t` starts at zero and has no terminal jump, but lies on
the boundary of `O(-1,1)`. Paths `t ↦ ct`, `0 < c < 1`, lie strictly inside
that corridor, although their laws converge to its Dirac law as `c → 1`.
Thus neither weak convergence nor the terminal no-jump property alone permits
replacing the open/closed squeeze by equality. This tests the generic boundary
obligation, not atomlessness of the stable-process limit in Mogul'skii (38).
-/

private theorem linear_boundary :
    linearPath 1 ∈ rangeInClosedInterval (-1) 1 ∧
      linearPath 1 ∉ rangeInOpenInterval (-1) 1 := by
  constructor
  · intro t
    change -1 ≤ 1 * (t : ℝ) ∧ 1 * (t : ℝ) ≤ 1
    constructor <;> nlinarith [t.2.1, t.2.2]
  · rintro ⟨δ, hδ, h⟩
    have hend := (h ⊤).2
    change 1 * (1 : ℝ) ≤ 1 - δ at hend
    linarith

example : (linearPath 1) ⊥ = 0 := by
  change (1 : ℝ) * 0 = 0
  simp

example : ((diracProba (linearPath 1) : ProbabilityMeasure _) : Measure _)
    (rangeInClosedInterval (-1) 1 \ rangeInOpenInterval (-1) 1) = 1 := by
  exact Measure.dirac_apply_of_mem linear_boundary

example {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ((diracProba (scalePath c (linearPath 1)) : ProbabilityMeasure _) : Measure _)
      (rangeInOpenInterval (-1) 1) = 1 := by
  apply Measure.dirac_apply_of_mem
  refine ⟨(1 - c) / 2, by linarith, fun t => ?_⟩
  change -1 + (1 - c) / 2 ≤ c * (1 * (t : ℝ)) ∧
    c * (1 * (t : ℝ)) ≤ 1 - (1 - c) / 2
  constructor <;> nlinarith [t.2.1, t.2.2, mul_nonneg hc.le t.2.1,
    mul_le_mul_of_nonneg_left t.2.2 hc.le]

example : ((diracProba (linearPath 1) : ProbabilityMeasure _) : Measure _)
    (rangeInOpenInterval (-1) 1) = 0 := by
  change Measure.dirac (linearPath 1) (rangeInOpenInterval (-1) 1) = 0
  rw [Measure.dirac_apply' _ (measurableSet_rangeInOpenInterval (-1) 1)]
  simp [linear_boundary.2]

example : Tendsto (fun c : ℝ => diracProba (scalePath c (linearPath 1)))
    (nhds 1) (nhds (diracProba (linearPath 1))) := by
  have h : Continuous (fun c : ℝ => diracProba (scalePath c (linearPath 1))) :=
    continuous_diracProba.comp
    (continuous_scalePath.comp (continuous_id.prodMk continuous_const))
  have heq : scalePath 1 (linearPath 1) = linearPath 1 := by
    ext t
    simp
  simpa only [heq] using h.continuousAt.tendsto (x := (1 : ℝ))

#print axioms BranchProc.Skorokhod.mem_rangeInOpenInterval_scalePath_iff
#print axioms BranchProc.Skorokhod.mem_rangeInClosedInterval_scalePath_iff
#print axioms BranchProc.MeasureTheory.ProbabilityMeasure.corridor_probability_bounds_of_tendsto_scale
#print axioms BranchProc.MeasureTheory.ProbabilityMeasure.tendsto_measure_corridor_of_tendsto_scale
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.unitIntervalPathLaw_measure_rangeInOpenInterval
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.corridor_probability_bounds_of_tendsto_pathLaw
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.tendsto_measure_corridor_of_tendsto_pathLaw
