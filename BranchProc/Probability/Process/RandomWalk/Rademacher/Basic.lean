/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Sequence.IID.Basic
public import BranchProc.Probability.Distributions.Rademacher

namespace BranchProc

/-!
# The Rademacher increment law

## Public declarations

This file realizes the canonical IID Rademacher increment law as a
process-level random walk, independently of any branching-walk realization.

The public declarations are:

- `BranchProc.ProbabilityTheory.RandomWalk.rademacherIncrementPath`: the pointwise map
  $\omega\mapsto(\operatorname{rademacherOfBool}(\omega_n))_{n\ge0}$.
- `BranchProc.ProbabilityTheory.RandomWalk.measurable_rademacherIncrementPath`:
  measurability of this map from Boolean sequences to real increment paths.
- `BranchProc.ProbabilityTheory.RandomWalk.map_iidSequenceLaw_rademacherIncrementPath`:
  pushing forward the fair-Boolean IID law gives the real Rademacher IID law.
-/

open _root_.MeasureTheory

@[expose] public section

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory

/-- Turn a Boolean branch sequence into its real Rademacher increment path. -/
def rademacherIncrementPath (branch : ℕ → Bool) : ℕ → ℝ :=
  fun n => rademacherOfBool (branch n)

theorem measurable_rademacherIncrementPath :
    Measurable rademacherIncrementPath := by
  rw [measurable_pi_iff]
  intro n
  exact measurable_rademacherOfBool.comp (measurable_pi_apply n)

/-- Pushing the canonical fair-Boolean IID law through the pointwise encoding
gives the canonical real Rademacher increment law. -/
theorem map_iidSequenceLaw_rademacherIncrementPath :
    (iidSequenceLaw fairBoolMeasure).map rademacherIncrementPath =
      iidSequenceLaw rademacherMeasure := by
  unfold iidSequenceLaw rademacherIncrementPath
  rw [Measure.infinitePi_map_pi]
  · simp_rw [map_fairBernoulli_rademacherOfBool]
  · exact fun _ => measurable_rademacherOfBool

end ProbabilityTheory.RandomWalk
