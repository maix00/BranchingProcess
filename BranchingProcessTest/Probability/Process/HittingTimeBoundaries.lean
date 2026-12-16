/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Independence.ConditionalIntegral
public import BranchProc.Probability.Process.Path.FirstPassage.Basic
public import BranchProc.Probability.Process.TimeGrid.Ceiling

open scoped NNReal

namespace BranchProc.ProbabilityTheory

-- A hit at the first grid point must not select the fallback.
example {X : Type*} (N : ℕ) (r : Fin (N + 1) → ℝ≥0)
    (T : X → WithTop ℝ≥0) (x : X) (h : T x ≤ r 0) :
    timeGridCeiling N r T x = 0 :=
  le_antisymm (timeGridCeiling_le_of_time_le N r T x 0 h) bot_le

-- If there is no hit, the bounded selector still returns the final index.
example {X : Type*} (N : ℕ) (r : Fin (N + 1) → ℝ≥0) (hr : Monotone r) (x : X) :
    timeGridCeiling N r (fun _ : X => (⊤ : WithTop ℝ≥0)) x = Fin.last N := by
  apply timeGridCeiling_eq_last_of_not_le N r hr
  exact not_le.mpr (WithTop.coe_lt_top _)

-- Unbounded first passage instead reports infinity when there is no hit.
example (f : C(ℝ≥0, ℝ)) (a : ℝ) (h : ∀ t, a < f t) :
    firstPassageBelow f a = ⊤ :=
  (firstPassageBelow_eq_top_iff f a).2 h

end BranchProc.ProbabilityTheory

#print axioms BranchProc.ProbabilityTheory.firstPassageLE_eq_sInf
#print axioms BranchProc.ProbabilityTheory.timeGridCeiling_eq_last_of_not_le
#print axioms BranchProc.ProbabilityTheory.IndepFun.condDistrib_ae_eq_const
