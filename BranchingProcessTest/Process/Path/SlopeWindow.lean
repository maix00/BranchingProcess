module
public import BranchProc.Probability.Process.Path.SlopeWindow
import Mathlib.Tactic

open BranchProc.ProbabilityTheory.Process.Path

-- The tail after generation five is unconstrained and the initial position
-- is nonzero. Neither may become an extra premise of the window criterion.
example (x : ℕ → ℝ) (hx : ∀ i ≤ 5, x i=7+i) :
    ∃ i ≤ 3, ∀ j ≤ 2, 0 ≤ x (i+j)-x i := by
  suffices h : ∃ i ≤ 5-2, ∀ j ≤ 2, (0 : ℝ)*j ≤ x (i+j)-x i by
    simpa using h
  apply exists_window_above_slope x (v := 0) (K := 1) (m := 2) (n := 5)
    (by norm_num) (by norm_num) ?_ ?_
  · intro i hi
    rw [hx (i+1) (by omega), hx i (by omega)]
    push_cast
    linarith
  · rw [hx 5 (by omega), hx 0 (by omega)]
    norm_num

#print axioms BranchProc.ProbabilityTheory.Process.Path.exists_window_above_slope
