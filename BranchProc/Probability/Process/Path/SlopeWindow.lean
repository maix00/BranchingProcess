/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A high endpoint forces a path window above a line

## Public declarations

* `BranchProc.ProbabilityTheory.Process.Path.exists_window_above_slope`:
  if x(n)-x(0)>v(n-m)+Km, m≤n, v≤K and the first n increments
  are at most K, a window of length m starts before n-m and remains
  above the line of slope v from its starting point.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.6, p.16. The proof follows successive failed
windows. Their lengths are positive because failure of the desired
non-strict lower bound is strict. This makes the induction advance;
the printed proof's non-strict failure permits the vacuous length zero.
Only the finite prefix is constrained, and v=K is allowed.
-/
public section
namespace BranchProc.ProbabilityTheory.Process.Path

private theorem increment_le (x : ℕ → ℝ) {K : ℝ} {n : ℕ}
    (h : ∀ i < n, x (i+1)-x i ≤ K) :
    ∀ j ≤ n, x j-x 0 ≤ K*j := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
      have ha := ih (by omega)
      have hb := h j (by omega)
      push_cast
      linarith

private theorem endpoint_le_of_failed_windows (n : ℕ) :
    ∀ (x : ℕ → ℝ) (v K : ℝ) (m : ℕ), v ≤ K →
      (∀ i < n, x (i+1)-x i ≤ K) →
      (∀ i, i+m ≤ n → ∃ j, 0 < j ∧ j ≤ m ∧ x (i+j)-x i < v*j) →
      x n-x 0 ≤ v*n+(K-v)*m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro x v K m hv hstep hbad
      by_cases hm : n < m
      · have ha := increment_le x hstep n le_rfl
        have hnm : (n : ℝ) ≤ m := by exact_mod_cast hm.le
        nlinarith
      · obtain ⟨j,hj,hjm,hxj⟩ := hbad 0 (by omega)
        simp only [zero_add] at hxj
        have hjn : j ≤ n := by omega
        have ha := ih (n-j) (by omega) (fun k => x (j+k)) v K m hv
          (fun i hi => by simpa only [Nat.add_assoc] using hstep (j+i) (by omega))
          (by
            intro i hi
            obtain ⟨k,hk,hkm,hxk⟩ := hbad (j+i) (by omega)
            exact ⟨k,hk,hkm,by simpa only [Nat.add_assoc] using hxk⟩)
        simp only [Nat.add_sub_of_le hjn, Nat.add_zero] at ha
        rw [Nat.cast_sub hjn] at ha
        linarith

/-- A finite endpoint excess yields a length-m segment above its own
slope-v line. No distributional or asymptotic assumptions are involved. -/
theorem exists_window_above_slope (x : ℕ → ℝ) {v K : ℝ} {m n : ℕ}
    (hv : v ≤ K) (hmn : m ≤ n)
    (hstep : ∀ i < n, x (i+1)-x i ≤ K)
    (hend : v*(n-m : ℕ)+K*m < x n-x 0) :
    ∃ i ≤ n-m, ∀ j ≤ m, v*j ≤ x (i+j)-x i := by
  by_contra h
  push Not at h
  have hb := endpoint_le_of_failed_windows n x v K m hv hstep (by
    intro i hi
    obtain ⟨j,hjm,hj⟩ := h i (by omega)
    refine ⟨j,?_,hjm,hj⟩
    by_contra hz
    have : j=0 := by omega
    simp [this] at hj)
  rw [Nat.cast_sub hmn] at hend
  nlinarith

end BranchProc.ProbabilityTheory.Process.Path
