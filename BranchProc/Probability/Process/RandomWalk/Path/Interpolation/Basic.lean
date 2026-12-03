/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Representation.Cadlag
public import BranchProc.Probability.Process.RandomWalk.Path.MaximalJump.Basic
public import Mathlib.Topology.UnitInterval
public import BranchProc.Topology.Cadlag.Skorokhod.Maps.Continuous

namespace BranchProc

/-!
# Linear interpolation of random-walk paths

This deterministic module defines the polygonal interpolation of normalized partial sums. For
increments $\xi_k$, scale $a_n$, and
$w_{n,k}(t)=\min\{1,\max\{0,nt-k\}\}$, it sets
$X_n(t)=a_n^{-1}\sum_{k<n}w_{n,k}(t)\xi_k$.

## Public declarations

- `linearIncrementWeight` defines $w_{n,k}(t)$. Its continuity, $0\le w\le1$, value at zero,
  terminal value, mesh-point values, and floor-index values are stated by
  `continuous_linearIncrementWeight`, `linearIncrementWeight_nonneg`,
  `linearIncrementWeight_le_one`, `linearIncrementWeight_zero`,
  `linearIncrementWeight_one_of_lt`, `linearIncrementWeight_grid_of_lt`,
  `linearIncrementWeight_grid_of_le`, `linearIncrementWeight_eq_one_of_lt_floor`, and
  `linearIncrementWeight_eq_zero_of_floor_lt`.
- `normalizedLinearPath` defines $X_n$. Its continuity, sign reversal, value at zero and one,
  mesh-point identity $X_n(k/n)=a_n^{-1}S_k$, and affine formula on each mesh interval are given
  by `continuous_normalizedLinearPath`, `normalizedLinearPath_neg`, `normalizedLinearPath_zero`,
  `normalizedLinearPath_one`, `normalizedLinearPath_grid`, and `normalizedLinearPath_on_interval`.
- `normalizedLinearPath_before_zero` gives $X_n(t)=a_n^{-1}(1-(nt-k))S_k$ on a mesh interval
  ending at a zero $S_{k+1}=0$.
  `normalizedLinearPath_tail_after_zero` states that if $S_m=0$, then
  $X_n(m/n+(n-m)t/n)=a_n^{-1}\sum_{j<n-m}w_{n-m,j}(t)\xi_{m+j}$.
  `normalizedLinearPath_nonneg_after_grid` extends $S_j\ge0$ for `start ≤ j ≤ n` to $X_n(t)\ge0$
  when `start ≤ nt`; `normalizedLinearPath_nonpos_after_grid` gives the sign-reversed statement.
- `sum_linearIncrementWeight_eq_partialSum_add` writes $X_n(t)$'s unnormalized sum as the partial
  sum through $\lfloor nt\rfloor$ plus the current weighted increment.
  `abs_normalizedLinearPath_sub_normalizedStepPath_le` bounds the interpolation error by
  $|a_n^{-1}||\xi_{\lfloor nt\rfloor}|$.
- `normalizedLinearContinuousPathIcc` and `normalizedLinearCadlagPathIcc` bundle the same path in
  continuous and càdlàg path spaces; their `_apply` theorems give evaluation formulas.
  `j1EDist_normalizedStepPath_linear_le` bounds the Skorokhod $J_1$ distance to the step path by
  $|a_n^{-1}|\max_{k\le n}|\xi_k|$.

Probability laws are defined separately in `Core.lean`.
-/

open _root_.Set

@[expose] public section

namespace ProbabilityTheory.RandomWalk

/-- Weight of increment `k` at continuous time `t` in the polygonal
interpolation with `n` equal time steps. -/
def linearIncrementWeight (n k : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 ((n : ℝ) * t - k))

theorem continuous_linearIncrementWeight (n k : ℕ) :
    Continuous (linearIncrementWeight n k) := by
  unfold linearIncrementWeight
  fun_prop

theorem linearIncrementWeight_nonneg (n k : ℕ) (t : ℝ) :
    0 ≤ linearIncrementWeight n k t := by
  simp [linearIncrementWeight]

theorem linearIncrementWeight_le_one (n k : ℕ) (t : ℝ) :
    linearIncrementWeight n k t ≤ 1 := by
  simp [linearIncrementWeight]

@[simp]
theorem linearIncrementWeight_zero (n k : ℕ) :
    linearIncrementWeight n k 0 = 0 := by
  simp [linearIncrementWeight]

@[simp]
theorem linearIncrementWeight_one_of_lt {n k : ℕ} (hk : k < n) :
    linearIncrementWeight n k 1 = 1 := by
  have hcast : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr hk
  have h : (1 : ℝ) ≤ (n : ℝ) - k := by
    push_cast at hcast
    linarith
  simp only [linearIncrementWeight, mul_one]
  rw [max_eq_right (by linarith), min_eq_left h]

theorem linearIncrementWeight_grid_of_lt {n k i : ℕ}
    (hn : 0 < n) (hi : i < k) :
    linearIncrementWeight n i ((k : ℝ) / n) = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hgrid : (n : ℝ) * ((k : ℝ) / n) = k := by field_simp
  have hcast : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr hi
  have h : (1 : ℝ) ≤ (k : ℝ) - i := by
    push_cast at hcast
    linarith
  simp only [linearIncrementWeight, hgrid]
  rw [max_eq_right (by linarith), min_eq_left h]

theorem linearIncrementWeight_grid_of_le {n k i : ℕ}
    (hn : 0 < n) (hi : k ≤ i) :
    linearIncrementWeight n i ((k : ℝ) / n) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hgrid : (n : ℝ) * ((k : ℝ) / n) = k := by field_simp
  have hcast : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  simp only [linearIncrementWeight, hgrid]
  rw [max_eq_left (by linarith)]
  simp

theorem linearIncrementWeight_eq_one_of_lt_floor {n i : ℕ} {t : ℝ}
    (hnt : 0 ≤ (n : ℝ) * t) (hi : i < ⌊(n : ℝ) * t⌋₊) :
    linearIncrementWeight n i t = 1 := by
  have hcast : ((i + 1 : ℕ) : ℝ) ≤ (⌊(n : ℝ) * t⌋₊ : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr hi
  have hfloor : (⌊(n : ℝ) * t⌋₊ : ℝ) ≤ (n : ℝ) * t :=
    Nat.floor_le hnt
  have h : (1 : ℝ) ≤ (n : ℝ) * t - i := by
    push_cast at hcast
    linarith
  simp only [linearIncrementWeight]
  rw [max_eq_right (by linarith), min_eq_left h]

theorem linearIncrementWeight_eq_zero_of_floor_lt {n i : ℕ} {t : ℝ}
    (hi : ⌊(n : ℝ) * t⌋₊ < i) :
    linearIncrementWeight n i t = 0 := by
  have hcast : ((⌊(n : ℝ) * t⌋₊ + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr hi
  have hlt : (n : ℝ) * t < (⌊(n : ℝ) * t⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  push_cast at hcast
  simp only [linearIncrementWeight]
  rw [max_eq_left (by linarith)]
  simp

/-- The normalized polygonal interpolation of the first `n` increments. -/
noncomputable def normalizedLinearPath (scale : ℕ → ℝ) (n : ℕ)
    (increment : ℕ → ℝ) (t : ℝ) : ℝ :=
  (scale n)⁻¹ * ∑ k ∈ Finset.range n,
    linearIncrementWeight n k t * increment k

/-- Sign reversal of all increments reverses the polygonal path. -/
theorem normalizedLinearPath_neg (scale : ℕ → ℝ) (n : ℕ)
    (increment : ℕ → ℝ) (t : ℝ) :
    normalizedLinearPath scale n (fun j => -increment j) t =
      -normalizedLinearPath scale n increment t := by
  unfold normalizedLinearPath
  simp only [mul_neg, Finset.sum_neg_distrib]

theorem continuous_normalizedLinearPath (scale : ℕ → ℝ) (n : ℕ)
    (increment : ℕ → ℝ) :
    Continuous (normalizedLinearPath scale n increment) := by
  unfold normalizedLinearPath
  exact continuous_const.mul <| continuous_finsetSum _ fun k _ ↦
    (continuous_linearIncrementWeight n k).mul continuous_const

@[simp]
theorem normalizedLinearPath_zero (scale : ℕ → ℝ) (n : ℕ)
    (increment : ℕ → ℝ) :
    normalizedLinearPath scale n increment 0 = 0 := by
  simp [normalizedLinearPath]

/-- At time one the polygonal path reaches the normalized `n`-step sum. -/
@[simp]
theorem normalizedLinearPath_one (scale : ℕ → ℝ) (n : ℕ)
    (increment : ℕ → ℝ) :
    normalizedLinearPath scale n increment 1 =
      (scale n)⁻¹ * AdditivePath.displacement n increment := by
  unfold normalizedLinearPath AdditivePath.displacement
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [linearIncrementWeight_one_of_lt (Finset.mem_range.mp hk), one_mul]

/-- At every grid time `k/n`, the polygonal interpolation agrees with the
normalized partial sum. -/
theorem normalizedLinearPath_grid (scale : ℕ → ℝ) {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) (increment : ℕ → ℝ) :
    normalizedLinearPath scale n increment ((k : ℝ) / n) =
      (scale n)⁻¹ * AdditivePath.displacement k increment := by
  unfold normalizedLinearPath AdditivePath.displacement
  congr 1
  calc
    ∑ i ∈ Finset.range n,
        linearIncrementWeight n i ((k : ℝ) / n) * increment i =
        ∑ i ∈ Finset.range k,
          linearIncrementWeight n i ((k : ℝ) / n) * increment i := by
      symm
      apply Finset.sum_subset (Finset.range_mono hk)
      intro i hi hnmem
      rw [linearIncrementWeight_grid_of_le hn]
      · simp
      · exact Nat.le_of_not_gt (fun hik ↦ hnmem (Finset.mem_range.mpr hik))
    _ = ∑ i ∈ Finset.range k, increment i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [linearIncrementWeight_grid_of_lt hn (Finset.mem_range.mp hi), one_mul]

/-- On each mesh interval, the polygonal path is affine between its
two adjacent partial sums. -/
theorem normalizedLinearPath_on_interval
    (scale : ℕ → ℝ) {n k : ℕ} (hk : k < n)
    (increment : ℕ → ℝ) (t : ℝ)
    (hleft : (k : ℝ) ≤ (n : ℝ) * t)
    (hright : (n : ℝ) * t ≤ (k + 1 : ℕ)) :
    normalizedLinearPath scale n increment t =
      (scale n)⁻¹ *
        (AdditivePath.displacement k increment +
          ((n : ℝ) * t - k) * increment k) := by
  have hweight_lt (i : ℕ) (hi : i < k) :
      linearIncrementWeight n i t = 1 := by
    have hcast : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.succ_le_iff.mpr hi
    push_cast at hcast
    unfold linearIncrementWeight
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have hweight_gt (i : ℕ) (hi : k < i) :
      linearIncrementWeight n i t = 0 := by
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast Nat.succ_le_iff.mpr hi
    unfold linearIncrementWeight
    rw [max_eq_left (by push_cast at hcast hright ⊢; linarith)]
    simp
  have hweight_eq :
      linearIncrementWeight n k t = (n : ℝ) * t - k := by
    unfold linearIncrementWeight
    rw [max_eq_right (by linarith), min_eq_right (by push_cast at hright ⊢; linarith)]
  have hsum :
      ∑ i ∈ Finset.range n, linearIncrementWeight n i t * increment i =
        AdditivePath.displacement k increment +
          ((n : ℝ) * t - k) * increment k := by
    have hsplit :
        ∑ i ∈ Finset.range n, linearIncrementWeight n i t * increment i =
          ∑ i ∈ Finset.range k, linearIncrementWeight n i t * increment i +
            ∑ i ∈ Finset.Ico k n, linearIncrementWeight n i t * increment i := by
      exact (Finset.sum_range_add_sum_Ico
        (fun i => linearIncrementWeight n i t * increment i) hk.le).symm
    rw [hsplit]
    have hfirst :
        ∑ i ∈ Finset.range k, linearIncrementWeight n i t * increment i =
          AdditivePath.displacement k increment := by
      unfold AdditivePath.displacement
      apply Finset.sum_congr rfl
      intro i hi
      rw [hweight_lt i (Finset.mem_range.mp hi), one_mul]
    have hsecond :
        ∑ i ∈ Finset.Ico k n, linearIncrementWeight n i t * increment i =
          ((n : ℝ) * t - k) * increment k := by
      rw [Finset.sum_eq_single k]
      · rw [hweight_eq]
      · intro i hi hik
        rw [hweight_gt i (lt_of_le_of_ne (Finset.mem_Ico.mp hi).1 hik.symm), zero_mul]
      · intro hnot
        exact (hnot (Finset.mem_Ico.mpr ⟨le_rfl, hk⟩)).elim
    rw [hfirst, hsecond]
  simp only [normalizedLinearPath, hsum]

/-- On a mesh interval ending at a zero, the interpolated value is
the left endpoint value multiplied by the remaining affine fraction. -/
theorem normalizedLinearPath_before_zero
    (scale : ℕ → ℝ) {n k : ℕ} (hk : k < n)
    (increment : ℕ → ℝ)
    (hzero : AdditivePath.displacement (k + 1) increment = 0)
    (t : ℝ) (hleft : (k : ℝ) ≤ (n : ℝ) * t)
    (hright : (n : ℝ) * t ≤ (k + 1 : ℕ)) :
    normalizedLinearPath scale n increment t =
      (scale n)⁻¹ *
        (1 - ((n : ℝ) * t - k)) *
          AdditivePath.displacement k increment := by
  have hinc : increment k =
      -AdditivePath.displacement k increment := by
    have hsucc := AdditivePath.displacement_succ k increment
    rw [hzero] at hsucc
    linarith
  rw [normalizedLinearPath_on_interval scale hk increment t hleft hright,
    hinc]
  ring

/-- After a zero at lattice index `start`, the tail of a normalized
polygonal walk is the same weighted increment block with the new time
mesh. -/
theorem normalizedLinearPath_tail_after_zero
    (scale : ℕ → ℝ) {n start : ℕ} (hn : 0 < n)
    (hstart : start ≤ n) (increment : ℕ → ℝ)
    (hzero : AdditivePath.displacement start increment = 0)
    (t : unitInterval) :
    normalizedLinearPath scale n increment
        ((start : ℝ) / n + ((n - start : ℕ) : ℝ) / n * (t : ℝ)) =
      (scale n)⁻¹ *
        ∑ j ∈ Finset.range (n - start),
          linearIncrementWeight (n - start) j (t : ℝ) *
            increment (start + j) := by
  let length := n - start
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have htime : (n : ℝ) *
      ((start : ℝ) / n + (length : ℝ) / n * (t : ℝ)) =
      (start : ℝ) + (length : ℝ) * (t : ℝ) := by
    field_simp
  have hfirst (i : ℕ) (hi : i < start) :
      linearIncrementWeight n i
        ((start : ℝ) / n + (length : ℝ) / n * (t : ℝ)) = 1 := by
    have hlt : (i : ℝ) + 1 ≤ (start : ℝ) := by
      exact_mod_cast Nat.succ_le_iff.mpr hi
    have hnonneg : 0 ≤ (length : ℝ) * (t : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) t.property.1
    simp only [linearIncrementWeight, htime]
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have hsecond (j : ℕ) :
      linearIncrementWeight n (start + j)
        ((start : ℝ) / n + (length : ℝ) / n * (t : ℝ)) =
      linearIncrementWeight length j (t : ℝ) := by
    simp only [linearIncrementWeight, htime]
    have harg : (start : ℝ) + (length : ℝ) * (t : ℝ) -
        (↑(start + j) : ℝ) = (length : ℝ) * (t : ℝ) - j := by
      push_cast
      ring
    rw [harg]
  have hnadd : n = start + length := by
    dsimp [length]
    omega
  have hsum :
      (∑ i ∈ Finset.range n,
        linearIncrementWeight n i
          ((start : ℝ) / n + (length : ℝ) / n * (t : ℝ)) *
            increment i) =
      ∑ j ∈ Finset.range length,
        linearIncrementWeight length j (t : ℝ) *
          increment (start + j) := by
    conv_lhs => rw [hnadd]
    rw [Finset.sum_range_add]
    have hprefix :
        (∑ i ∈ Finset.range start,
          linearIncrementWeight n i
            ((start : ℝ) / n + (length : ℝ) / n * (t : ℝ)) *
            increment i) = 0 := by
      apply Eq.trans _ hzero
      change (∑ i ∈ Finset.range start,
        linearIncrementWeight n i
          ((start : ℝ) / n + (length : ℝ) / n * (t : ℝ)) *
            increment i) = ∑ i ∈ Finset.range start, increment i
      apply Finset.sum_congr rfl
      intro i hi
      rw [hfirst i (Finset.mem_range.mp hi), one_mul]
    rw [hnadd] at hprefix
    rw [hprefix, zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    have hsecond' := hsecond j
    rw [hnadd] at hsecond'
    rw [hsecond']
  exact congrArg ((scale n)⁻¹ * ·) hsum

/-- Nonnegative grid values on a final interval imply nonnegativity
throughout the interpolated final interval. -/
theorem normalizedLinearPath_nonneg_after_grid
    (scale : ℕ → ℝ) {n start : ℕ} (hn : 0 < n)
    (hscale : 0 < scale n) (hstart : start ≤ n)
    (increment : ℕ → ℝ)
    (hgrid : ∀ j : ℕ, start ≤ j → j ≤ n →
      0 ≤ AdditivePath.displacement j increment)
    (t : unitInterval)
    (ht : (start : ℝ) ≤ (n : ℝ) * (t : ℝ)) :
    0 ≤ normalizedLinearPath scale n increment t := by
  let j := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hnt : 0 ≤ (n : ℝ) * (t : ℝ) :=
    mul_nonneg (Nat.cast_nonneg n) t.property.1
  have hfloor : (j : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
    Nat.floor_le hnt
  have hupper : (n : ℝ) * (t : ℝ) ≤ n := by
    calc
      (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg n)
      _ = n := by ring
  have hjle : j ≤ n := Nat.floor_le_of_le hupper
  have hjstart : start ≤ j := by
    rw [Nat.le_floor_iff hnt]
    exact ht
  by_cases hjn : j = n
  · have ht1 : (t : ℝ) = 1 := by
      have hnj : (n : ℝ) ≤ (n : ℝ) * (t : ℝ) := by simpa [j, hjn] using hfloor
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
    rw [ht1, normalizedLinearPath_one]
    exact mul_nonneg (inv_nonneg.mpr hscale.le) (hgrid n (by omega) le_rfl)
  · have hjlt : j < n := lt_of_le_of_ne hjle hjn
    have hright : (n : ℝ) * (t : ℝ) ≤ (j + 1 : ℕ) := by
      have hlt := Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))
      push_cast
      exact le_of_lt (by simpa only [j] using hlt)
    rw [normalizedLinearPath_on_interval scale hjlt increment (t : ℝ)
      hfloor hright]
    let w : ℝ := (n : ℝ) * (t : ℝ) - j
    have hw0 : 0 ≤ w := sub_nonneg.mpr hfloor
    have hw1 : w ≤ 1 := by
      dsimp [w]
      push_cast at hright
      linarith
    have hconvex :
        AdditivePath.displacement j increment + w * increment j =
          (1 - w) * AdditivePath.displacement j increment +
            w * AdditivePath.displacement (j + 1) increment := by
      rw [AdditivePath.displacement_succ]
      ring
    change 0 ≤ (scale n)⁻¹ *
      (AdditivePath.displacement j increment + w * increment j)
    rw [hconvex]
    exact mul_nonneg (inv_nonneg.mpr hscale.le)
      (add_nonneg
        (mul_nonneg (by linarith) (hgrid j hjstart hjle))
        (mul_nonneg hw0 (hgrid (j + 1) (by omega) (by omega))))

/-- Nonpositive grid values on a final interval imply nonpositivity
throughout the interpolated final interval. -/
theorem normalizedLinearPath_nonpos_after_grid
    (scale : ℕ → ℝ) {n start : ℕ} (hn : 0 < n)
    (hscale : 0 < scale n) (hstart : start ≤ n)
    (increment : ℕ → ℝ)
    (hgrid : ∀ j : ℕ, start ≤ j → j ≤ n →
      AdditivePath.displacement j increment ≤ 0)
    (t : unitInterval)
    (ht : (start : ℝ) ≤ (n : ℝ) * (t : ℝ)) :
    normalizedLinearPath scale n increment t ≤ 0 := by
  have hneg : ∀ j : ℕ, start ≤ j → j ≤ n →
      0 ≤ AdditivePath.displacement j (fun i => -increment i) := by
    intro j hsj hjn
    rw [AdditivePath.displacement_neg]
    exact neg_nonneg.mpr (hgrid j hsj hjn)
  have h := normalizedLinearPath_nonneg_after_grid scale hn hscale
    hstart (fun i => -increment i) hneg t ht
  rw [normalizedLinearPath_neg] at h
  exact neg_nonneg.mp h

theorem sum_linearIncrementWeight_eq_partialSum_add
    {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hfloor : ⌊(n : ℝ) * t⌋₊ < n) (increment : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, linearIncrementWeight n i t * increment i =
      AdditivePath.displacement ⌊(n : ℝ) * t⌋₊ increment +
        linearIncrementWeight n ⌊(n : ℝ) * t⌋₊ t *
          increment ⌊(n : ℝ) * t⌋₊ := by
  let m := ⌊(n : ℝ) * t⌋₊
  let f : ℕ → ℝ := fun i ↦ linearIncrementWeight n i t * increment i
  have hnt : 0 ≤ (n : ℝ) * t :=
    mul_nonneg (Nat.cast_nonneg n) ht
  have hleft : ∑ i ∈ Finset.range m, f i = AdditivePath.displacement m increment := by
    unfold AdditivePath.displacement
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [f, m]
    rw [linearIncrementWeight_eq_one_of_lt_floor hnt
      (Finset.mem_range.mp hi), one_mul]
  have hright : ∑ i ∈ Finset.Ico m n, f i = f m := by
    apply Finset.sum_eq_single m
    · intro i hi him
      have hmi : m < i := lt_of_le_of_ne (Finset.mem_Ico.mp hi).1 him.symm
      dsimp [f, m] at hmi ⊢
      rw [linearIncrementWeight_eq_zero_of_floor_lt hmi, zero_mul]
    · intro hm
      exact (hm (Finset.mem_Ico.mpr ⟨le_rfl, hfloor⟩)).elim
  change ∑ i ∈ Finset.range n, f i =
    AdditivePath.displacement m increment + f m
  rw [← Finset.sum_range_add_sum_Ico f (Nat.le_of_lt hfloor),
    hleft, hright]

/-- At a time in `[0,1]`, polygonal interpolation differs from the
right-continuous step path by at most the size of the current normalized
increment. -/
theorem abs_normalizedLinearPath_sub_normalizedStepPath_le
    (scale : ℕ → ℝ) {n : ℕ} (increment : ℕ → ℝ)
    (t : unitInterval) :
    |normalizedLinearPath scale n increment t -
        normalizedStepPath scale n increment t| ≤
      |(scale n)⁻¹| * |increment ⌊(n : ℝ) * (t : ℝ)⌋₊| := by
  let m := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hmn : m ≤ n := by
    apply Nat.floor_le_of_le
    calc
      (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg n)
      _ = n := by ring
  by_cases hmlt : m < n
  · have hsum := sum_linearIncrementWeight_eq_partialSum_add
      t.property.1 hmlt increment
    rw [normalizedLinearPath, normalizedStepPath, hsum]
    rw [mul_add, add_sub_cancel_left, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) <|
        abs_le.2 ⟨by
          linarith [linearIncrementWeight_nonneg n m t], by
          simpa using linearIncrementWeight_le_one n m t⟩)
      (abs_nonneg _)
  · have hmeq : m = n := Nat.le_antisymm hmn (Nat.le_of_not_gt hmlt)
    have hnt : 0 ≤ (n : ℝ) * (t : ℝ) :=
      mul_nonneg (Nat.cast_nonneg n) t.property.1
    have hsum :
        ∑ i ∈ Finset.range n,
            linearIncrementWeight n i t * increment i =
          AdditivePath.displacement n increment := by
      unfold AdditivePath.displacement
      apply Finset.sum_congr rfl
      intro i hi
      have him : i < m := by simpa [hmeq] using Finset.mem_range.mp hi
      rw [linearIncrementWeight_eq_one_of_lt_floor hnt him, one_mul]
    rw [normalizedLinearPath, normalizedStepPath, hsum]
    change |(scale n)⁻¹ * AdditivePath.displacement n increment -
        (scale n)⁻¹ * AdditivePath.displacement m increment| ≤
      |(scale n)⁻¹| * |increment m|
    rw [hmeq]
    simp only [sub_self, abs_zero]
    positivity

/-- The normalized polygonal interpolation, restricted to `[0,1]` and
bundled as a continuous path. -/
noncomputable def normalizedLinearContinuousPathIcc
    (scale : ℕ → ℝ) (n : ℕ) (increment : ℕ → ℝ) :
    C(unitInterval, ℝ) where
  toFun t := normalizedLinearPath scale n increment t
  continuous_toFun :=
    (continuous_normalizedLinearPath scale n increment).comp
      continuous_subtype_val

@[simp]
theorem normalizedLinearContinuousPathIcc_apply
    (scale : ℕ → ℝ) (n : ℕ) (increment : ℕ → ℝ)
    (t : unitInterval) :
    normalizedLinearContinuousPathIcc scale n increment t =
      normalizedLinearPath scale n increment t :=
  rfl

/-- The same polygonal path, viewed in the Skorokhod càdlàg path space. -/
noncomputable def normalizedLinearCadlagPathIcc
    (scale : ℕ → ℝ) (n : ℕ) (increment : ℕ → ℝ) :
    CadlagPath unitInterval ℝ :=
  Skorokhod.ofContinuousMap
    (normalizedLinearContinuousPathIcc scale n increment)

@[simp]
theorem normalizedLinearCadlagPathIcc_apply
    (scale : ℕ → ℝ) (n : ℕ) (increment : ℕ → ℝ)
    (t : unitInterval) :
    normalizedLinearCadlagPathIcc scale n increment t =
      normalizedLinearPath scale n increment t :=
  rfl

/-- The Skorokhod distance from the right-continuous step path to its
polygonal interpolation is controlled by the largest normalized jump. -/
theorem j1EDist_normalizedStepPath_linear_le
    (scale : ℕ → ℝ) (n : ℕ) (increment : ℕ → ℝ) :
    Skorokhod.j1EDist (normalizedStepCadlagPathIcc scale n increment)
        (normalizedLinearCadlagPathIcc scale n increment) ≤
      ENNReal.ofReal (|(scale n)⁻¹| * maxAbsUpTo n increment) := by
  refine (Skorokhod.j1EDist_le_uniformEDist _ _).trans ?_
  refine iSup_le fun t ↦ ?_
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm]
  exact (abs_normalizedLinearPath_sub_normalizedStepPath_le
    scale increment t).trans <| mul_le_mul_of_nonneg_left
      (abs_increment_le_maxAbsUpTo increment
        (Nat.floor_le_of_le <| by
          calc
            (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg n)
            _ = n := by ring))
      (abs_nonneg _)

end ProbabilityTheory.RandomWalk
