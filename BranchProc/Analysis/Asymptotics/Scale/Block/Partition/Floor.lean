/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang

-/

module

public import BranchProc.Analysis.Asymptotics.Scale.Block.Length
public import BranchProc.Combinatorics.Sequence.Block
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace BranchProc

/-!
# Uniform time partitions rounded down on the integer grid

## Public declarations

In `Asymptotics.FloorPartition`:

* `cut m n j = floor(n (j/m))` and `length m n j` define the source floor
  cuts and consecutive differences. `cut_zero`, `monotone_cut`, `cut_last`
  and `blockStart_eq_cut` give their endpoints and exact total duration.
* `dist_grid_le_of_mem_cell`: every positive observation in cell j lies
  within 1/m of j/m, including the last step of that cell.
* `dist_grid_le_of_cut`: the rounded left endpoint has error at most 1/n.
* `tendsto_length_div_nat`: at fixed m>0, every cell length divided by n
  tends to 1/m. The existing general floor-segment limit is reused.

* `Asymptotics.FloorPartition.exists_prefix_cut`: for m,n>0 and k<n,
  some j<m has cut(m,n,j)≤k and normalized endpoint distance
  `0≤(k+1)/n−j/m≤1/m+1/n`. Both the preceding observation and endpoint
  are retained, as needed by first-crossing prefix comparisons.

This is the deterministic rounding in B. Mallein, *N-branching random walk
with α-stable spine*, arXiv:1503.03762v2, Lemma 2.6, p.7. No remainder is
lost; the last cut is exactly n. The preceding-cut comparison is used in
the fixed prefix mesh of Mallein v2, proof of Lemma 3.3, p.9.
-/

@[expose] public section
namespace Asymptotics.FloorPartition
open _root_.Filter
open Combinatorics.Sequence
open scoped _root_.Topology

/-- Uniform cut rounded down, using the common scalar floor-length operation. -/
noncomputable def cut (m n j : ℕ) : ℕ :=
  floorBlockLength (fun n => (n : ℝ) * ((j : ℝ) / m)) n

/-- Number of actual steps between consecutive floor cuts. -/
noncomputable def length (m n j : ℕ) : ℕ := cut m n (j + 1) - cut m n j

@[simp] theorem cut_zero (m n : ℕ) : cut m n 0 = 0 := by simp [cut, floorBlockLength]

theorem monotone_cut (m n : ℕ) : Monotone (cut m n) := by
  intro i j hij
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg m)

@[simp] theorem cut_last {m : ℕ} (hm : 0 < m) (n : ℕ) : cut m n m = n := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [cut, floorBlockLength, hmR]

theorem blockStart_eq_cut (m n j : ℕ) : blockStart (length m n) j = cut m n j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [blockStart_succ, ih, length]
    have h := monotone_cut m n (Nat.le_succ j)
    change cut m n j ≤ cut m n (j + 1) at h
    omega

/-- Rounding does not change the limiting positive proportion of any cell. -/
theorem tendsto_length_div_nat {m : ℕ} (hm : 0 < m) (j : ℕ) :
    Tendsto (fun n => (length m n j : ℝ) / n) atTop (nhds (1 / (m : ℝ))) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have h := tendsto_floorSegmentLength_div_nat
    (left := (j : ℝ) / m) (right := ((j + 1 : ℕ) : ℝ) / m)
    (div_nonneg (Nat.cast_nonneg _) hmR.le)
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hmR.le)
  have heq : ((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m = 1 / (m : ℝ) := by push_cast; ring
  simpa only [heq, length, cut] using h

/-- Every step actually assigned to a floor cell is close to its left
sample time. This includes the endpoint and needs no n≥m premise. -/
theorem dist_grid_le_of_mem_cell {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (j i : ℕ) (hi : i < length m n j) :
    dist (Set.projIcc 0 1 zero_le_one
      (((blockStart (length m n) j + (i + 1) : ℕ) : ℝ) / n))
      (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)) ≤ 1 / (m : ℝ) := by
  rw [blockStart_eq_cut]
  let k := cut m n j + (i + 1)
  have hcut := monotone_cut m n (Nat.le_succ j)
  have hk : cut m n j < k ∧ k ≤ cut m n (j + 1) := by
    dsimp [k, length] at *
    omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hfloor := Nat.lt_floor_add_one ((n : ℝ) * ((j : ℝ) / m))
  have hupper := Nat.floor_le
    (mul_nonneg hnR.le (div_nonneg (Nat.cast_nonneg (j + 1)) hmR.le))
  have hlow : (j : ℝ) / m ≤ (k : ℝ) / n := by
    apply (le_div_iff₀ hnR).2
    have hkk : ((cut m n j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
    dsimp [cut, floorBlockLength] at hkk
    nlinarith
  have hupp : (k : ℝ) / n ≤ ((j + 1 : ℕ) : ℝ) / m := by
    apply (div_le_iff₀ hnR).2
    have hkk : (k : ℝ) ≤ (cut m n (j + 1) : ℝ) := by exact_mod_cast hk.2
    dsimp [cut, floorBlockLength] at hkk
    nlinarith
  rw [Subtype.dist_eq, Real.dist_eq]
  calc
    _ ≤ |(k : ℝ) / n - (j : ℝ) / m| := Set.abs_projIcc_sub_projIcc zero_le_one
    _ ≤ 1 / (m : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
      have heq : ((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m = 1 / (m : ℝ) := by push_cast; ring
      linarith

/-- The rounded left cut differs from its nominal grid point by at most 1/n. -/
theorem dist_grid_le_of_cut (m : ℕ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    dist (Set.projIcc 0 1 zero_le_one ((cut m n j : ℝ) / n))
      (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)) ≤ 1 / (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnonneg : 0 ≤ (n : ℝ) * ((j : ℝ) / m) := by positivity
  have hlo : (cut m n j : ℝ) ≤ (n : ℝ) * ((j : ℝ) / m) := by
    exact Nat.floor_le hnonneg
  have hhi : (n : ℝ) * ((j : ℝ) / m) < (cut m n j : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hle : (cut m n j : ℝ) / n ≤ (j : ℝ) / m :=
    (div_le_iff₀ hnR).2 (by simpa only [mul_comm] using hlo)
  have herror : |(cut m n j : ℝ) / n - (j : ℝ) / m| ≤ 1 / (n : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    apply (le_div_iff₀ hnR).2
    have heq : -((cut m n j : ℝ) / n - (j : ℝ) / m) * n =
        (n : ℝ) * ((j : ℝ) / m) - cut m n j := by field_simp; ring
    rw [heq]
    linarith
  rw [Subtype.dist_eq, Real.dist_eq]
  exact (Set.abs_projIcc_sub_projIcc zero_le_one).trans herror

/-- A fixed finite grid has a cut no later than the observation just before
the endpoint, at time-distance at most `1/m+1/n` from that endpoint. -/
theorem exists_prefix_cut {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : k < n) :
    ∃ j : Fin m, cut m n j ≤ k ∧
      0 ≤ ((k + 1 : ℕ) : ℝ) / n - (j : ℝ) / m ∧
      ((k + 1 : ℕ) : ℝ) / n - (j : ℝ) / m ≤ 1 / (m : ℝ) + 1 / (n : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let J := ⌊(k : ℝ) * m / n⌋₊
  have hx : 0 ≤ (k : ℝ) * m / n := by positivity
  have hJlo : (J : ℝ) ≤ (k : ℝ) * m / n := Nat.floor_le hx
  have hJhi : (k : ℝ) * m / n < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hJ : J < m := by
    apply (Nat.floor_lt hx).mpr
    apply (div_lt_iff₀ hnR).2
    have hkR : (k : ℝ) < n := by exact_mod_cast hk
    nlinarith
  refine ⟨⟨J,hJ⟩, ?_, ?_, ?_⟩
  · have hcut : (cut m n J : ℝ) ≤ (n : ℝ) * ((J : ℝ) / m) :=
      Nat.floor_le (by positivity)
    have hj := (le_div_iff₀ hnR).mp hJlo
    have ht : (n : ℝ) * ((J : ℝ) / m) ≤ k := by
      apply (le_of_mul_le_mul_right ?_ hmR)
      calc
        (n : ℝ) * ((J : ℝ) / m) * m = (J : ℝ) * n := by field_simp
        _ ≤ (k : ℝ) * m := hj
    exact_mod_cast hcut.trans ht
  · have hj := (le_div_iff₀ hnR).mp hJlo
    have ht : (J : ℝ) / m ≤ (k : ℝ) / n := by
      apply (div_le_div_iff₀ hmR hnR).2
      exact hj
    change 0 ≤ ((k + 1 : ℕ) : ℝ) / n - (J : ℝ) / m
    push_cast
    have hu : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n :=
      div_le_div_of_nonneg_right (by linarith) hnR.le
    linarith
  · have hj := (div_lt_iff₀ hnR).mp hJhi
    have ht : (k : ℝ) / n < ((J : ℝ) + 1) / m := by
      apply (div_lt_div_iff₀ hnR hmR).2
      nlinarith
    change ((k + 1 : ℕ) : ℝ) / n - (J : ℝ) / m ≤ _
    push_cast
    rw [add_div] at ht ⊢
    linarith

end Asymptotics.FloorPartition
end
