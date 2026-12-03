/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Cadlag.Skorokhod.Oscillation.Partition.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.Floor.Ring

namespace BranchProc

/-!
# Range bounds from a finite grid and an oscillation partition

## Public declarations

- `BranchProc.Skorokhod.OscillationBoundedOnPartition.norm_le_of_uniformGrid`: if a
  partition has mesh greater than `1/m`, a path oscillates by at most `ε`
  in each cell, and all values on the uniform `m`-grid have norm at most `R`,
  then every path value has norm at most `R+ε`.

The endpoint value is included in the grid. Each nonterminal partition cell
contains a grid point, so the proof needs no continuity of the path beyond
its stated cell oscillation. This is the finite-observation range argument
for Billingsley's Skorokhod compactness criterion, *Convergence of Probability
Measures*, Wiley, 1968, Chapter 3, §14, Theorem 14.4, p. 119,
https://ru.djvu.online/file/vaaIHv9IWlVeK.
-/

@[expose] public section

open _root_.Set

namespace Skorokhod

/-- A uniform grid finer than the minimum partition gap detects every cell,
and therefore controls the range up to the cell oscillation. -/
theorem OscillationBoundedOnPartition.norm_le_of_uniformGrid
    {E : Type*} [SeminormedAddCommGroup E]
    (partition : OscillationPartition) (path : CadlagPath unitInterval E)
    {ε R : ℝ} (hε : 0 ≤ ε) (hosc : OscillationBoundedOnPartition partition path ε)
    (m : ℕ) (hm : 0 < m) (hmesh : 1 / (m : ℝ) < partition.mesh)
    (grid : Fin (m + 1) → unitInterval) (hgrid : ∀ j, (grid j : ℝ) = (j : ℝ) / m)
    (hbound : ∀ j, ‖path (grid j)‖ ≤ R) :
    ∀ t, ‖path t‖ ≤ R + ε := by
  intro t
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  by_cases ht : t = ⊤
  · have hlast : grid ⟨m, by omega⟩ = ⊤ := by
      apply Subtype.ext
      change (grid ⟨m, by omega⟩ : ℝ) = 1
      rw [hgrid]
      simp [hmR.ne']
    rw [ht, ← hlast]
    exact (hbound _).trans (le_add_of_nonneg_right hε)
  let i := partition.index t
  let l := partition.points i.castSucc
  let r := partition.points i.succ
  have hlr : l < r := partition.strictMono_points i.castSucc_lt_succ
  have hlrR : (l : ℝ) ≤ r := hlr.le
  have hgap : partition.mesh ≤ (r : ℝ) - l := by
    have hx := partition.gap_lower i
    change partition.mesh ≤ dist l r at hx
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlrR)] at hx
    linarith
  let k : ℕ := ⌈(m : ℝ) * (l : ℝ)⌉₊
  have hceil : (m : ℝ) * (l : ℝ) ≤ k := Nat.le_ceil _
  have hceil' : (k : ℝ) < (m : ℝ) * (l : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hmR.le l.property.1)
  have hmul : (m : ℝ) * (l : ℝ) + 1 < (m : ℝ) * (r : ℝ) := by
    have hx := (div_lt_iff₀ hmR).1 (hmesh.trans_le hgap)
    nlinarith
  have hk : k < m := by
    have hx := mul_le_mul_of_nonneg_left r.property.2 hmR.le
    have hkm : (k : ℝ) < m := by simpa only [mul_one] using hceil'.trans_le (hmul.le.trans hx)
    exact_mod_cast hkm
  let j : Fin (m + 1) := ⟨k, by omega⟩
  have hlj : l ≤ grid j := by
    change (l : ℝ) ≤ (grid j : ℝ)
    rw [hgrid]
    exact (le_div_iff₀ hmR).2 (by simpa [j, mul_comm] using hceil)
  have hjr : grid j < r := by
    change (grid j : ℝ) < (r : ℝ)
    rw [hgrid]
    exact (div_lt_iff₀ hmR).2 (by simpa [j, mul_comm] using hceil'.trans hmul)
  have hjtop : grid j ≠ ⊤ := ne_of_lt (hjr.trans_le le_top)
  have hindex : partition.index (grid j) = i :=
    partition.index_eq_of_cell i (grid j) hlj (Or.inl hjr)
  have hd := hosc t (grid j) ht hjtop hindex.symm
  have hnorm : ‖path t‖ ≤ ‖path t - path (grid j)‖ + ‖path (grid j)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (path t - path (grid j)) (path (grid j))
  rw [dist_eq_norm] at hd
  linarith [hbound j]

end Skorokhod

end
