/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Block.Corridor.Basic

namespace BranchProc

/-!
# Geometry of finite block corridors

These deterministic estimates express how bounds on block sums control
displacements and corridor events. The event predicates themselves are
defined in `Corridor/Basic.lean`.

## Public declarations

Let $D(t)=\operatorname{displacement}(t)$ and
$B(s,k)=\operatorname{blockSum}(s,k)$. If $|B(s,k)|\le r$ for every
$k\le n$, then `abs_partialSum_add_sub_partialSum_add_le_two_mul` gives
$|D(s+\ell)-D(s+k)|\le2r$ for $k,\ell\le n$, and
`abs_partialSum_nextBlock_add_sub_partialSum_add_le_three_mul` gives the
corresponding $3r$ bound for positions in consecutive blocks.

`displacement_mem_Icc_of_start_mem_shrunken` and
`displacement_mem_Ioo_of_start_mem_shrunken` show that a block start in the
interval contracted by $r$, together with a block deviation bounded by $r$,
keeps all positions in the original closed or open interval. Finally,
`startMargin_subset_blockCorridor_union_largeDeviation` states the
endpoint-margin dichotomy: an increment path starting in the shrunken
corridor either remains in the corridor throughout the block or has a
relative block displacement at least as large as the prescribed radius.
-/

@[expose] public section

namespace ProbabilityTheory.RandomWalk

/-- Uniform displacement bounds from one block start control the distance
between any two positions inside that block. -/
theorem abs_partialSum_add_sub_partialSum_add_le_two_mul
    {radius : ℝ} {start length left right : ℕ} {increment : ℕ → ℝ}
    (hleft : left ≤ length) (hright : right ≤ length)
    (hdeviation : ∀ k ≤ length,
      |AdditivePath.blockSum start k increment| ≤ radius) :
    |AdditivePath.displacement (start + right) increment -
        AdditivePath.displacement (start + left) increment| ≤ 2 * radius := by
  rw [AdditivePath.displacement_add_eq_add_blockSum, AdditivePath.displacement_add_eq_add_blockSum]
  calc
    |_ - _| =
        |AdditivePath.blockSum start right increment - AdditivePath.blockSum start left increment| := by
      congr 1
      ring
    _ ≤ |AdditivePath.blockSum start right increment| +
        |AdditivePath.blockSum start left increment| := abs_sub _ _
    _ ≤ radius + radius :=
      add_le_add (hdeviation right hright) (hdeviation left hleft)
    _ = 2 * radius := by ring

/-- Uniform displacement bounds in two consecutive blocks control the
distance between a position in the first block and one in the second. -/
theorem abs_partialSum_nextBlock_add_sub_partialSum_add_le_three_mul
    {radius : ℝ} {start length left right : ℕ} {increment : ℕ → ℝ}
    (hleft : left ≤ length) (hright : right ≤ length)
    (hfirst : ∀ k ≤ length,
      |AdditivePath.blockSum start k increment| ≤ radius)
    (hnext : ∀ k ≤ length,
      |AdditivePath.blockSum (start + length) k increment| ≤ radius) :
    |AdditivePath.displacement (start + length + right) increment -
        AdditivePath.displacement (start + left) increment| ≤ 3 * radius := by
  rw [AdditivePath.displacement_add_eq_add_blockSum, AdditivePath.displacement_add_eq_add_blockSum,
    AdditivePath.displacement_add_eq_add_blockSum]
  calc
    |_ - _| = |AdditivePath.blockSum start length increment +
          AdditivePath.blockSum (start + length) right increment -
          AdditivePath.blockSum start left increment| := by
      congr 1
      ring
    _ ≤ |AdditivePath.blockSum start length increment +
          AdditivePath.blockSum (start + length) right increment| +
          |AdditivePath.blockSum start left increment| := abs_sub _ _
    _ ≤ (|AdditivePath.blockSum start length increment| +
          |AdditivePath.blockSum (start + length) right increment|) +
          |AdditivePath.blockSum start left increment| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = |AdditivePath.blockSum start length increment| +
          |AdditivePath.blockSum (start + length) right increment| +
          |AdditivePath.blockSum start left increment| := rfl
    _ ≤
        |AdditivePath.blockSum start length increment| +
          |AdditivePath.blockSum (start + length) right increment| +
          |AdditivePath.blockSum start left increment| := le_rfl
    _ ≤ radius + radius + radius :=
      add_le_add
        (add_le_add (hfirst length le_rfl) (hnext right hright))
        (hfirst left hleft)
    _ = 3 * radius := by ring

/-- If the position at a block start lies in an interval shrunk by `radius`
and every relative block displacement has absolute value at most `radius`,
then every position in that block lies in the original interval. -/
theorem displacement_mem_Icc_of_start_mem_shrunken
    {lower upper radius : ℝ}
    {start length : ℕ} {increment : ℕ → ℝ}
    (hstart : lower + radius ≤ AdditivePath.displacement start increment ∧
      AdditivePath.displacement start increment ≤ upper - radius)
    (hdeviation : ∀ k ≤ length,
      |AdditivePath.blockSum start k increment| ≤ radius) :
    ∀ k ≤ length,
      AdditivePath.displacement (start + k) increment ∈ Set.Icc lower upper := by
  intro k hk
  rw [AdditivePath.displacement_add_eq_add_blockSum]
  have hbound := abs_le.mp (hdeviation k hk)
  constructor <;> linarith

/-- The same block argument with strict endpoint margins and strict
oscillation control gives membership in the open interval. -/
theorem displacement_mem_Ioo_of_start_mem_shrunken
    {lower upper radius : ℝ}
    {start length : ℕ} {increment : ℕ → ℝ}
    (hstart : lower + radius < AdditivePath.displacement start increment ∧
      AdditivePath.displacement start increment < upper - radius)
    (hdeviation : ∀ k ≤ length,
      |AdditivePath.blockSum start k increment| ≤ radius) :
    ∀ k ≤ length,
      AdditivePath.displacement (start + k) increment ∈ Set.Ioo lower upper := by
  intro k hk
  rw [AdditivePath.displacement_add_eq_add_blockSum]
  have hbound := abs_le.mp (hdeviation k hk)
  constructor <;> linarith

/-- A path whose block-start position has the required margin either stays in
the target interval throughout the block or has a large relative displacement
inside the slightly enlarged finite maximum. -/
theorem startMargin_subset_blockCorridor_union_largeDeviation
    {lower upper radius : ℝ} (hradius : 0 ≤ radius)
    (start length : ℕ) :
    {increment : ℕ → ℝ |
        lower + radius ≤ AdditivePath.displacement start increment ∧
          AdditivePath.displacement start increment ≤ upper - radius} ⊆
      {increment | ∀ k ≤ length,
          AdditivePath.displacement (start + k) increment ∈ Set.Icc lower upper} ∪
      {increment | ∃ k ∈ Finset.range (length + 1),
          radius ≤ |AdditivePath.blockSum start (k + 1) increment|} := by
  intro increment hmargin
  by_cases hlarge : ∃ k ∈ Finset.range (length + 1),
      radius ≤ |AdditivePath.blockSum start (k + 1) increment|
  · exact Or.inr hlarge
  · left
    apply displacement_mem_Icc_of_start_mem_shrunken hmargin
    intro k hk
    cases k with
    | zero => simpa using hradius
    | succ j =>
        have hj : j ∈ Finset.range (length + 1) := by
          simp
          omega
        have hnot : ¬radius ≤ |AdditivePath.blockSum start (j + 1) increment| :=
          fun h => hlarge ⟨j, hj, h⟩
        exact le_of_lt (lt_of_not_ge hnot)

end ProbabilityTheory.RandomWalk
