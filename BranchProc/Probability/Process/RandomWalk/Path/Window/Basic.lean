/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Block.Basic

namespace BranchProc

/-!
# Windows for deterministic walk paths

Finite path-window and survival predicates depend only on an initial state
and an increment path.  Measurability and probability laws are developed in
the corresponding probability layer.

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.InWindows`,
  `BranchProc.ProbabilityTheory.RandomWalk.InClosedInterval`,
  `BranchProc.ProbabilityTheory.RandomWalk.FiniteInClosedInterval`, and
  `BranchProc.ProbabilityTheory.RandomWalk.StaysIn`:
  finite paths satisfy $path(k)\in window(k)$, or in the real interval case
  $x+\sum_{j<k}\xi_j\in[l,u]$; `StaysIn` records the positive-time
  condition $x+\sum_{j<k}\xi_j\in A$.
- `BranchProc.ProbabilityTheory.RandomWalk.finiteInClosedInterval_translate_by_initial`:
  $\mathrm{FiniteInClosedInterval}(l,u,x,\xi)\iff\mathrm{FiniteInClosedInterval}(l-x,u-x,0,\xi)$.
- `BranchProc.ProbabilityTheory.RandomWalk.finiteInClosedInterval_blockCoordinates_iff`:
  $\mathrm{FiniteInClosedInterval}(l,u,x,(\xi_{s+k})_{k<n})\iff
  \mathrm{InClosedInterval}(l,u,n,x,(\xi_{s+k})_{k\ge0})$.
- `BranchProc.ProbabilityTheory.RandomWalk.staysIn_Icc_iff_inClosedInterval`:
  $x\in[l,u]\implies(\mathrm{StaysIn}([l,u],n,x,\xi)\iff
  \mathrm{InClosedInterval}(l,u,n,x,\xi))$.
- `BranchProc.ProbabilityTheory.RandomWalk.staysIn_succ_iff`:
  $\mathrm{StaysIn}(A,n+1,x,\xi)\iff(x+\xi_0\in A\land\mathrm{StaysIn}(A,n,x+\xi_0,k\mapsto\xi_{k+1}))$.
- `BranchProc.ProbabilityTheory.RandomWalk.StaysIn.mono_Icc_of_abs_sub_le`,
  `BranchProc.ProbabilityTheory.RandomWalk.add_mem_Icc_of_add_mem_shrunk_Icc_of_abs_sub_le`,
  and `BranchProc.ProbabilityTheory.RandomWalk.StaysIn.and_endpoint_mono_Icc_of_abs_sub_le`:
  if $|x-y|\le m$, then
  translating a path from $y$ to $x$ maps the interval shrunk by $m$ into the
  original interval, including a terminal interval constraint.
- `BranchProc.ProbabilityTheory.RandomWalk.inClosedInterval_add_iff`:
  $\mathrm{InClosedInterval}(l,u,m+n,x,\xi)\iff(\mathrm{InClosedInterval}(l,u,m,x,\xi)\land\mathrm{InClosedInterval}(l,u,n,x+\sum_{j<m}\xi_j,k\mapsto\xi_{m+k}))$.
-/

@[expose] public section

namespace ProbabilityTheory.RandomWalk

/-- A finite path remains in the prescribed window at every coordinate. -/
def InWindows {E : Type*} {n : ℕ} (window : Fin (n + 1) → Set E)
    (path : Fin (n + 1) → E) : Prop :=
  ∀ k, path k ∈ window k

/-- A real increment path, including its time-zero position, remains in a
fixed closed interval through time `n`. -/
def InClosedInterval (lower upper : ℝ) (n : ℕ) (initial : ℝ)
    (increment : ℕ → ℝ) : Prop :=
  InWindows (fun _ : Fin (n + 1) => Set.Icc lower upper)
    (history n initial increment)

/-- Closed-interval membership expressed using exactly the finite vector of
increments that the event observes. -/
def FiniteInClosedInterval (lower upper initial : ℝ) {n : ℕ}
    (increment : Fin n → ℝ) : Prop :=
  ∀ k : Fin (n + 1), initial +
    ∑ j : Fin k, increment
      ⟨j, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩ ∈
        Set.Icc lower upper

/-- Translating the initial position to zero translates both interval
endpoints by the same amount. -/
theorem finiteInClosedInterval_translate_by_initial
    {length : ℕ} (lower upper initial : ℝ)
    (block : Fin length → ℝ) :
    FiniteInClosedInterval lower upper initial block ↔
      FiniteInClosedInterval (lower - initial) (upper - initial) 0 block := by
  simp only [FiniteInClosedInterval, Set.mem_Icc]
  constructor <;> intro h k
  · have hk := h k
    constructor <;> linarith
  · have hk := h k
    constructor <;> linarith

/-- A closed-interval path event factors through its finite coordinate
block. -/
theorem finiteInClosedInterval_blockCoordinates_iff
    (lower upper initial : ℝ) (start n : ℕ) (increment : ℕ → ℝ) :
    FiniteInClosedInterval lower upper initial
        (Combinatorics.Sequence.blockCoordinates start n increment) ↔
      InClosedInterval lower upper n initial
        (fun k => increment (start + k)) := by
  constructor <;> intro h k
  · have hk := h k
    have hsum :
        (∑ j : Fin k, Combinatorics.Sequence.blockCoordinates start n increment
          ⟨j, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩) =
          AdditivePath.displacement k (fun j => increment (start + j)) := by
      rw [Finset.sum_fin_eq_sum_range]
      simp only [AdditivePath.displacement, Combinatorics.Sequence.blockCoordinates]
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    rw [hsum] at hk
    simpa [InClosedInterval, InWindows, history_eq_fromIncrements,
      AdditivePath.fromIncrements] using hk
  · have hk := h k
    have hsum :
        (∑ j : Fin k, Combinatorics.Sequence.blockCoordinates start n increment
          ⟨j, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩) =
          AdditivePath.displacement k (fun j => increment (start + j)) := by
      rw [Finset.sum_fin_eq_sum_range]
      simp only [AdditivePath.displacement, Combinatorics.Sequence.blockCoordinates]
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    rw [hsum]
    simpa [InClosedInterval, InWindows, history_eq_fromIncrements,
      AdditivePath.fromIncrements] using hk

/-- All strictly positive-time positions through time `n` belong to
`allowed`. -/
def StaysIn {E : Type*} [AddCommMonoid E] (allowed : Set E) (n : ℕ)
    (initial : E) (increment : ℕ → E) : Prop :=
  ∀ k : Fin n, initial + AdditivePath.displacement (k + 1) increment ∈ allowed

/-- For an initial position already in the interval, `StaysIn` is the closed
interval path event that also records time zero. -/
theorem staysIn_Icc_iff_inClosedInterval
    (lower upper : ℝ) (n : ℕ) (initial : ℝ)
    (hinitial : initial ∈ Set.Icc lower upper) (increment : ℕ → ℝ) :
    StaysIn (Set.Icc lower upper) n initial increment ↔
      InClosedInterval lower upper n initial increment := by
  constructor
  · intro h k
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa [history_eq_fromIncrements, AdditivePath.fromIncrements] using hinitial
    · simpa [history_eq_fromIncrements, AdditivePath.fromIncrements, Fin.val_succ] using h j
  · intro h k
    simpa [InClosedInterval, InWindows, history_eq_fromIncrements,
      AdditivePath.fromIncrements, Fin.val_succ] using h k.succ

/-- Staying inside for one more step decomposes into acceptance of the first
position and the same event for the shifted increment path. -/
theorem staysIn_succ_iff {E : Type*} [AddCommMonoid E]
    (allowed : Set E) (n : ℕ) (initial : E) (increment : ℕ → E) :
    StaysIn allowed (n + 1) initial increment ↔
      initial + increment 0 ∈ allowed ∧
        StaysIn allowed n (initial + increment 0)
          (fun k => increment (k + 1)) := by
  constructor
  · intro h
    constructor
    · simpa [StaysIn, AdditivePath.displacement_succ] using h (0 : Fin (n + 1))
    · intro k
      have hk := h k.succ
      rw [Fin.val_succ] at hk
      have hposition :
          initial + AdditivePath.displacement ((k : ℕ) + 1 + 1) increment =
            (initial + increment 0) +
              AdditivePath.displacement (k + 1) (fun j => increment (j + 1)) := by
        rw [show (k : ℕ) + 1 + 1 = 1 + (k + 1) by omega,
          AdditivePath.displacement_add]
        simp [AdditivePath.displacement]
        ac_rfl
      rwa [hposition] at hk
  · rintro ⟨hfirst, htail⟩ k
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa [AdditivePath.displacement_succ] using hfirst
    · have hj := htail j
      rw [Fin.val_succ]
      have hposition :
          initial + AdditivePath.displacement ((j : ℕ) + 1 + 1) increment =
            (initial + increment 0) +
              AdditivePath.displacement (j + 1) (fun k => increment (k + 1)) := by
        rw [show (j : ℕ) + 1 + 1 = 1 + (j + 1) by omega,
          AdditivePath.displacement_add]
        simp [AdditivePath.displacement]
        ac_rfl
      rwa [hposition]

/-- If two initial positions differ by at most `margin`, then survival from
the reference position in the interval shrunk by `margin` implies survival
from the other position in the original interval. -/
theorem StaysIn.mono_Icc_of_abs_sub_le
    {lower upper margin initial reference : ℝ} {n : ℕ}
    {increment : ℕ → ℝ} (hdistance : |initial - reference| ≤ margin)
    (h : StaysIn (Set.Icc (lower + margin) (upper - margin))
      n reference increment) :
    StaysIn (Set.Icc lower upper) n initial increment := by
  intro k
  have hk := h k
  have hdistance' := abs_le.1 hdistance
  constructor <;> nlinarith [hk.1, hk.2]

/-- Moving the initial position by at most `margin` sends an endpoint in a
shrunk interval to an endpoint in the original interval. -/
theorem add_mem_Icc_of_add_mem_shrunk_Icc_of_abs_sub_le
    {lower upper margin initial reference displacement : ℝ}
    (hdistance : |initial - reference| ≤ margin)
    (hendpoint : reference + displacement ∈
      Set.Icc (lower + margin) (upper - margin)) :
    initial + displacement ∈ Set.Icc lower upper := by
  have hdistance' := abs_le.1 hdistance
  constructor <;> nlinarith [hendpoint.1, hendpoint.2]

/-- The path event consisting of survival in an outer interval and return to
an inner interval is monotone under the same translation and shrinkage of
both intervals. -/
theorem StaysIn.and_endpoint_mono_Icc_of_abs_sub_le
    {outerLower outerUpper returnLower returnUpper margin initial reference : ℝ}
    {n : ℕ} {increment : ℕ → ℝ}
    (hdistance : |initial - reference| ≤ margin)
    (h : StaysIn
          (Set.Icc (outerLower + margin) (outerUpper - margin))
          n reference increment ∧
        reference + AdditivePath.displacement n increment ∈
          Set.Icc (returnLower + margin) (returnUpper - margin)) :
    StaysIn (Set.Icc outerLower outerUpper) n initial increment ∧
      initial + AdditivePath.displacement n increment ∈
        Set.Icc returnLower returnUpper :=
  ⟨h.1.mono_Icc_of_abs_sub_le hdistance,
    add_mem_Icc_of_add_mem_shrunk_Icc_of_abs_sub_le hdistance h.2⟩

/-- Staying in a fixed interval through `m + n` is equivalent to staying in
it before the cut and, after restarting from the position at the cut, along
the shifted increment sequence. -/
theorem inClosedInterval_add_iff
    (lower upper : ℝ) (m n : ℕ) (initial : ℝ)
    (increment : ℕ → ℝ) :
    InClosedInterval lower upper (m + n) initial increment ↔
      InClosedInterval lower upper m initial increment ∧
        InClosedInterval lower upper n
          (initial + AdditivePath.displacement m increment)
          (fun k => increment (m + k)) := by
  constructor
  · intro h
    constructor
    · intro k
      simpa [history_eq_fromIncrements, AdditivePath.fromIncrements] using
        h ⟨k, by omega⟩
    · intro k
      rw [history_restart]
      exact h ⟨m + k, by omega⟩
  · rintro ⟨hfirst, hsecond⟩ k
    by_cases hk : (k : ℕ) ≤ m
    · simpa [history_eq_fromIncrements, AdditivePath.fromIncrements] using
        hfirst ⟨k, by omega⟩
    · let j : Fin (n + 1) := ⟨(k : ℕ) - m, by omega⟩
      have hj := hsecond j
      rw [history_restart] at hj
      have hmk : m ≤ (k : ℕ) := by omega
      simpa [j, Nat.add_sub_of_le hmk] using hj

end ProbabilityTheory.RandomWalk
