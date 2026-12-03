/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Order.RightContinuous
import Mathlib.Topology.Order.Lattice

namespace BranchProc

/-!
# Ordered dense observations of right-continuous paths

## Public declarations

- `BranchProc.IsRightContinuous.exists_monotone_dense_approximation`: a finite monotone family of
  observation times admits simultaneous approximations from any dense set
  containing the terminal time, preserving time order and converging both in
  time and in path value.

For `tᵢ≤tⱼ` when `i≤j`, there are `uₙᵢ∈D` with
`uₙᵢ≥tᵢ`, `uₙᵢ≤uₙⱼ`, `uₙᵢ→tᵢ` and `f(uₙᵢ)→f(tᵢ)`.
Equal observation times and a jump at the terminal endpoint are allowed.
Finite running
suprema of coordinate approximations preserve their order without requiring
uniform continuity or continuity across jumps.
-/

@[expose] public section

open _root_.Filter _root_.Set
open scoped _root_.Topology

namespace IsRightContinuous
open _root_.IsRightContinuous

/-- Simultaneous dense observation approximations preserve finite time order,
including coincidences and the terminal time. -/
theorem exists_monotone_dense_approximation
    {T E I : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
    [DenselyOrdered T] [FirstCountableTopology T] [OrderTop T]
    [Fintype I] [LinearOrder I] [TopologicalSpace E]
    {D : Set T} (hD : Dense D) (htop : ⊤ ∈ D)
    {path : T → E} (hpath : IsRightContinuous path) (t : I → T) (ht : Monotone t) :
    ∃ u : ℕ → I → T, (∀ n, Monotone (u n)) ∧
      (∀ n i, u n i ∈ D) ∧ (∀ n i, t i ≤ u n i) ∧
      (∀ i, Tendsto (fun n => u n i) atTop (𝓝 (t i))) ∧
      (∀ i, Tendsto (fun n => path (u n i)) atTop (𝓝 (path (t i)))) := by
  classical
  have hv (i : I) : ∃ v : ℕ → T, (∀ n, v n ∈ D) ∧
      (∀ n, t i ≤ v n) ∧ Tendsto v atTop (𝓝 (t i)) := by
    by_cases hi : t i = ⊤
    · exact ⟨fun _ => ⊤, fun _ => htop, fun _ => le_top, by simp [hi]⟩
    · obtain ⟨v, _, hvD, hvt⟩ := hD.exists_seq_strictAnti_tendsto_of_lt
        (lt_of_le_of_ne le_top hi)
      exact ⟨v, fun n => (hvD n).2, fun n => (hvD n).1.1.le, hvt⟩
  choose v hvD hvt hconv using hv
  let s (i : I) : Finset I := Finset.univ.filter (fun j => j ≤ i)
  have hs (i : I) : (s i).Nonempty := ⟨i, by simp [s]⟩
  let u (n : ℕ) (i : I) := (s i).sup' (hs i) (fun j => v j n)
  have humono (n : ℕ) : Monotone (u n) := by
    intro i j hij
    apply Finset.sup'_le
    intro k hk
    dsimp only [u]
    exact Finset.le_sup' (s := s j) (fun k => v k n) (by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans hij)
  have huD (n : ℕ) (i : I) : u n i ∈ D := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (hs i) (fun j => v j n)
    dsimp [u]
    rw [hj]
    exact hvD j n
  have hule (n : ℕ) (i : I) : t i ≤ u n i := by
    exact (hvt i n).trans (Finset.le_sup' (fun j => v j n) (by simp [s]))
  have hlim (i : I) : Tendsto (fun n => u n i) atTop (𝓝 (t i)) := by
    have hsup : (s i).sup' (hs i) t = t i := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro j hj
        exact ht (by simpa [s] using hj)
      · exact Finset.le_sup' t (by simp [s])
    simpa only [u, hsup] using
      Tendsto.finset_sup'_nhds_apply (hs i) (fun j _ => hconv j)
  refine ⟨u, humono, huD, hule, hlim, ?_⟩
  intro i
  apply (continuousWithinAt_Ioi_iff_Ici.1 (hpath (t i))).tendsto.comp
  rw [tendsto_nhdsWithin_iff]
  exact ⟨hlim i, Eventually.of_forall fun n => hule n i⟩

end IsRightContinuous

end
