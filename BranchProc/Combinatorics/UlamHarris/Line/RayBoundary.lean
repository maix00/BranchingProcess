/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Combinatorics.UlamHarris.Line.FirstEntrance
public import BranchProc.Combinatorics.UlamHarris.Ray
public import BranchProc.Combinatorics.UlamHarris.Line.Sum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace BranchProc

/-!
# The first-exit boundary of a family of rays

## Public declarations

* `BranchProc.Combinatorics.UlamHarris.tsum_generation_eq_ray_add_siblings`
  groups any nonnegative generation-n payoff as its ray endpoint plus the
  finite sum over k<n of all sibling descendant contributions. No countability,
  finite total mass, or finite family is assumed.


In `Combinatorics.UlamHarris.RootIndexed.Line`:

* `rayBoundary f` is the existing first-entrance line of addresses outside
  the specified ray at each root.
* `isLine_rayBoundary` proves that this boundary is a line.
* `mem_rayBoundary_iff` identifies its nodes as
  `lineagePrefix (f r) k ++ [i]`, where `i ≠ f r k`.
* `descendantClosure_rayBoundary` identifies all descendants of the boundary
  with exactly the addresses outside the rays.
* `tsum_generation_rayBoundary` regroups arbitrary nonnegative generation
  weights over the unchosen child slots of the preceding ray node.

These are the sibling roots in the immigration decomposition of Russell Lyons,
*A Simple Path to Biggins' Martingale Convergence for Branching Random Walk*
(1997), proof of (iv) ⇒ (iii), p. 5 of the corrected author version of
20 April 2012, https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. The definition
uses the existing first-entrance construction, with arbitrary root/child sets
and no tree, weight, probability, finite branching or coverage assumption.
-/

@[expose] public section
open scoped _root_.ENNReal
namespace Combinatorics.UlamHarris.RootIndexed.Line
open _root_.Classical
variable {Root α : Type*}

/-- First exit from the specified ray at each root. -/
def rayBoundary (f : Root → ℕ → α) : Set (TreeNode Root α) :=
  firstEntrance {u | u.2 ∉ Set.range (lineagePrefix (f u.1))}

theorem isLine_rayBoundary (f : Root → ℕ → α) : IsLine (rayBoundary f) :=
  isLine_firstEntrance _

/-- The first exit is exactly one unchosen child of one ray vertex. -/
theorem mem_rayBoundary_iff (f : Root → ℕ → α) (r : Root) (u : List α) :
    (r,u) ∈ rayBoundary f ↔
      ∃ k i, i ≠ f r k ∧ u = lineagePrefix (f r) k ++ [i] := by
  classical
  rw [rayBoundary, mem_firstEntrance_iff]
  constructor
  · rintro ⟨hu,hbefore⟩
    have hne : u ≠ [] := by
      intro he
      subst u
      exact hu ⟨0,rfl⟩
    have hk : u.dropLast.length < u.length := by
      simp only [List.length_dropLast]
      have hp := List.length_pos_iff.mpr hne
      omega
    have hp : u.dropLast ∈ Set.range (lineagePrefix (f r)) := by
      have hi := hbefore u.dropLast.length hk
      have htake : u.take u.dropLast.length = u.dropLast := by
        rw [List.length_dropLast, ← List.dropLast_eq_take]
      simpa only [Set.mem_ofPred_eq, not_not, htake] using hi
    obtain ⟨k,hk⟩ := hp
    have he := List.dropLast_append_getLast hne
    rw [← hk] at he
    refine ⟨k,u.getLast hne,?_,he.symm⟩
    intro hi
    rw [hi, ← lineagePrefix_succ] at he
    exact hu ⟨k+1,he⟩
  · rintro ⟨k,i,hi,rfl⟩
    constructor
    · rintro ⟨j,hj⟩
      have hjk : j = k+1 := by
        have hlen := congrArg List.length hj
        simp only [length_lineagePrefix,List.length_append,List.length_singleton] at hlen
        exact hlen
      subst j
      rw [lineagePrefix_succ] at hj
      have he : f r k = i := by simpa using hj
      exact hi he.symm
    · intro m hm
      have hmk : m ≤ k := by
        have hm' : m < k+1 := by simpa using hm
        omega
      have ht : (lineagePrefix (f r) k).take m = lineagePrefix (f r) m := by
        simpa only [length_lineagePrefix] using
          (List.prefix_iff_eq_take.mp (lineagePrefix_prefix (f r) hmk)).symm
      have ha := List.take_append_of_le_length
        (show m ≤ (lineagePrefix (f r) k).length by simpa using hmk)
        (l₂ := [i])
      change ¬ (lineagePrefix (f r) k ++ [i]).take m ∉ Set.range (lineagePrefix (f r))
      rw [ha,ht]
      exact not_not.mpr ⟨m,rfl⟩


/-- Every address off its ray has crossed the first-exit boundary, and a ray
address has not. This does not require a realized or exhaustive tree. -/
theorem descendantClosure_rayBoundary (f : Root → ℕ → α) :
    descendantClosure (rayBoundary f) =
      {u : TreeNode Root α | u.2 ∉ Set.range (lineagePrefix (f u.1))} := by
  rw [rayBoundary,descendantClosure_firstEntrance]
  ext u
  constructor
  · rintro ⟨v,hv,hr,hp⟩ ⟨k,hk⟩
    have hle : v.2.length ≤ k := by
      have hi := hp.length_le
      simpa only [← hk,length_lineagePrefix] using hi
    have ht : (lineagePrefix (f u.1) k).take v.2.length =
        lineagePrefix (f u.1) v.2.length := by
      simpa only [length_lineagePrefix] using
        (List.prefix_iff_eq_take.mp (lineagePrefix_prefix (f u.1) hle)).symm
    have he : v.2 = lineagePrefix (f u.1) v.2.length := by
      exact (List.prefix_iff_eq_take.mp hp).trans
        ((congrArg (fun l : List α => l.take v.2.length) hk).symm.trans ht)
    exact hv ⟨v.2.length, by simpa only [hr] using he.symm⟩
  · intro hu
    exact ⟨u,hu,IsAncestor.refl u⟩

/-- The generation boundary sum is precisely the sum over siblings of the
chosen ray child. Arbitrary nonnegative weights and infinite sums are allowed. -/
theorem tsum_generation_rayBoundary (f : Root → ℕ → α) (r : Root) (n : ℕ)
    (w : (Fin (n+1) → α) → ℝ≥0∞) :
    (∑' z, if (r,List.ofFn z) ∈ rayBoundary f then w z else 0) =
      ∑' i, if i ≠ f r n then w (Fin.snoc (fun j : Fin n => f r j) i) else 0 := by
  classical
  let F := fun z : Fin (n+1) → α =>
    if (r,List.ofFn z) ∈ rayBoundary f then w z else 0
  have hsnoc (i : α) : List.ofFn (Fin.snoc (fun j : Fin n => f r j) i) =
      lineagePrefix (f r) n ++ [i] := by
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append,
      ← lineagePrefix_eq_ofFn]
  have hs : Function.support F ⊆ Set.range (Fin.snoc (fun j : Fin n => f r j)) := by
    intro z hz
    have hmem : (r,List.ofFn z) ∈ rayBoundary f := by
      by_contra h
      exact hz (ite_eq_right h)
    obtain ⟨k,i,hi,he⟩ := (mem_rayBoundary_iff f r _).mp hmem
    have hk : k = n := by
      have hlen := congrArg List.length he
      simp only [List.length_ofFn,List.length_append,length_lineagePrefix,
        List.length_singleton] at hlen
      omega
    subst k
    exact ⟨i, List.ofFn_injective (by rw [hsnoc]; exact he.symm)⟩
  rw [← (Fin.snoc_right_injective (fun j : Fin n => f r j)).tsum_eq hs]
  apply tsum_congr
  intro i
  have hm : (r,List.ofFn (Fin.snoc (fun j : Fin n => f r j) i)) ∈ rayBoundary f ↔
      i ≠ f r n := by
    rw [hsnoc,mem_rayBoundary_iff]
    constructor
    · rintro ⟨k,j,hj,he⟩
      have hk : k = n := by
        have hlen := congrArg List.length he
        simp only [List.length_append,length_lineagePrefix,List.length_singleton] at hlen
        omega
      subst k
      have hij : i = j := by simpa using he
      exact hij ▸ hj
    · intro hi
      exact ⟨n,i,hi,rfl⟩
  simp only [hm]

end Combinatorics.UlamHarris.RootIndexed.Line

namespace Combinatorics.UlamHarris
open scoped _root_.ENNReal _root_.Classical
/-- Group a nonnegative generation-n payoff by its first departure from a ray.
The departure at k chooses a sibling of f(k), followed by an arbitrary suffix.
Only support in generation n is needed. This is the deterministic MRCA sum in
B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.4, p.11. -/
theorem tsum_generation_eq_ray_add_siblings {α : Type*} (f : ℕ → α) (n : ℕ) (g : List α → ℝ≥0∞)
    (hg : ∀ u, g u ≠ 0 → u.length = n) :
    (∑' u, g u) = g (lineagePrefix f n) +
      ∑ k ∈ Finset.range n, ∑' i : α, if i ≠ f k then
        ∑' v : List α, g ((lineagePrefix f k ++ [i]) ++ v) else 0 := by
  let C := RootIndexed.Line.rayBoundary (fun _ : Unit => f)
  have h := (RootIndexed.Line.isLine_rayBoundary (fun _ : Unit => f)).tsum_eq_descendants_add_avoiding
    (fun w => g w.2)
  change (∑' w : Unit × List α, g w.2) = _ at h
  rw [tsum_prod (f := fun (_ : Unit) (u : List α) => g u)] at h
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h
  have hav : (∑' w : Unit × List α,
      if w ∉ RootIndexed.Line.descendantClosure C then g w.2 else 0) =
      g (lineagePrefix f n) := by
    simp only [C, RootIndexed.Line.descendantClosure_rayBoundary, Set.mem_ofPred_eq,
      not_not]
    rw [tsum_prod (f := fun (_ : Unit) (u : List α) =>
      if u ∈ Set.range (lineagePrefix f) then g u else 0)]
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    rw [tsum_eq_single (lineagePrefix f n)]
    · exact ite_eq_left ⟨n,rfl⟩
    · intro u hne
      by_cases hz : g u = 0
      · simp [hz]
      apply ite_eq_right
      rintro ⟨k,rfl⟩
      have hk := hg _ hz
      simp only [length_lineagePrefix] at hk
      exact hne (hk ▸ rfl)
  rw [hav] at h
  rw [h, add_comm]
  congr 1
  change (∑' u : C, (fun w : Unit × List α => ∑' v : List α, g (w.2 ++ v)) u) = _
  rw [tsum_subtype C (fun w : Unit × List α => ∑' v : List α, g (w.2 ++ v))]
  rw [tsum_prod (f := fun (_ : Unit) (u : List α) => C.indicator
    (fun w : Unit × List α => ∑' v : List α, g (w.2 ++ v)) ((),u))]
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  rw [← List.equivSigmaTuple.symm.tsum_eq]
  change (∑' p : Σ k, Fin k → α,
    if ((),List.ofFn p.2) ∈ C then ∑' v, g (List.ofFn p.2 ++ v) else 0) = _
  rw [tsum_sigma', tsum_eq_sum (s := Finset.range (n+1))]
  · rw [Finset.sum_range_succ']
    have hz : (∑' z : Fin 0 → α, if ((),List.ofFn z) ∈ C then
        ∑' v, g (List.ofFn z ++ v) else 0) = 0 := by
      simp [C,RootIndexed.Line.mem_rayBoundary_iff]
    rw [hz,add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    change (∑' z : Fin (k+1) → α, if ((),List.ofFn z) ∈
      RootIndexed.Line.rayBoundary (fun _ : Unit => f) then ∑' v, g (List.ofFn z ++ v) else 0) = _
    rw [RootIndexed.Line.tsum_generation_rayBoundary]
    apply tsum_congr
    intro i
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append,
      ← lineagePrefix_eq_ofFn]
  · intro k hk
    apply _root_.tsum_eq_zero_iff.mpr
    intro z
    split_ifs
    · apply _root_.tsum_eq_zero_iff.mpr
      intro v
      by_contra hz
      have hh := hg _ hz
      have hkn : n < k := by
        have hh : ¬ k < n + 1 := by simpa only [Finset.mem_range] using hk
        omega
      simp only [List.length_append,List.length_ofFn] at hh
      omega
    · rfl
end Combinatorics.UlamHarris
