/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Combinatorics.UlamHarris.Line.Order
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
namespace BranchProc
/-!
# Nonnegative node sums partitioned at a line

## Public declarations

In `Combinatorics.UlamHarris.RootIndexed`:

* `IsLine.tsum_descendants` regroups any nonnegative node payoff over its
  unique line ancestor and suffix, when the line covers the payoff's support.
* `IsLine.tsum_eq_descendants_add_avoiding` retains the unexited contribution
  when the line does not cover the support.

These are deterministic counting identities, allowing arbitrary roots and
child sets and infinite total counts. They use the existing line and native
infinite-sum reindexing; they do not posit a probability law or coverage of
infinite rays. The latter is the count decomposition used in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.4, p.11, before conditional subtree integration.
-/
@[expose] public section
namespace Combinatorics.UlamHarris.RootIndexed
open scoped _root_.ENNReal _root_.Classical
theorem IsLine.tsum_descendants {Root α : Type*} {C : Set (TreeNode Root α)}
    (hC : IsLine C) (f : TreeNode Root α → ℝ≥0∞)
    (hcover : ∀ w, f w ≠ 0 → ∃ u ∈ C, IsAncestor u w) :
    (∑' w, f w) = ∑' u : C, ∑' v : List α, f (u.1.1, u.1.2 ++ v) := by
  let append (p : C × List α) := (p.1.1.1, p.1.1.2 ++ p.2)
  have hinj : Function.Injective append := hC.appendAddresses_injective
  have hs : Function.support f ⊆ Set.range append := by
    intro w hw
    obtain ⟨u, hu, hr, v, hv⟩ := hcover w hw
    refine ⟨(⟨u,hu⟩, v), ?_⟩
    exact Prod.ext hr hv
  rw [← hinj.tsum_eq hs]
  exact tsum_prod (f := fun (u : C) (v : List α) => f (u.1.1, u.1.2 ++ v))

/-- A possibly nonexhaustive line partitions a nonnegative population payoff
into descendant subtrees and the nodes that have not crossed the line. -/
theorem IsLine.tsum_eq_descendants_add_avoiding {Root α : Type*}
    {C : Set (TreeNode Root α)} (hC : IsLine C) (f : TreeNode Root α → ℝ≥0∞) :
    (∑' w, f w) = (∑' u : C, ∑' v : List α, f (u.1.1, u.1.2 ++ v)) +
      ∑' w, if w ∉ Line.descendantClosure C then f w else 0 := by
  let g := fun w => if w ∈ Line.descendantClosure C then f w else 0
  have hg := hC.tsum_descendants g (fun w hw => by
    have hm : w ∈ Line.descendantClosure C := by
      by_contra h
      exact hw (by simp [g,h])
    exact hm)
  have he (u : C) (v : List α) : g (u.1.1,u.1.2 ++ v) = f (u.1.1,u.1.2 ++ v) := by
    exact ite_eq_left ⟨u.1,u.2,rfl,List.prefix_append _ _⟩
  simp_rw [he] at hg
  rw [← hg, ← tsum_add]
  apply tsum_congr
  intro w
  by_cases hw : w ∈ Line.descendantClosure C <;> simp [g,hw]
end Combinatorics.UlamHarris.RootIndexed
end
