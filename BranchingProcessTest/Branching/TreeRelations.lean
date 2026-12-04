module

public import BranchProc.Combinatorics.UlamHarris.Line.Sum
public import BranchProc.Combinatorics.UlamHarris.Line.RayBoundary

public import BranchProc.Combinatorics.UlamHarris.Relation
public import BranchProc.Combinatorics.UlamHarris.Tree.Graph.IsTree

open BranchProc

@[expose] public section

/-!
# Address-level tree relation regression checks

These examples record the parent-to-child direction and the graph projection
contract independently of any historical relation name.
-/

open _root_.BranchProc.Combinatorics.UlamHarris

example {α : Type*} (parent : TreeNode α) (i : α) :
    TreeNode.IsChild parent (parent ++ [i]) :=
  ⟨i, rfl⟩

example {α : Type*} (address : TreeNode α) :
    ¬ TreeNode.IsChild address address :=
  TreeNode.IsChild.irrefl address

example {α : Type*} {parent₁ parent₂ child : TreeNode α}
    (h₁ : TreeNode.IsChild parent₁ child)
    (h₂ : TreeNode.IsChild parent₂ child) : parent₁ = parent₂ :=
  TreeNode.IsChild.parent_unique h₁ h₂

example {α : Type*} [LT α] (T : BranchProc.Combinatorics.UlamHarris.Tree α) (a b : ↥T.carrier) :
    (Tree.childDigraph T).Adj a b ↔ TreeNode.IsChild a.1 b.1 :=
  Tree.childDigraph_adj_iff

-- A nonexhaustive line retains the unexited payoff. Arbitrary index sets
-- and infinite total mass are allowed; there is no probability premise.
open scoped _root_.ENNReal _root_.Classical
example {Root α : Type*} {C : Set (RootIndexed.TreeNode Root α)}
    (hC : RootIndexed.IsLine C) (f : RootIndexed.TreeNode Root α → ℝ≥0∞) :
    (∑' w, f w) = (∑' u : C, ∑' v : List α, f (u.1.1,u.1.2 ++ v)) +
      ∑' w, if w ∉ RootIndexed.Line.descendantClosure C then f w else 0 :=
  hC.tsum_eq_descendants_add_avoiding f

#print axioms BranchProc.Combinatorics.UlamHarris.RootIndexed.IsLine.tsum_descendants
#print axioms BranchProc.Combinatorics.UlamHarris.RootIndexed.IsLine.tsum_eq_descendants_add_avoiding

-- There are no sibling generations at depth zero. The finite MRCA split
-- must retain exactly the root payoff, without adding an extra generation.
example {α : Type*} (f : ℕ → α) (g : List α → ℝ≥0∞)
    (hg : ∀ u, g u ≠ 0 → u.length = 0) : (∑' u, g u) = g [] := by
  simpa only [Finset.range_zero,Finset.sum_empty,add_zero,lineagePrefix_zero] using
    tsum_generation_eq_ray_add_siblings f 0 g hg

#print axioms BranchProc.Combinatorics.UlamHarris.tsum_generation_eq_ray_add_siblings
