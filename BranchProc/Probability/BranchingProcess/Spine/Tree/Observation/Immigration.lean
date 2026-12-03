/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Combinatorics.BranchingWalk.Step.Basic
public import BranchProc.Combinatorics.UlamHarris.Line.Sum
public import BranchProc.Combinatorics.UlamHarris.Line.FirstEntrance
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Path
namespace BranchProc
/-!
# Present-particle payoffs split at first normal ancestry

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine`:

* `tsum_present_eq_normalSubtrees_add_spine` splits an arbitrary nonnegative
  generation-n payoff, zero on absent particles, into its spinal endpoint term
  and the full descendant sums rooted at first normal births.

The normal line is the existing first-entrance line. Only the deterministic
identification of distinguished nodes with the specified ray is used. No
reproductive moment, finite family, normalization, tree-law assumption, or
additional ancestral-presence premise is imposed. General line sum reindexing
provides the count partition; no new branching or family interface is defined.

This is the actual node-count decomposition in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.4, p.11, with Γ(u) the descendant payoff sum. Integrating the
subtree terms and estimating the second moment remain separate steps.
-/
@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine
open _root_.BranchProc.Combinatorics.UlamHarris
open _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal _root_.Classical
set_option backward.isDefEq.respectTransparency false

theorem tsum_present_eq_normalSubtrees_add_spine {S T α : Type*}
    (t : List α → Option (S ⊕ T)) (f : ℕ → α)
    (hcarrier : distinguishedNodes t = Set.range (lineagePrefix f))
    (n : ℕ) (g : List α → ℝ≥0∞)
    (hsupport : ∀ u, g u ≠ 0 → survive t u)
    (hgen : ∀ u, g u ≠ 0 → u.length = n) :
    (∑' u, g u) = g (lineagePrefix f n) +
      ∑' u : RootIndexed.Line.firstEntrance
        {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)},
        ∑' v : List α, g (u.1.2 ++ v) := by
  let C := RootIndexed.Line.firstEntrance
    {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)}
  have hC := RootIndexed.Line.isLine_firstEntrance
    {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)}
  have he := hC.tsum_eq_descendants_add_avoiding (fun w => g w.2)
  change (∑' w : Unit × List α, g w.2) = _ at he
  rw [tsum_prod (f := fun (_ : Unit) (u : List α) => g u)] at he
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at he
  have hav : (∑' w : Unit × List α,
      if w ∉ RootIndexed.Line.descendantClosure C then g w.2 else 0) =
      g (lineagePrefix f n) := by
    rw [tsum_prod (f := fun (r : Unit) (u : List α) =>
      if (r,u) ∉ RootIndexed.Line.descendantClosure C then g u else 0)]
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    rw [tsum_eq_single (lineagePrefix f n)]
    · apply ite_eq_left
      dsimp only [C]
      rw [RootIndexed.Line.descendantClosure_firstEntrance]
      rintro ⟨v, ⟨s, hs⟩, _, hp⟩
      have hle : v.2.length ≤ n := by simpa using hp.length_le
      have hv : v.2 = lineagePrefix f v.2.length := by
        have ht : (lineagePrefix f n).take v.2.length = lineagePrefix f v.2.length := by
          simpa only [length_lineagePrefix] using
            (List.prefix_iff_eq_take.mp (lineagePrefix_prefix f hle)).symm
        exact (List.prefix_iff_eq_take.mp hp).trans ht
      have hi : v.2 ∈ distinguishedNodes t := by rw [hcarrier]; exact ⟨_,hv.symm⟩
      simp [distinguishedNodes,hs] at hi
    · intro u hu
      by_cases hg : g u = 0
      · simp [hg]
      apply ite_eq_right
      intro hnot
      obtain ⟨a,ha⟩ := hsupport u hg
      cases a with
      | inl s =>
        apply hnot
        dsimp only [C]
        rw [RootIndexed.Line.descendantClosure_firstEntrance]
        exact ⟨((),u),⟨s,ha⟩,rfl,List.prefix_refl _⟩
      | inr v =>
        have hi : u ∈ distinguishedNodes t := by simp [distinguishedNodes,ha]
        rw [hcarrier] at hi
        obtain ⟨k,hk⟩ := hi
        have hkn : k = n := by
          have hh := congrArg List.length hk
          simpa only [length_lineagePrefix,hgen u hg] using hh
        exact hu (hkn ▸ hk.symm)
  rw [hav] at he
  exact he.trans (add_comm _ _)
end ProbabilityTheory.BranchingProcess.Spine
end
