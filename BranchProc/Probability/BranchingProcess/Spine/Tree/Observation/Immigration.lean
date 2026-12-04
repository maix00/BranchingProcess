/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Combinatorics.BranchingWalk.Step.Basic
public import BranchProc.Combinatorics.UlamHarris.Line.Sum
public import BranchProc.Combinatorics.UlamHarris.Line.RayBoundary
public import BranchProc.Combinatorics.UlamHarris.Line.FirstEntrance
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Path
namespace BranchProc
/-!
# Present-particle payoffs split at first normal ancestry

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine`:

* `tsum_normalEntrance_eq_spineSiblings` identifies a nonnegative first-normal
  root sum with the finite sum over spinal split generations. The summand
  vanishes beyond generation n and its positive support has present ancestors.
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
/-- First normal roots with present ancestors are precisely the present
first departures from the distinguished ray. The countable family sum is
therefore a finite sum over the possible split generations. -/
theorem tsum_normalEntrance_eq_spineSiblings {S T α : Type*}
    (t : List α → Option (S ⊕ T)) (f : ℕ → α)
    (hc : distinguishedNodes t = Set.range (lineagePrefix f))
    (n : ℕ) (g : List α → ℝ≥0∞)
    (hs : ∀ u, g u ≠ 0 → ∀ k, survive t (u.take k))
    (hd : ∀ u, g u ≠ 0 → u.length ≤ n) :
    (∑' u : RootIndexed.Line.firstEntrance
      {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)}, g u.1.2) =
    ∑ k ∈ Finset.range n, ∑' i : α,
      if i ≠ f k then g (lineagePrefix f k ++ [i]) else 0 := by
  let L := RootIndexed.Line.firstEntrance
    {u : Unit × List α | ∃ s, t u.2 = some (Sum.inl s)}
  let K := RootIndexed.Line.rayBoundary (fun _ : Unit => f)
  have hrole (u : List α) (h : survive t u) :
      (∃ s, t u = some (Sum.inl s)) ↔ u ∉ Set.range (lineagePrefix f) := by
    obtain ⟨v,hv⟩ := h
    cases v with
    | inl s =>
      apply iff_of_true ⟨s,hv⟩
      rw [← hc]
      simp [distinguishedNodes,hv]
    | inr a =>
      apply iff_of_false
      · simp [hv]
      · rw [← hc]
        simp [distinguishedNodes,hv]
  have hm (u : List α) (hu : g u ≠ 0) : ((),u) ∈ L ↔ ((),u) ∈ K := by
    dsimp only [L,K]
    rw [RootIndexed.Line.rayBoundary,RootIndexed.Line.mem_firstEntrance_iff,
      RootIndexed.Line.mem_firstEntrance_iff]
    have hself := hs u hu u.length
    rw [List.take_length] at hself
    constructor
    · rintro ⟨h,hb⟩
      exact ⟨(hrole u hself).mp h,fun k hk hbad =>
        hb k hk ((hrole (u.take k) (hs u hu k)).mpr hbad)⟩
    · rintro ⟨h,hb⟩
      exact ⟨(hrole u hself).mpr h,fun k hk hbad =>
        hb k hk ((hrole (u.take k) (hs u hu k)).mp hbad)⟩
  have he : (∑' u : L, g u.1.2) =
      ∑' u : List α, if ((),u) ∈ K then g u else 0 := by
    rw [tsum_subtype L (fun u : Unit × List α => g u.2)]
    change (∑' u : Unit × List α, if u ∈ L then g u.2 else 0) = _
    rw [tsum_prod (f := fun r u => if (r,u) ∈ L then g u else 0)]
    simp only [tsum_fintype,Finset.univ_unique,Finset.sum_singleton]
    apply tsum_congr
    intro u
    by_cases hu : g u = 0
    · simp [hu]
    · rw [hm u hu]
  change (∑' u : L, g u.1.2) = _
  rw [he,← List.equivSigmaTuple.symm.tsum_eq]
  change (∑' p : Σ k, Fin k → α, if ((),List.ofFn p.2) ∈ K then g (List.ofFn p.2) else 0) = _
  rw [tsum_sigma']
  have hz : (∑' z : Fin 0 → α, if ((),List.ofFn z) ∈ K then g (List.ofFn z) else 0) = 0 := by
    apply tsum_eq_zero_iff.mpr
    intro z
    have hnil : ((),List.ofFn z) ∉ K := by
      rw [RootIndexed.Line.mem_rayBoundary_iff]
      rintro ⟨k,i,_,he⟩
      have hh := congrArg List.length he
      simp only [List.length_ofFn,List.length_append,length_lineagePrefix,
        List.length_singleton] at hh
      omega
    exact ite_eq_right hnil
  rw [tsum_eq_zero_add' CompleteLattice.summable,hz,zero_add]
  have hgk (k : ℕ) : (∑' z : Fin (k+1) → α,
      if ((),List.ofFn z) ∈ K then g (List.ofFn z) else 0) =
      ∑' i : α, if i ≠ f k then g (lineagePrefix f k ++ [i]) else 0 := by
    have h := RootIndexed.Line.tsum_generation_rayBoundary (fun _ : Unit => f) () k
      (fun z => g (List.ofFn z))
    simpa only [K,List.ofFn_succ',Fin.snoc_castSucc,Fin.snoc_last,
      List.concat_eq_append,← lineagePrefix_eq_ofFn] using h
  simp_rw [hgk]
  apply tsum_eq_sum
  intro k hk
  apply tsum_eq_zero_iff.mpr
  intro i
  have hlen : n < (lineagePrefix f k ++ [i]).length := by
    simp only [List.length_append,length_lineagePrefix,List.length_singleton]
    have : n ≤ k := by simpa using hk
    omega
  have hg : g (lineagePrefix f k ++ [i]) = 0 := by
    by_contra h
    exact (not_le_of_gt hlen) (hd _ h)
  simp [hg]

end ProbabilityTheory.BranchingProcess.Spine
end
