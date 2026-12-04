/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight.Concatenation
import BranchProc.Combinatorics.UlamHarris.Line.Sum
import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Mass

namespace BranchProc
/-!
# Finite-depth cut algebra for optional-line mass

## Internal proof declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine`:

* `totalWeight_eq_lineContinuations_add_unexited` partitions the original
  generation density into continuations from cut vertices above that generation
  and its unexited remainder.
* `mass_truncate_eq_lowMass_add_unexited` expresses the existing truncated cut
  mass using the same list-indexed boundary sum and remainder.

These assemble the specific `addressWeight`, `totalWeight`, `unexitedMass` and
`Line.truncate` observations for `StoppingLine.FiniteGeneration`; they introduce
no public mass object. The multiplicative identity comes from the reusable
`Weight.Concatenation` owner. This is the deterministic decomposition in
Biggins–Kyprianou, *Measure change in multitype branching* (2004), Lemma 14.2,
p. 578, DOI 10.1239/aap/1086957585.
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Preorder
open scoped _root_.ENNReal
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
open _root_.ProbabilityTheory
open _root_.Classical
variable {S α : Type*}
private lemma weight_ofFn (B : LocalBias S α) (t : List α → Option S)
    (n : ℕ) (z : Fin n → α) :
    addressWeight B (List.ofFn z).length (List.ofFn z).get
      (State.treeHistory (List.ofFn z).length t) =
      addressWeight B n z (State.treeHistory n t) := by
  let weight (p : Σ n : ℕ, Fin n → α) :=
    addressWeight B p.1 p.2 (State.treeHistory p.1 t)
  change weight (List.equivSigmaTuple (List.ofFn z)) = weight ⟨n, z⟩
  exact congrArg weight ((List.equivSigmaTuple (α := α)).apply_symm_apply ⟨n, z⟩)

private lemma generation_sum (B : LocalBias S α) (n : ℕ) (t : List α → Option S) :
    totalWeight B n (State.treeHistory n t) =
    ∑' u : List α, if u.length = n then
      addressWeight B u.length u.get (State.treeHistory u.length t) else 0 := by
  let f (p : Σ k : ℕ, Fin k → α) : ℝ≥0∞ :=
    if p.1 = n then addressWeight B p.1 p.2 (State.treeHistory p.1 t) else 0
  have he := (List.equivSigmaTuple (α := α)).tsum_eq f
  have hs := tsum_sigma' f
  have hterm (u : List α) : f (List.equivSigmaTuple u) =
      if u.length = n then addressWeight B u.length u.get (State.treeHistory u.length t) else 0 := rfl
  rw [← tsum_congr hterm, he, hs]
  simp only [f]
  rw [tsum_eq_single n]
  · simp only [↓reduceIte, totalWeight]
  · intro k hk
    simp only [hk, ite_false, tsum_zero]

private lemma subtree_sum (B : LocalBias S α) (n : ℕ) (t : List α → Option S)
    (u : List α) (hu : u.length ≤ n) :
    (∑' v : List α, if (u ++ v).length = n then
      addressWeight B (u ++ v).length (u ++ v).get (State.treeHistory (u ++ v).length t) else 0) =
    addressWeight B u.length u.get (State.treeHistory u.length t) *
      totalWeight B (n-u.length) (State.treeHistory (n-u.length) (fun v => t (u ++ v))) := by
  rw [generation_sum, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro v
  have he : (u ++ v).length = n ↔ v.length = n-u.length := by
    simp only [List.length_append]
    omega
  by_cases hv : v.length = n-u.length
  · simp only [he, hv, ↓reduceIte]
    exact addressWeight_tree_append B t u v
  · simp only [he, hv, ite_false, mul_zero]

private lemma total_cut (B : LocalBias S α) (n : ℕ) (t : List α → Option S)
    (C : Set (Unit × List α)) (hC : RootIndexed.IsLine C)
    (hdepth : ∀ u ∈ C, u.2.length ≤ n)
    (hcover : ∀ w : List α, w.length = n → ∃ u ∈ C, u.2 <+: w) :
    totalWeight B n (State.treeHistory n t) =
      ∑' u : C, addressWeight B u.1.2.length u.1.2.get (State.treeHistory u.1.2.length t) *
        totalWeight B (n-u.1.2.length)
          (State.treeHistory (n-u.1.2.length) (fun v => t (u.1.2 ++ v))) := by
  let f (w : List α) : ℝ≥0∞ := if w.length = n then
    addressWeight B w.length w.get (State.treeHistory w.length t) else 0
  have hcover' (w : Unit × List α) (hw : f w.2 ≠ 0) :
      ∃ u ∈ C, RootIndexed.IsAncestor u w := by
    have hn : w.2.length = n := by
      by_contra hne
      exact hw (by simp [f,hne])
    obtain ⟨u, hu, hp⟩ := hcover w.2 hn
    exact ⟨u,hu,Subsingleton.elim _ _,hp⟩
  have ht := hC.tsum_descendants (fun w : Unit × List α => f w.2) hcover'
  change (∑' w : Unit × List α, f w.2) = _ at ht
  rw [tsum_prod (f := fun (_ : Unit) (w : List α) => f w)] at ht
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at ht
  rw [generation_sum]
  change (∑' w, f w) = _
  rw [ht]
  apply tsum_congr
  intro u
  exact subtree_sum B n t u.1.2 (hdepth u.1 u.2)

private lemma sum_at_length (n : ℕ) (f : List α → ℝ≥0∞) :
    (∑' u : List α, if u.length = n then f u else 0) = ∑' z : Fin n → α, f (List.ofFn z) := by
  let g (p : Σ k : ℕ, Fin k → α) : ℝ≥0∞ := if p.1 = n then f (List.ofFn p.2) else 0
  have he := (List.equivSigmaTuple (α := α)).tsum_eq g
  have hs := tsum_sigma' g
  have ht (u : List α) : g (List.equivSigmaTuple u) = if u.length = n then f u else 0 := by
    simp only [g, List.equivSigmaTuple, Equiv.coe_fn_mk, List.ofFn_get]
  rw [← tsum_congr ht, he, hs]
  simp only [g]
  rw [tsum_eq_single n]
  · simp only [↓reduceIte]
  · intro k hk
    simp only [hk, ite_false, tsum_zero]

private lemma sum_cut (C : Set (Unit × List α)) (f : List α → ℝ≥0∞) :
    (∑' u : C, f u.1.2) = ∑' u : List α, if ((), u) ∈ C then f u else 0 := by
  let proj (u : C) := u.1.2
  have hinj : Function.Injective proj := by
    intro u v huv
    apply Subtype.ext
    exact Prod.ext (Subsingleton.elim _ _) huv
  have hs : Function.support (fun u => if ((), u) ∈ C then f u else 0) ⊆ Set.range proj := by
    intro u hu
    have hm : ((), u) ∈ C := by
      by_contra hn
      exact hu (by simp [hn])
    exact ⟨⟨((), u), hm⟩, rfl⟩
  have hi := hinj.tsum_eq hs
  refine (tsum_congr (fun u : C => ?_)).trans hi
  dsimp only [proj]
  have hu : ((), u.1.2) ∈ C := by
    have he : ((), u.1.2) = u.1 := Prod.ext (Subsingleton.elim _ _) rfl
    exact he.symm ▸ u.2
  simp only [hu, ↓reduceIte]

private lemma truncate_membership (L : Set (Unit × List α)) (hL : RootIndexed.IsLine L)
    (n : ℕ) (u : List α) :
    ((), u) ∈ RootIndexed.Line.truncate L n ↔
      (((), u) ∈ L ∧ u.length < n) ∨
      (u.length = n ∧ ∀ k < n, ((), u.take k) ∉ L) := by
  by_cases hlt : u.length < n
  · rw [RootIndexed.Line.mem_truncate_iff_of_lt hL hlt]
    simp only [hlt, and_true, Nat.ne_of_lt hlt, false_and, or_false]
  by_cases he : u.length = n
  · rw [RootIndexed.Line.truncate, RootIndexed.Line.mem_firstEntrance_iff]
    simp only [Set.mem_union, Set.mem_ofPred_eq, he, or_true, true_and,
      and_false, false_or, not_or, lt_self_iff_false]
    constructor
    · intro h k hk
      exact (h k hk).1
    · intro h k hk
      refine ⟨h k hk, ?_⟩
      simp only [List.length_take, he, Nat.min_eq_left hk.le]
      omega
  · have hnot : ((), u) ∉ RootIndexed.Line.truncate L n := by
      intro hu
      have hd := RootIndexed.Line.truncate_depth_le hu
      change u.length ≤ n at hd
      omega
    simp only [hnot, hlt, he, and_false, false_and, or_self]

lemma totalWeight_eq_lineContinuations_add_unexited (B : LocalBias S α) (n : ℕ) (t : List α → Option S)
    (L : Set (Unit × List α)) (hL : RootIndexed.IsLine L) :
    totalWeight B n (State.treeHistory n t) =
      (∑' u : List α, if ((), u) ∈ L ∧ u.length < n then
        addressWeight B u.length u.get (State.treeHistory u.length t) *
          totalWeight B (n-u.length) (State.treeHistory (n-u.length) (fun v => t (u ++ v))) else 0) +
      unexitedMass B (fun _ => L) n t := by
  rw [total_cut B n t (RootIndexed.Line.truncate L n) (RootIndexed.Line.isLine_truncate L n)
    (fun _ hu => RootIndexed.Line.truncate_depth_le hu)
    (fun w hw => by
      obtain ⟨v, hv, hvw⟩ := RootIndexed.Line.truncate_precedes_generation L n ((), w) hw
      exact ⟨v, hv, hvw.2⟩)]
  rw [sum_cut _ (fun u : List α =>
    addressWeight B u.length u.get (State.treeHistory u.length t) *
      totalWeight B (n-u.length) (State.treeHistory (n-u.length) (fun v => t (u ++ v))))]
  have hgen : (∑' u : List α, if u.length = n ∧ ∀ k < n, ((), u.take k) ∉ L then
      addressWeight B u.length u.get (State.treeHistory u.length t) else 0) =
      unexitedMass B (fun _ => L) n t := by
    have hs := sum_at_length n (fun u => if ∀ k < n, ((), u.take k) ∉ L then
      addressWeight B u.length u.get (State.treeHistory u.length t) else 0)
    convert hs using 1
    · apply tsum_congr
      intro u
      split_ifs <;> simp_all
    · unfold unexitedMass
      apply tsum_congr
      intro z
      rw [weight_ofFn]
      split_ifs <;> rfl
  rw [← hgen, ← tsum_add]
  apply tsum_congr
  intro u
  rw [truncate_membership L hL]
  by_cases hlow : ((), u) ∈ L ∧ u.length < n
  · have hne : u.length ≠ n := Nat.ne_of_lt hlow.2
    simp [hlow, hne]
  · by_cases hn : u.length = n
    · have hd : n-u.length = 0 := by omega
      rw [hd]
      simp [totalWeight, addressWeight, tsum_fintype, hn]
    · simp only [hlow, false_or, hn, false_and, ite_false, zero_add]


private lemma sum_below_length (n : ℕ) (f : List α → ℝ≥0∞) :
    (∑' u : List α, if u.length < n then f u else 0) =
      ∑ k ∈ range n, ∑' z : Fin k → α, f (List.ofFn z) := by
  let g (p : Σ k : ℕ, Fin k → α) : ℝ≥0∞ := if p.1 < n then f (List.ofFn p.2) else 0
  have he := (List.equivSigmaTuple (α := α)).tsum_eq g
  have hs := tsum_sigma' g
  have ht (u : List α) : g (List.equivSigmaTuple u) = if u.length < n then f u else 0 := by
    simp only [g, List.equivSigmaTuple, Equiv.coe_fn_mk, List.ofFn_get]
  rw [← tsum_congr ht, he, hs]
  rw [tsum_eq_sum (s := range n) (fun k hk => by
    have hn : ¬k < n := by simpa only [mem_range] using hk
    simp only [g, hn, ite_false, tsum_zero])]
  apply sum_congr rfl
  intro k hk
  have hn : k < n := mem_range.mp hk
  simp only [g, hn, ↓reduceIte]

lemma mass_truncate_eq_lowMass_add_unexited (B : LocalBias S α)
    (L : (List α → Option S) → Set (Unit × List α)) (t : List α → Option S)
    (hL : RootIndexed.IsLine (L t)) (n : ℕ) :
    mass B (fun x => RootIndexed.Line.truncate (L x) n) t =
      (∑' u : List α, if ((), u) ∈ L t ∧ u.length < n then
        addressWeight B u.length u.get (State.treeHistory u.length t) else 0) +
      unexitedMass B L n t := by
  rw [mass_truncate B L t hL n]
  congr 1
  have hs := sum_below_length n (fun u => if ((), u) ∈ L t then
    addressWeight B u.length u.get (State.treeHistory u.length t) else 0)
  have hl : (∑' u : List α, if ((), u) ∈ L t ∧ u.length < n then
      addressWeight B u.length u.get (State.treeHistory u.length t) else 0) =
      ∑' u : List α, if u.length < n then (if ((), u) ∈ L t then
        addressWeight B u.length u.get (State.treeHistory u.length t) else 0) else 0 := by
    apply tsum_congr
    intro u
    split_ifs <;> simp_all
  rw [hl, hs]
  apply sum_congr rfl
  intro k hk
  unfold generationMass
  apply tsum_congr
  intro z
  rw [weight_ofFn]

end ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine
