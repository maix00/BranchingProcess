/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight
public import BranchProc.Probability.BranchingProcess.State.Observation.History

namespace BranchProc

/-!
# Concatenation of ancestral local-density products

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `addressWeight_ne_zero_of_density` transports positive ancestral products
  along inclusion of eligible domains and supports of local densities.
* `addressWeight_tree_snoc` factors one-child extensions.
* `addressWeight_tree_append` factors the weight along `u ++ v` into the
  weight along `u` and the weight along `v` in the subtree at `u`.
* `addressWeight_tree_prefix_ne_zero` propagates nonzero weight to all prefixes.
* `addressWeight_mul_tsum_stepWeight_le_totalWeight` bounds one parent’s
  weighted offspring contribution by total next-generation weight.

This deterministic identity uses no measurable space, probability law or
normalization. It preserves the existing eligibility guards and is the
multiplicative identity used in the stopped-tree decomposition of Biggins and
Kyprianou, *Measure change in multitype branching* (2004), §14, Lemma 14.2,
p. 578, DOI 10.1239/aap/1086957585. The one-parent bound is the
deterministic domination in Russell Lyons, *A Simple Path to Biggins’ Martingale
Convergence for Branching Random Walk* (1997), (7), corrected version of
20 April 2012, https://rdlyons.pages.iu.edu/pdf/biggins3.pdf.
-/

@[expose] public section
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory Combinatorics.Branching _root_.Finset _root_.Preorder
open scoped _root_.ENNReal
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.Classical
variable {S α : Type*}
/-- Inclusion of local positive supports preserves every positive ancestral
product. No normalization, probability law or measurable structure is needed. -/
theorem addressWeight_ne_zero_of_density
    (B C : LocalBias S α) (hD : C.domain ⊆ B.domain)
    (hr : ∀ s ∈ C.domain, ∀ ξ i, C.density s ξ i ≠ 0 → B.density s ξ i ≠ 0)
    (n : ℕ) (z : Fin n → α)
    (H : Π k : Iic n, (Unit × (Fin k.1 → α)) → Option S)
    (h : addressWeight C n z H ≠ 0) : addressWeight B n z H ≠ 0 := by
  induction n with
  | zero => simp [addressWeight]
  | succ n ih =>
    change _ * _ ≠ 0 at h ⊢
    refine mul_ne_zero (ih _ _ (left_ne_zero_of_mul h)) ?_
    have hs := right_ne_zero_of_mul h
    generalize H ⟨n, by simp⟩ ((), Fin.init z) = o at hs ⊢
    cases o with
    | none => simp [stepWeight] at hs
    | some s =>
      by_cases hd : s ∈ C.domain
      · simpa only [stepWeight, Option.elim_some, ite_eq_left (hD hd)] using
          hr s hd _ _ (by simpa only [stepWeight, Option.elim_some, ite_eq_left hd] using hs)
      · simp [stepWeight, hd] at hs

/-- One-child extension reads exactly the local offspring factor. -/
theorem addressWeight_tree_snoc (B : LocalBias S α) (t : List α → Option S)
    (n : ℕ) (z : Fin n → α) (i : α) :
    addressWeight B (n+1) (Fin.snoc z i) (State.treeHistory (n+1) t) =
      addressWeight B n z (State.treeHistory n t) *
        stepWeight B (t (List.ofFn z)) (fun j => t (List.ofFn z ++ [j])) i := by
  simp only [addressWeight, Fin.init_snoc, Fin.snoc_last, State.treeHistory]
  congr 2
  funext j
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
private lemma node_snoc (B : LocalBias S α) (t : List α → Option S)
    (u : List α) (i : α) :
    addressWeight B (u ++ [i]).length (u ++ [i]).get
      (State.treeHistory (u ++ [i]).length t) =
    addressWeight B u.length u.get (State.treeHistory u.length t) *
      stepWeight B (t u) (fun j => t (u ++ [j])) i := by
  have hi := addressWeight_tree_snoc B t u.length u.get i
  simp only [List.ofFn_get] at hi
  convert hi using 1
  let weight (p : Σ n : ℕ, Fin n → α) :=
    addressWeight B p.1 p.2 (State.treeHistory p.1 t)
  change weight (List.equivSigmaTuple (u ++ [i])) = weight ⟨u.length + 1, Fin.snoc u.get i⟩
  apply congrArg weight
  apply (List.equivSigmaTuple (α := α)).symm.injective
  simp only [Equiv.symm_apply_apply]
  change u ++ [i] = List.ofFn (Fin.snoc u.get i)
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_get, List.concat_eq_append]

/-- Local-density products factor along concatenated addresses, including
zero or infinite factors; no cancellation or division is used. -/
theorem addressWeight_tree_append (B : LocalBias S α) (t : List α → Option S)
    (u v : List α) :
    addressWeight B (u ++ v).length (u ++ v).get (State.treeHistory (u ++ v).length t) =
      addressWeight B u.length u.get (State.treeHistory u.length t) *
        addressWeight B v.length v.get (State.treeHistory v.length (fun w => t (u ++ w))) := by
  induction v using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil, addressWeight, mul_one]
    exact congrArg (fun w : List α => addressWeight B w.length w.get
      (State.treeHistory w.length t)) (List.append_nil u)
  | append_singleton v i ih =>
    rw [← List.append_assoc, node_snoc, node_snoc, ih]
    simp only [List.append_assoc]
    exact mul_assoc _ _ _

/-- A nonzero address product has nonzero products at all ancestral prefixes. -/
theorem addressWeight_tree_prefix_ne_zero (B : LocalBias S α) (t : List α → Option S)
    {u v : List α} (huv : u <+: v)
    (hv : addressWeight B v.length v.get (State.treeHistory v.length t) ≠ 0) :
    addressWeight B u.length u.get (State.treeHistory u.length t) ≠ 0 := by
  obtain ⟨w,rfl⟩ := huv
  rw [addressWeight_tree_append] at hv
  exact left_ne_zero_of_mul hv

/-- The weighted offspring of one parent contribute at most the whole next
generation. This includes zero or infinite weights and countably many slots. -/
theorem addressWeight_mul_tsum_stepWeight_le_totalWeight
    (B : LocalBias S α) (t : List α → Option S) (n : ℕ) (z : Fin n → α) :
    addressWeight B n z (State.treeHistory n t) *
        (∑' i, stepWeight B (t (List.ofFn z)) (fun j => t (List.ofFn z ++ [j])) i) ≤
      totalWeight B (n+1) (State.treeHistory (n+1) t) := by
  rw [← ENNReal.tsum_mul_left]
  calc
    _ = ∑' i, addressWeight B (n+1) (Fin.snoc z i) (State.treeHistory (n+1) t) :=
      tsum_congr (fun i => (addressWeight_tree_snoc B t n z i).symm)
    _ ≤ _ := tsum_comp_le_tsum_of_injective (Fin.snoc_right_injective z)
      (fun a => addressWeight B (n+1) a (State.treeHistory (n+1) t))

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
