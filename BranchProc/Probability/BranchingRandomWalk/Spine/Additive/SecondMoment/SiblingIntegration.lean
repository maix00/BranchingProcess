/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.SecondMoment.SiblingContribution

namespace BranchProc

/-!
# Sibling family sums

The per-address descendant bound of the marked payoff is summed over one sibling
family. The summand of each sibling is kept as a function of the address, so the
tree-dependent weight and remaining generation mass stay inside the sum: the
remaining mass is what the conditional integration at the first normal
entrance integrates to the stopped coefficient.

## Public declarations

In `ProbabilityTheory.BranchingRandomWalk.Spine.Additive`:

* `tsum_sibling_le_mul_tsum` sums a pointwise address bound over the off-spine
  children of one split generation.
* `setLIntegral_immigrationSiblingContinuation_le` integrates the remaining
  normal generation mass at a sibling address against the stopped information
  at the first normal entrance, leaving the sibling's own address weight.
* `setLIntegral_coefficient_immigrationContinuation_le` is the same step for an
  arbitrary stopped coefficient, which is the form the sibling family sum needs:
  the sibling's terminal exponential weight plays the role of the coefficient.
-/

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open _root_.BranchProc.ProbabilityTheory.BranchingProcess
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine
open _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias
open scoped _root_.ENNReal _root_.Classical

namespace ProbabilityTheory.BranchingRandomWalk.Spine.Additive

set_option backward.isDefEq.respectTransparency false

/-- Summing a pointwise address bound over the off-spine children of one split
generation, with the bound's constant pulled out. -/
theorem tsum_sibling_le_mul_tsum
    {ι : Type*} [Countable ι]
    (n : ℕ) (P : List ι) (f : ℕ → ι) (k : ℕ) (F G : List ι → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ u : List ι, u.length ≤ n → F u ≤ c * G u)
    (hn : (P ++ [f k]).length ≤ n) :
    (∑' i : ι, if i ≠ f k then F (P ++ [i]) else 0)
      ≤ c * ∑' i : ι, if i ≠ f k then G (P ++ [i]) else 0 := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun i => ?_)
  by_cases hi : i = f k
  · simp only [hi, ne_eq, not_false_eq_true, if_false, mul_zero]
    exact zero_le
  · simp only [hi, ne_eq, not_false_eq_true, if_true]
    exact h _ (by simpa using hn)

/-- The conditional-integration step at the first normal entrance applies to a
sibling address as well: the remaining normal generation mass at a sibling is
integrated away against the stopped information, leaving the sibling's own
address weight. -/
theorem setLIntegral_immigrationSiblingContinuation_le
    {Root S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [Countable Root]
    (Q : Kernel S (Combinatorics.Branching.Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q)
    (initial : Measure (Root → Option (S ⊕ B.domain))) [IsProbabilityMeasure initial]
    (r : Root) (u : List α) (m : ℕ)
    (E : Set (Π k : ℕ, (Root × (Fin k → α)) → Option (S ⊕ B.domain)))
    (hE : MeasurableSet[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace] E) :
    let hL := isOptionalLine_normalEntranceLine (Root := Root) B
    letI := reproductionKernel_isMarkovKernel Q B hB
    (∫⁻ x in E, {x | (r, u) ∈ normalEntranceLine B x}.indicator
        (fun x => B.addressWeight u.length u.get
            (fun k p => (x k.1 (r, p.2)).map (Sum.elim id Subtype.val)) *
          B.totalWeight m (State.treeHistory m (fun v =>
            (State.descendantTree (r, u) x v).map (Sum.elim id Subtype.val)))) x
      ∂State.generationPathLaw (LocalBias.reproductionKernel Q B) initial) ≤
      ∫⁻ x in E, {x | (r, u) ∈ normalEntranceLine B x}.indicator
        (fun x => B.addressWeight u.length u.get
          (fun k p => (x k.1 (r, p.2)).map (Sum.elim id Subtype.val))) x
      ∂State.generationPathLaw (LocalBias.reproductionKernel Q B) initial := by
  let := reproductionKernel_isMarkovKernel Q B hB
  let hL := isOptionalLine_normalEntranceLine (Root := Root) B
  have h := BranchingProcess.Spine.LocalBias.setLIntegral_immigrationAddressContinuation_le
    Q B hB initial r u.length m u.get E hE
  simpa only [List.ofFn_get] using h

/-- The conditional-integration step with an arbitrary stopped coefficient: the
remaining normal generation mass at a tree node is integrated away against the
stopped information at the first normal entrance, leaving the coefficient times
the node's own weight. -/
theorem setLIntegral_coefficient_immigrationContinuation_le
    {Root S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [Countable Root]
    (Q : Kernel S (Combinatorics.Branching.Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q)
    (initial : Measure (Root → Option (S ⊕ B.domain))) [IsProbabilityMeasure initial]
    (coefficient : (Π k : ℕ, (Root × (Fin k → α)) → Option (S ⊕ B.domain)) → ℝ≥0∞)
    (hc : Measurable[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace]
      coefficient)
    (u : Combinatorics.UlamHarris.RootIndexed.TreeNode Root α) (m : ℕ)
    (E : Set (Π k : ℕ, (Root × (Fin k → α)) → Option (S ⊕ B.domain)))
    (hE : MeasurableSet[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace] E) :
    let hL := isOptionalLine_normalEntranceLine (Root := Root) B
    letI := reproductionKernel_isMarkovKernel Q B hB
    (∫⁻ x in E, {x | u ∈ normalEntranceLine B x}.indicator
        (fun x => coefficient x * B.totalWeight m (State.treeHistory m (fun v =>
          (State.descendantTree u x v).map (Sum.elim id Subtype.val)))) x
      ∂State.generationPathLaw (LocalBias.reproductionKernel Q B) initial) ≤
      ∫⁻ x in E, {x | u ∈ normalEntranceLine B x}.indicator coefficient x
      ∂State.generationPathLaw (LocalBias.reproductionKernel Q B) initial := by
  let := reproductionKernel_isMarkovKernel Q B hB
  let hL := isOptionalLine_normalEntranceLine (Root := Root) B
  have hY : Measurable ({x | u ∈ normalEntranceLine B x}.indicator coefficient) :=
    (hc.mono hL.measurableSpace_le le_rfl).indicator
      (hL.toIsRandomLine.measurableSet_mem u)
  have h := condLExp_immigrationContinuation_le Q B hB initial u coefficient hc
    (fun _ => m) measurable_const
  rw [show (∫⁻ x in E, ({x | u ∈ normalEntranceLine B x}.indicator
      (fun x => coefficient x * B.totalWeight m (State.treeHistory m (fun v =>
        (State.descendantTree u x v).map (Sum.elim id Subtype.val)))) x)
      ∂State.generationPathLaw (LocalBias.reproductionKernel Q B) initial) =
      ∫⁻ x in E, (State.generationPathLaw (LocalBias.reproductionKernel Q B) initial)⁻[
        ({x | u ∈ normalEntranceLine B x}.indicator
          (fun x => coefficient x * B.totalWeight m (State.treeHistory m (fun v =>
            (State.descendantTree u x v).map (Sum.elim id Subtype.val))))) | hL.measurableSpace] x
        ∂State.generationPathLaw (LocalBias.reproductionKernel Q B) initial from
    (setLIntegral_condLExp (s := E) hL.measurableSpace_le
      (State.generationPathLaw (LocalBias.reproductionKernel Q B) initial) _ hE).symm]
  exact le_trans (setLIntegral_mono_ae hY.aemeasurable.restrict (h.mono fun x hx _ => hx)) le_rfl

/-- Unrestricted form of the sibling conditional integration: over the whole path
space, the remaining normal generation mass at a sibling address integrates to
at most the sibling's own address weight. -/
theorem lintegral_immigrationSiblingContinuation_le
    {Root S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [Countable Root]
    (Q : Kernel S (Combinatorics.Branching.Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q)
    (initial : Measure (Root → Option (S ⊕ B.domain))) [IsProbabilityMeasure initial]
    (r : Root) (u : List α) (m : ℕ) :
    let hL := isOptionalLine_normalEntranceLine (Root := Root) B
    letI := reproductionKernel_isMarkovKernel Q B hB
    (∫⁻ x, {x | (r, u) ∈ normalEntranceLine B x}.indicator
        (fun x => B.addressWeight u.length u.get
            (fun k p => (x k.1 (r, p.2)).map (Sum.elim id Subtype.val)) *
          B.totalWeight m (State.treeHistory m (fun v =>
            (State.descendantTree (r, u) x v).map (Sum.elim id Subtype.val)))) x
      ∂State.generationPathLaw (LocalBias.reproductionKernel Q B) initial) ≤
      ∫⁻ x, {x | (r, u) ∈ normalEntranceLine B x}.indicator
        (fun x => B.addressWeight u.length u.get
          (fun k p => (x k.1 (r, p.2)).map (Sum.elim id Subtype.val))) x
      ∂State.generationPathLaw (LocalBias.reproductionKernel Q B) initial := by
  let := reproductionKernel_isMarkovKernel Q B hB
  let hL := isOptionalLine_normalEntranceLine (Root := Root) B
  simpa only [setLIntegral_univ] using
    setLIntegral_immigrationSiblingContinuation_le Q B hB initial r u m Set.univ
      (MeasurableSet.univ (α := Π k : ℕ, (Root × (Fin k → α)) → Option (S ⊕ B.domain)))

/-- An off-spine child of a ray prefix is not distinguished: a distinguished
address on the ray is a lineage prefix, and by length the only prefix of length
`k + 1` extending the `k`-th prefix is the one through the `k`-th ray child. -/
theorem not_distinguished_prefix_snoc
    {ι : Type*} [MeasurableSpace ι] [Countable ι]
    (t : List ι → Option (ℝ ⊕ (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain))
    (f : ℕ → ι)
    (hray : BranchingProcess.Spine.distinguishedNodes t =
      Set.range (Combinatorics.UlamHarris.lineagePrefix f))
    (k : ℕ) (i : ι) (hi : i ≠ f k) :
    Combinatorics.UlamHarris.lineagePrefix f k ++ [i] ∉
      BranchingProcess.Spine.distinguishedNodes t := by
  intro hm
  rw [hray] at hm
  obtain ⟨m, hm⟩ := hm
  have hmlen : m = k + 1 := by
    have hl := congrArg List.length hm
    simp only [Combinatorics.UlamHarris.length_lineagePrefix, List.length_append,
      List.length_singleton] at hl
    omega
  rw [hmlen, Combinatorics.UlamHarris.lineagePrefix_succ] at hm
  exact hi (List.singleton_inj.mp (List.append_cancel_left hm)).symm

/-- An off-spine child of a ray prefix is an ordinary birth state, hence a
normal entrance: it cannot carry the distinguished role. -/
theorem isLeft_of_prefix_snoc
    {ι : Type*} [MeasurableSpace ι] [Countable ι]
    (t : List ι → Option (ℝ ⊕ (BranchingProcess.Spine.LocalBias.ofWeight (ι := ι) weight).domain))
    (f : ℕ → ι)
    (hray : BranchingProcess.Spine.distinguishedNodes t =
      Set.range (Combinatorics.UlamHarris.lineagePrefix f))
    (k : ℕ) (i : ι) (hi : i ≠ f k) {b : (BranchingProcess.Spine.LocalBias.ofWeight
      (ι := ι) weight).domain}
    (he : t (Combinatorics.UlamHarris.lineagePrefix f k ++ [i]) = some (Sum.inr b)) :
    False := by
  refine not_distinguished_prefix_snoc t f hray k i hi ?_
  simp only [BranchingProcess.Spine.distinguishedNodes, Set.mem_ofPred_eq, he]
  rfl

/-- The sibling address reads the same through `Fin.snoc` and through `List.get`
of the list `prefix ++ [child]`.

Both are functions `Fin (k + 1) → ι`, so this is a statement about the address
argument of `addressWeight` alone: the two representations used by the weighted
sibling sum and by the descendant payoff bound can be swapped without touching
the generation index or the tree history. -/
theorem snoc_eq_get_append {ι : Type*} (g : Fin k → ι) (i : ι) :
    (fun j : Fin (k + 1) =>
      (List.ofFn g ++ [i]).get ⟨j.1, by
        simp only [List.length_append, List.length_ofFn, List.length_singleton]
        omega⟩) = Fin.snoc g i := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [Fin.snoc_last]
  · intro j'
    simp [Fin.snoc_castSucc]

end ProbabilityTheory.BranchingRandomWalk.Spine.Additive

end

end BranchProc
