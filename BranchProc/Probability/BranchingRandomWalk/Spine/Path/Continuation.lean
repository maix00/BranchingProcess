/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.Event
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.Abstract.SelectedSubtree

/-!
# Fresh continuation from a surviving constrained path

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.measure_hasPathHistoryIn_mul_subtree_le`:
  P(some generation-n path has history in C)*P(A) is at most the
  probability that some such particle also has descendant field in A.
  The first admissible address in a countable enumeration is selected from
  the generation information. Its subtree has the original independent law.
  No offspring moment, finite population, nonextinction or ordering is needed.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.8 p.18, surviving-path/ordinary-growth product.
This uses the existing selected-subtree branching factorization; it does not
construct a second law or assume independence of overlapping candidate trials.
-/
@[expose] public section
namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open Combinatorics.Branching Combinatorics.UlamHarris
open BranchingProcess (offspringFieldLaw)
open _root_.MeasureTheory

theorem measure_hasPathHistoryIn_mul_subtree_le
    {α X : Type*} [Countable α] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step α X)) [IsProbabilityMeasure μ]
    (n : ℕ) (x : ℝ) (C : Set (Fin (n+1) → ℝ)) (hC : MeasurableSet C)
    (A : Set (StepField α X)) (hA : MeasurableSet A) :
    offspringFieldLaw μ (hasPathHistoryIn φ n x C)*offspringFieldLaw μ A ≤
      offspringFieldLaw μ {ω | ∃ u : TreeNode α, u.length=n ∧ surviveAlong ω [] u ∧
        pathHistory φ n x ω u ∈ C ∧ subtreeStepField u ω ∈ A} := by
  classical
  let G := {u : TreeNode α // u.length=n}
  by_cases hG : Nonempty G
  · let : Nonempty G := hG
    let : Encodable G := Encodable.ofCountable G
    let fallback : G := Classical.choice hG
    let roots (k : ℕ) : G := (Encodable.decode (α := G) k).getD fallback
    have hroot (u : G) : roots (Encodable.encode u)=u := by simp [roots]
    let good := fun k (ω : StepField α X) =>
      surviveAlong ω [] (roots k).1 ∧ pathHistory φ n x ω (roots k).1 ∈ C
    let S := hasPathHistoryIn (ι := α) φ n x C
    have hgood (k : ℕ) : MeasurableSet[generationFiltration (M := Step α X) n]
        {ω | good k ω} :=
      (surviveAlong_measurableSet [] (roots k).1 n (by simp [(roots k).2])).inter
        (hC.preimage (pathHistory_measurable_generation φ n x (roots k).1))
    have hS : S={ω | ∃ k, good k ω} := by
      ext ω
      constructor
      · rintro ⟨u,hu,hs,hc⟩
        exact ⟨Encodable.encode (⟨u,hu⟩ : G),by simpa only [good,hroot] using And.intro hs hc⟩
      · rintro ⟨k,hk⟩
        exact ⟨(roots k).1,(roots k).2,hk⟩
    have hSm : MeasurableSet[generationFiltration (M := Step α X) n] S := by
      rw [hS]
      rw [show {ω | ∃ k, good k ω} = ⋃ k, {ω | good k ω} by ext ω; simp]
      exact MeasurableSet.iUnion hgood
    let pred := fun k (ω : StepField α X) => ω ∉ S ∨ good k ω
    have hex (ω : StepField α X) : ∃ k, pred k ω := by
      by_cases hω : ω ∈ S
      · obtain ⟨k,hk⟩ := (show ∃ k, good k ω from by simpa only [hS,Set.mem_ofPred_eq] using hω)
        exact ⟨k,Or.inr hk⟩
      · exact ⟨0,Or.inl hω⟩
    let chosen (ω : StepField α X) := (roots (Nat.find (hex ω))).1
    have hm : Measurable[generationFiltration (M := Step α X) n] chosen :=
      Measurable.find (f := fun k (_ : StepField α X) => (roots k).1) (p := pred)
        (fun _ => measurable_const) (fun k => hSm.compl.union (hgood k)) hex
    have hdepth (ω) : (chosen ω).length=n := (roots _).2
    have hchosen (ω) (hω : ω ∈ S) :
        surviveAlong ω [] (chosen ω) ∧ pathHistory φ n x ω (chosen ω) ∈ C :=
      (Nat.find_spec (hex ω)).resolve_left (not_not.mpr hω)
    have hf := selectedSubtreeStepField_event_factorization μ n chosen hm
      (Set.to_countable _) hdepth S A hSm hA
    rw [← hf]
    apply measure_mono
    rintro ω ⟨hω,ha⟩
    exact ⟨chosen ω,hdepth ω,(hchosen ω hω).1,(hchosen ω hω).2,ha⟩
  · have hS : hasPathHistoryIn (ι := α) φ n x C=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨u,hu,_,_⟩
      exact hG ⟨⟨u,hu⟩⟩
    rw [hS,measure_empty,zero_mul]
    exact bot_le

end BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
