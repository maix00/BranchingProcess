/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingProcess.State.Observation.Ancestral
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree.Immigration
namespace BranchProc
/-!
# Spinal ancestral events in the ordinary-immigration line information

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `measurableSet_spinalAncestralEvent` observes an arbitrary measurable event
  of all ancestral states and complete ancestor families along a fixed address,
  restricted to that entire path being spinal, in the information at first
  entrance into a normal state.
* `measurableSet_exists_spinalAncestralEvent` observes existence of such an
  address at any fixed generation. Both results are distribution-free; no
  admissibility, moment, finite-family or generation-observable-line assumption
  is imposed.

Only the existing generation process, ordinary-immigration line and optional
line information are used. The inherited state at depth n and the families of
its strict ancestors belong to its birth information. On a path of spinal
states no strict ancestor has entered the normal line. The existing optional
line censoring theorem therefore applies, without observing reproduction of
that depth-n endpoint or any normal descendant.

This is the information step for the full-spine good event in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
proof of Lemma 3.4, pp.10–11. The actual subtree count and its conditional law
remain owned by the existing state observations and immigration modules.
-/
@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open _root_.BranchProc.Combinatorics.UlamHarris _root_.BranchProc.Combinatorics.Branching
open scoped _root_.Classical
set_option backward.isDefEq.respectTransparency false

theorem measurableSet_spinalAncestralEvent {Root S α : Type*}
    [Countable Root] [Countable α] [MeasurableSpace S]
    (B : LocalBias S α) (r : Root) (u : List α)
    (A : Set ((Fin (u.length + 1) → Option (S ⊕ B.domain)) ×
      (Fin u.length → Step α (S ⊕ B.domain)))) (hA : MeasurableSet A) :
    MeasurableSet[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace]
      {x : Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain) |
        (∀ k : Fin (u.length + 1), (State.stateAt (r,u.take k) x).any Sum.isRight = true) ∧
        ((fun k : Fin (u.length + 1) => State.stateAt (r,u.take k) x),
         (fun k : Fin u.length => State.offspringStates (r,u.take k) x)) ∈ A} := by
  let ambient := (inferInstance : MeasurableSpace
    (Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain)))
  let initial := MeasurableSpace.comap
    (State.rootStates (Root := Root) (α := α) (S := S ⊕ B.domain)) inferInstance
  let coordinate := fun v : RootIndexed.TreeNode Root α =>
    MeasurableSpace.comap (State.offspringStates (S := S ⊕ B.domain) v) inferInstance
  let : MeasurableSpace (Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain)) := ambient
  let obs := fun x : Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain) =>
    ((fun k : Fin (u.length + 1) => State.stateAt (r,u.take k) x),
     (fun k : Fin u.length => State.offspringStates (r,u.take k) x))
  let E : Set (Π n : ℕ, (Root × (Fin n → α)) → Option (S ⊕ B.domain)) :=
    {x | (∀ k : Fin (u.length + 1), ((obs x).1 k).any Sum.isRight = true) ∧ obs x ∈ A}
  have hm : Measurable[Tree.ancestralPast initial coordinate (r,u)] obs :=
    State.measurable_ancestralObservations r u
  have ha : Measurable (fun o : Option (S ⊕ B.domain) => o.any Sum.isRight) :=
    measurable_option_elim false (measurable_const.sumElim measurable_const)
  have hE : MeasurableSet[Tree.ancestralPast initial coordinate (r,u)] E := by
    change MeasurableSet[Tree.ancestralPast initial coordinate (r,u)]
      ({x | ∀ k : Fin (u.length + 1), ((obs x).1 k).any Sum.isRight = true} ∩ obs ⁻¹' A)
    apply MeasurableSet.inter _ (hm hA)
    have hcoord (k : Fin (u.length + 1)) :=
      (ha.comp ((measurable_pi_apply k).comp hm.fst)) (measurableSet_singleton true)
    convert MeasurableSet.iInter hcoord using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Function.comp_apply]
  let f := fun x => if x ∈ E then true else false
  have hf : Measurable[Tree.ancestralPast initial coordinate (r,u)] f :=
    measurable_const.ite hE measurable_const
  have hno (x) (hx : x ∈ E) :
      ∀ k < u.length, (r,u.take k) ∉ normalEntranceLine B x := by
    intro k hk hmem
    obtain ⟨s, ⟨v, rfl⟩, hs⟩ := State.mem_firstEntranceLine_state hmem
    have hp := hx.1 (⟨k, by omega⟩ : Fin (u.length + 1))
    change (State.stateAt (r,u.take k) x).any Sum.isRight = true at hp
    simp [hs] at hp
  have hL := isOptionalLine_normalEntranceLine (Root := Root) B
  have hfL := hL.measurable_censored_no_strict_ancestor initial coordinate
      State.rootStates_measurable.comap_le
      (fun v => (State.offspringStates_measurable v).comap_le) (r,u) f hf false
  have he : (fun x => if ∀ k < u.length, (r,u.take k) ∉ normalEntranceLine B x
      then f x else false) = f := by
    funext x
    by_cases hx : x ∈ E
    · rw [ite_eq_left (hno x hx)]
    · simp [f,hx]
  rw [he] at hfL
  change MeasurableSet[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace] E
  convert hfL (measurableSet_singleton true) using 1
  ext x
  simp [f]
/-- A fixed-generation spinal event is observable without choosing or
independently postulating a measurable distinguished address. -/
theorem measurableSet_exists_spinalAncestralEvent {Root S α : Type*}
    [Countable Root] [Countable α] [MeasurableSpace S]
    (B : LocalBias S α) (r : Root) (n : ℕ)
    (A : ∀ u : List α, Set ((Fin (u.length + 1) → Option (S ⊕ B.domain)) ×
      (Fin u.length → Step α (S ⊕ B.domain)))) (hA : ∀ u, MeasurableSet (A u)) :
    MeasurableSet[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace]
      {x : Π k : ℕ, (Root × (Fin k → α)) → Option (S ⊕ B.domain) |
        ∃ u : List α, u.length = n ∧
        (∀ k : Fin (u.length + 1), (State.stateAt (r,u.take k) x).any Sum.isRight = true) ∧
        ((fun k : Fin (u.length + 1) => State.stateAt (r,u.take k) x),
         (fun k : Fin u.length => State.offspringStates (r,u.take k) x)) ∈ A u} := by
  have hm (u : List α) :
      MeasurableSet[(isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace]
        {x : Π k : ℕ, (Root × (Fin k → α)) → Option (S ⊕ B.domain) |
          u.length = n ∧
          (∀ k : Fin (u.length + 1), (State.stateAt (r,u.take k) x).any Sum.isRight = true) ∧
          ((fun k : Fin (u.length + 1) => State.stateAt (r,u.take k) x),
           (fun k : Fin u.length => State.offspringStates (r,u.take k) x)) ∈ A u} := by
    by_cases hu : u.length = n
    · simpa only [hu, true_and] using measurableSet_spinalAncestralEvent B r u (A u) (hA u)
    · simp only [hu, false_and, Set.ofPred_false]
      exact @MeasurableSet.empty _
        (isOptionalLine_normalEntranceLine (Root := Root) B).measurableSpace
  convert MeasurableSet.iUnion hm using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
end
