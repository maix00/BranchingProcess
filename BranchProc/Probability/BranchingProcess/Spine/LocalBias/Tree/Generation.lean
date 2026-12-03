/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree.Family

namespace BranchProc

/-!
# The unique distinguished child in a generation

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `ae_generationKernel_distinguishedChild` proves that a population with one
  distinguished parent produces one distinguished child, born to that parent.
* `generationKernel_generationFamilyChild` identifies the family/index
  observation read from the whole next generation with `familyChildKernel`.

These support properties apply to arbitrary populations and admissible local
biases, not only to histories sampled from the tree law. They generalize the
normal/special offspring construction in Zhan Shi, *Branching Random Walks*
(2015), §4.4, Theorem 4.4(ii), DOI 10.1007/978-3-319-25372-5. The original
one-parent support proof is shared with the state-path projection.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching Combinatorics.UlamHarris _root_.Finset _root_.Preorder
open scoped _root_.ENNReal
set_option backward.isDefEq.respectTransparency false
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma measurableSet_normal_family {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] :
    MeasurableSet {ξ : Step ι (A ⊕ B) | ∀ j, (ξ j).any Sum.isRight ≠ true} := by
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  exact ((MeasurableSet.singleton true).preimage
    ((show Measurable (fun o : Option (A ⊕ B) => o.any Sum.isRight) from
      measurable_option_elim false (measurable_const.sumElim measurable_const)).comp
        (measurable_pi_apply j))).compl

omit [MeasurableSingletonClass ι] in
private lemma ae_normal_children (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (o : Option (S ⊕ B.domain))
    (hn : o.any Sum.isRight ≠ true) :
    ∀ᵐ ξ ∂Kernel.optionElim (Measure.dirac (fun _ : ι => none))
      (reproductionKernel Q B) o, ∀ j, (ξ j).any Sum.isRight ≠ true := by
  cases o with
  | none =>
    rw [Kernel.optionElim_none]
    exact (ae_dirac_iff measurableSet_normal_family).mpr (by simp)
  | some o =>
    rw [Kernel.optionElim_some]
    cases o with
    | inl s =>
      rw [reproductionKernel_normal]
      apply (ae_map_iff (Step.map_measurable measurable_inl).aemeasurable
        measurableSet_normal_family).mpr
      apply ae_of_all
      intro ξ j
      cases he : ξ j <;> simp [Step.map, he]
    | inr s => simp at hn

/-- Exactly one distinguished parent produces exactly one distinguished child,
whose parent address is the given parent's address. -/
theorem ae_generationKernel_distinguishedChild (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q) (n : ℕ)
    (x : (Unit × (Fin n → ι)) → Option (S ⊕ B.domain))
    (p : Unit × (Fin n → ι)) (s : B.domain)
    (hp : x p = some (Sum.inr s))
    (ho : ∀ q, q ≠ p → (x q).any Sum.isRight ≠ true) :
    letI := reproductionKernel_isMarkovKernel Q B hB
    ∀ᵐ y ∂State.generationKernel (reproductionKernel Q B) n x,
      ∃ i v, y (p.1, Fin.snoc p.2 i) = some (Sum.inr v) ∧
        ∀ q, q ≠ (p.1, Fin.snoc p.2 i) → (y q).any Sum.isRight ≠ true := by
  let := reproductionKernel_isMarkovKernel Q B hB
  let E := S ⊕ B.domain
  let brood (y : (Unit × (Fin (n + 1) → ι)) → Option E) (j : ι) :=
    y (p.1, Fin.snoc p.2 j)
  have hb : Measurable brood := by fun_prop
  have hm : (State.generationKernel (reproductionKernel Q B) n x).map brood =
      reproductionKernel Q B (Sum.inr s) := by
    rw [State.generationKernel_childFamily, hp, Kernel.optionElim_some]
  have huniq : ∀ᵐ ξ ∂reproductionKernel Q B (Sum.inr s),
      ∃! j, (ξ j).any Sum.isRight = true := by
    rw [reproductionKernel_distinguished Q B hB.measurableSet_domain]
    apply (ae_map_iff (Step.distinguishChild_measurable hB.measurableSet_domain).aemeasurable
      measurableSet_unique_distinguished).mpr
    filter_upwards [ae_familyChildKernel_eligible Q B hB.measurableSet_domain
      hB.measurable_density s.1 (hB.supported s.1 s.2)] with z hz
    obtain ⟨v, hv, hD⟩ := hz
    have hu := Step.distinguishChild_unique B.domain.Mem z.1 z.2 hv hD
    convert hu using 1
    ext j
    cases he : Step.distinguishChild B.domain.Mem z.1 z.2 j with
    | none => simp
    | some a => cases a <;> simp
  rw [← hm] at huniq
  have hu := ae_of_ae_map hb.aemeasurable huniq
  have hn : ∀ᵐ y ∂State.generationKernel (reproductionKernel Q B) n x,
      ∀ q, q ≠ p → ∀ j, (y (q.1, Fin.snoc q.2 j)).any Sum.isRight ≠ true := by
    apply ae_all_iff.mpr
    intro q
    by_cases hqp : q = p
    · filter_upwards [] with y
      intro hne
      exact False.elim (hne hqp)
    · have hhq := ae_normal_children Q B (x q) (ho q hqp)
      rw [← State.generationKernel_childFamily (reproductionKernel Q B) n x q] at hhq
      have hq := ae_of_ae_map
        (show Measurable (fun next : (Unit × (Fin (n + 1) → ι)) → Option E =>
          fun j => next (q.1, Fin.snoc q.2 j)) from by fun_prop).aemeasurable hhq
      filter_upwards [hq] with y hy
      intro _
      exact hy
  filter_upwards [hu, hn] with y hy hyn
  obtain ⟨j, hj, hju⟩ := hy
  obtain ⟨v, hv⟩ : ∃ v, brood y j = some (Sum.inr v) := by
    cases he : brood y j with
    | none => simp [he] at hj
    | some a => cases a with
      | inl a => simp [he] at hj
      | inr v => exact ⟨v, rfl⟩
  refine ⟨j, v, hv, ?_⟩
  intro q hq htag
  by_cases hparent : (q.1, Fin.init q.2) = p
  · have he : q = (p.1, Fin.snoc p.2 (q.2 (Fin.last n))) := by
      rw [← hparent]
      simp
    have hjq : q.2 (Fin.last n) = j := hju _ (by simpa only [brood, ← he] using htag)
    exact hq (he.trans (by rw [hjq]))
  · have hz := hyn (q.1, Fin.init q.2) hparent (q.2 (Fin.last n))
    simp only [Fin.snoc_init_self] at hz
    exact hz htag

/-- Observing the whole next generation recovers the actual distinguished
parent's family and chosen index, without taking an extra conditional-law input. -/
theorem generationKernel_generationFamilyChild (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q) (d : ι) (n : ℕ)
    (x : (Unit × (Fin n → ι)) → Option (S ⊕ B.domain))
    (p : Unit × (Fin n → ι)) (s : B.domain)
    (hp : x p = some (Sum.inr s))
    (ho : ∀ q, q ≠ p → (x q).any Sum.isRight ≠ true) :
    letI := reproductionKernel_isMarkovKernel Q B hB
    (State.generationKernel (reproductionKernel Q B) n x).map
      (generationFamilyChild Subtype.val d n) = familyChildKernel Q B s := by
  let := reproductionKernel_isMarkovKernel Q B hB
  have heq : generationFamilyChild Subtype.val d n =ᵐ[
      State.generationKernel (reproductionKernel Q B) n x]
      (fun y => familyChild Subtype.val d (fun i => y (p.1, Fin.snoc p.2 i))) := by
    filter_upwards [ae_generationKernel_distinguishedChild Q B hB n x p s hp ho] with y hy
    obtain ⟨i, v, hv, hrest⟩ := hy
    rw [generationFamilyChild_eq Subtype.val d n y p i v hv hrest]
    unfold familyChild
    congr 1
    symm
    apply distinguishedIndex_eq d _ i v hv
    intro j hji
    exact hrest (p.1, Fin.snoc p.2 j) (by
      intro he
      exact hji (by simpa using congrArg (fun q => q.2 (Fin.last n)) he))
  rw [Measure.map_congr heq]
  exact generationKernel_familyChild Q B hB d n x p s hp

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
