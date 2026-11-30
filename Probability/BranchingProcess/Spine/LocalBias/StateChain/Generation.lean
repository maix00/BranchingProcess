/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.BranchingProcess.Spine.LocalBias.StateChain.Basic
public import Probability.BranchingProcess.State.Generation

/-!
# One-generation projection to the distinguished state

## Public declarations

* `ProbabilityTheory.BranchingProcess.Spine.LocalBias.generationKernel_distinguished_state`
  identifies the pushforward of a whole generation transition by
  `distinguishedState d` with `stateKernel(s)`, for any population with exactly
  one distinguished parent in state `s`. The population need not be sampled
  from the tree law. Only the existing admissible local bias is used.

This is the one-step observation behind Shi, *Branching Random Walks* (2015),
Theorem 4.4(ii), (4.10), DOI 10.1007/978-3-319-25372-5.
Ordinary parents have no distinguished children; the existing native
one-parent marginal then identifies the observed transition.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open MeasureTheory Combinatorics.Branching Combinatorics.UlamHarris Finset Preorder
open scoped ENNReal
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

/-- A generation with one distinguished parent projects to its selected-state transition. -/
theorem generationKernel_distinguished_state (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q)
    (d : B.domain) (n : ℕ)
    (x : (Unit × (Fin n → ι)) → Option (S ⊕ B.domain))
    (p : Unit × (Fin n → ι)) (s : B.domain)
    (hp : x p = some (Sum.inr s))
    (ho : ∀ q, q ≠ p → (x q).any Sum.isRight ≠ true) :
    letI := reproductionKernel_isMarkovKernel Q B hB
    (State.generationKernel (reproductionKernel Q B) n x).map (distinguishedState d) =
      stateKernel Q B hB.measurableSet_domain s := by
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
  have heq : distinguishedState d =ᵐ[State.generationKernel (reproductionKernel Q B) n x]
      fun y => distinguishedState d (brood y) := by
    filter_upwards [hu, hn] with y hy hyn
    obtain ⟨j, hj, hju⟩ := hy
    obtain ⟨v, hv⟩ : ∃ v, brood y j = some (Sum.inr v) := by
      cases he : brood y j with
      | none => simp [he] at hj
      | some a => cases a with
        | inl a => simp [he] at hj
        | inr v => exact ⟨v, rfl⟩
    have hbstate : distinguishedState d (brood y) = v := by
      apply distinguishedState_eq d _ j v hv
      intro k hkj hk
      exact hkj (hju k hk)
    rw [hbstate]
    apply distinguishedState_eq d y (p.1, Fin.snoc p.2 j) v hv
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
  rw [Measure.map_congr heq]
  change (State.generationKernel (reproductionKernel Q B) n x).map
    (distinguishedState d ∘ brood) = _
  rw [← Measure.map_map (measurable_distinguishedState d) hb,
    hm, reproductionKernel_distinguished_state Q B hB.measurableSet_domain
      hB.measurable_density d s (hB.supported s.1 s.2)]

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
