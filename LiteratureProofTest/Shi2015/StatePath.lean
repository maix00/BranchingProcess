/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation
public import BranchProc.Probability.BranchingProcess.Spine.StateChain
public import BranchProc.Probability.Process.Markov.Trajectory
public import BranchProc.Probability.Kernel.IonescuTulcea.Map

open BranchProc

@[expose] public section

/-!
# Preserved harmonic state-path identification (advisory)

Zhan Shi, *Branching Random Walks*, Lecture Notes in Mathematics 2151,
Springer (2015), Theorem 4.4(ii), (4.10), pp. 35, 38–39,
DOI 10.1007/978-3-319-25372-5. Also compare the proof of the spine-increment
law following (5), p. 21 of the supplied Fudan *Branching random walk* notes
(Fall 2023, author unidentified).

Recovered from source checkout `3c27c695f1ea7eab898688c162aaad7eb6f32727`,
whose Lean subtree is public revision `4cd1eb6dc95a20baaf89ba581d7ca54fe1063938`.
Production now calls `LocalBias.treeKernel_statePath` after identifying its
selected-state projection with the native restricted Doob kernel.

## Preserved declarations

* `LiteratureProofTest.Shi2015.ae_treeKernel_statePath` identifies the observed
  harmonic spine with the realized ray.
* `LiteratureProofTest.Shi2015.treeKernel_statePath` retains the complete
  harmonic path-law argument: identify one-parent offspring observations,
  project a generation with one distinguished parent, and apply the generic
  trajectory-map identity, including the initial state.
* `LiteratureProofTest.Shi2015.statePath_isMarkovChain` derives its Markov law.

All source-specific support is private below, including the previous
Doob-marginal one-parent calculation and whole-generation projection. These
proofs do not call the new local-bias state-path or generation theorems.
The book's finite-history integral formula remains separately formalized by
the production many-to-one formula; this historical full-path implementation
is not asserted to be a literal transcription of each line of Shi's proof.
-/

namespace LiteratureProofTest.Shi2015
open _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.ProbabilityTheory.BranchingProcess _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Finset _root_.Preorder
open scoped _root_.ENNReal
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

/-- The actual distinguished offspring observation has the generic Doob transition. -/
private lemma reproductionKernel_distinguished_state {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (d s : {s // h s ≠ 0 ∧ h s ≠ ∞}) :
    (reproductionKernel Q h (Sum.inr s)).map (distinguishedState d) =
      eligibleStateKernel Q hh s := by
  classical
  let E := {s // h s ≠ 0 ∧ h s ≠ ∞}
  have hP : MeasurableSet {s | h s ≠ 0 ∧ h s ≠ ∞} :=
    (hh (MeasurableSet.singleton 0).compl).inter
      (hh (MeasurableSet.singleton ∞).compl)
  have he : MeasurableEmbedding (fun a : E => some a.1) :=
    measurableEmbedding_option_some.comp (MeasurableEmbedding.subtype_coe hP)
  apply he.map_injective
  rw [reproductionKernel_distinguished Q hh,
    Measure.map_map (measurable_distinguishedState d)
      (Step.distinguishChild_measurable hP),
    Measure.map_map he.measurable ((measurable_distinguishedState d).comp
      (Step.distinguishChild_measurable hP))]
  have hsel := ae_biasedFamilyChild_eligible Q hh s.1
        ((ae_lt_top (Measurable.tsum (fun i =>
          (measurable_option_elim 0 hh).comp (measurable_pi_apply i)))
          ((harmonic s.1 s.2.1 s.2.2).trans_ne s.2.2)).mono (fun _ ht => ht.ne))
  have hobs : (fun p : Step ι S × ι =>
      some ((distinguishedState d
        (Step.distinguishChild
          (fun s => h s ≠ 0 ∧ h s ≠ ∞) p.1 p.2)).1)) =ᵐ[biasedFamilyChild Q h s]
      fun p => p.1 p.2 := by
    filter_upwards [hsel] with p hp
    obtain ⟨v, hv, hz, ht⟩ := hp
    have hd : distinguishedState d (Step.distinguishChild
        (fun s => h s ≠ 0 ∧ h s ≠ ∞) p.1 p.2) = (⟨v, hz, ht⟩ : E) := by
      apply distinguishedState_eq d _ p.2 _
        (Step.distinguishChild_selected _ _ _ hv ⟨hz, ht⟩)
      intro j hji
      rw [Step.distinguishChild_other _ _ _ _ hji]
      cases p.1 j <;> simp
    simp [hd, hv]
  change (biasedFamilyChild Q h s).map (fun p => some ((distinguishedState d
    (Step.distinguishChild
      (fun s => h s ≠ 0 ∧ h s ≠ ∞) p.1 p.2)).1)) = _
  rw [Measure.map_congr hobs]
  have hr := eligibleStateKernel_map Q hh harmonic s
  have hr' := congrArg (Measure.map (some : S → Option S)) hr
  rw [Measure.map_map measurable_option_some measurable_subtype_coe] at hr'
  rw [show (eligibleStateKernel Q hh s).map (fun a => some a.1) =
    (spineChildKernel Q h s).map some from hr']
  rw [spineChildKernel, Kernel.comapRight_apply,
    measurableEmbedding_option_some.map_comap,
    Kernel.map_apply _ (measurable_from_prod_countable_left
      (fun i => measurable_pi_apply i))]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (measurable_from_prod_countable_left
    (fun i => measurable_pi_apply i)).aemeasurable
    measurableEmbedding_option_some.measurableSet_range).mpr
  filter_upwards [hsel] with p hp
  obtain ⟨v, hv, _, _⟩ := hp
  exact ⟨v, hv.symm⟩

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
    {h : S → ℝ≥0∞} (o : Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}))
    (hn : o.any Sum.isRight ≠ true) :
    ∀ᵐ ξ ∂Kernel.optionElim (Measure.dirac (fun _ : ι => none))
      (reproductionKernel Q h) o, ∀ j, (ξ j).any Sum.isRight ≠ true := by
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

private lemma generationKernel_distinguished_state (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (d : {s // h s ≠ 0 ∧ h s ≠ ∞}) (n : ℕ)
    (x : (Unit × (Fin n → ι)) → Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}))
    (p : Unit × (Fin n → ι)) (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    (hp : x p = some (Sum.inr s))
    (ho : ∀ q, q ≠ p → (x q).any Sum.isRight ≠ true) :
    letI := reproductionKernel_isMarkovKernel Q hh harmonic
    (State.generationKernel (reproductionKernel Q h) n x).map (distinguishedState d) =
      eligibleStateKernel Q hh s := by
  let := reproductionKernel_isMarkovKernel Q hh harmonic
  let E := S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}
  let brood (y : (Unit × (Fin (n + 1) → ι)) → Option E) (j : ι) :=
    y (p.1, Fin.snoc p.2 j)
  have hb : Measurable brood := by fun_prop
  have hm : (State.generationKernel (reproductionKernel Q h) n x).map brood =
      reproductionKernel Q h (Sum.inr s) := by
    rw [State.generationKernel_childFamily, hp, Kernel.optionElim_some]
  have huniq : ∀ᵐ ξ ∂reproductionKernel Q h (Sum.inr s),
      ∃! j, (ξ j).any Sum.isRight = true := by
    have hP : MeasurableSet {s | h s ≠ 0 ∧ h s ≠ ∞} :=
      (hh (MeasurableSet.singleton 0).compl).inter
        (hh (MeasurableSet.singleton ∞).compl)
    rw [reproductionKernel_distinguished Q hh]
    apply (ae_map_iff (Step.distinguishChild_measurable hP).aemeasurable
      measurableSet_unique_distinguished).mpr
    filter_upwards [ae_biasedFamilyChild_eligible Q hh s.1
        ((ae_lt_top (Measurable.tsum (fun i =>
          (measurable_option_elim 0 hh).comp (measurable_pi_apply i)))
          ((harmonic s.1 s.2.1 s.2.2).trans_ne s.2.2)).mono (fun _ ht => ht.ne))] with z hz
    obtain ⟨v, hv, hzero, htop⟩ := hz
    have hu := Step.distinguishChild_unique (fun s => h s ≠ 0 ∧ h s ≠ ∞)
      z.1 z.2 hv ⟨hzero, htop⟩
    convert hu using 1
    ext j
    cases he : Step.distinguishChild (fun s => h s ≠ 0 ∧ h s ≠ ∞) z.1 z.2 j with
    | none => simp
    | some a => cases a <;> simp
  rw [← hm] at huniq
  have hu := ae_of_ae_map hb.aemeasurable huniq
  have hn : ∀ᵐ y ∂State.generationKernel (reproductionKernel Q h) n x,
      ∀ q, q ≠ p → ∀ j, (y (q.1, Fin.snoc q.2 j)).any Sum.isRight ≠ true := by
    apply ae_all_iff.mpr
    intro q
    by_cases hqp : q = p
    · filter_upwards [] with y
      intro hne
      exact False.elim (hne hqp)
    · have hhq := ae_normal_children Q (x q) (ho q hqp)
      rw [← State.generationKernel_childFamily (reproductionKernel Q h) n x q] at hhq
      have hq := ae_of_ae_map
        (show Measurable (fun next : (Unit × (Fin (n + 1) → ι)) → Option E =>
          fun j => next (q.1, Fin.snoc q.2 j)) from by fun_prop).aemeasurable hhq
      filter_upwards [hq] with y hy
      intro _
      exact hy
  have heq : distinguishedState d =ᵐ[State.generationKernel (reproductionKernel Q h) n x]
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
  change (State.generationKernel (reproductionKernel Q h) n x).map
    (distinguishedState d ∘ brood) = _
  rw [← Measure.map_map (measurable_distinguishedState d) hb,
    hm, reproductionKernel_distinguished_state Q hh harmonic d s]

private lemma ae_pathKernel_unique_distinguished (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞}) :
    letI := reproductionKernel_isMarkovKernel Q hh harmonic
    ∀ᵐ x ∂State.pathKernel (reproductionKernel Q h) (some (Sum.inr s)),
      ∀ n, ∃! p : Unit × (Fin n → ι), (x n p).any Sum.isRight = true := by
  let := reproductionKernel_isMarkovKernel Q hh harmonic
  have hG : MeasurableSet {x : Π n : ℕ,
      (Unit × (Fin n → ι)) → Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}) |
      ∀ n, ∃! p, (x n p).any Sum.isRight = true} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_unique_distinguished.preimage (measurable_pi_apply n)
  rw [← State.treeKernel_generations (reproductionKernel Q h) (some (Sum.inr s))]
  apply (ae_map_iff
    (show Measurable (fun t : List ι → Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}) =>
      fun n (p : Unit × (Fin n → ι)) => t (List.ofFn p.2)) from by fun_prop).aemeasurable hG).mpr
  filter_upwards [ae_treeKernel_unique_spine Q hh harmonic s] with t ht
  obtain ⟨f, ⟨hf, hcarrier⟩, _⟩ := ht
  exact fun n => existsUnique_distinguished_generation t f hf hcarrier n

/-- The observed states are exactly those on the actual unique realized ray. -/
theorem ae_treeKernel_statePath (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (d s : {s // h s ≠ 0 ∧ h s ≠ ∞}) :
    ∀ᵐ t ∂treeKernel Q hh harmonic (some (Sum.inr s)),
      ∃! f, IsRay (distinguishedNodes t) f ∧
        distinguishedNodes t = Set.range (lineagePrefix f) ∧
        ∀ n, t (lineagePrefix f n) = some (Sum.inr (statePath d t n)) := by
  filter_upwards [ae_treeKernel_unique_spine Q hh harmonic s] with t ht
  obtain ⟨f, ⟨hf, hc⟩, hu⟩ := ht
  exact ⟨f, ⟨hf, hc, statePath_eq_of_isRay d t f hf hc⟩,
    fun g hg => hu g ⟨hg.1, hg.2.1⟩⟩

/-- Reading the realized spine gives the complete canonical Doob-chain path law. -/
theorem treeKernel_statePath (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (d s : {s // h s ≠ 0 ∧ h s ≠ ∞}) :
    letI := eligibleStateKernel_isMarkovKernel Q hh harmonic
    (treeKernel Q hh harmonic (some (Sum.inr s))).map (statePath d) =
      Kernel.traj (X := fun _ => {s // h s ≠ 0 ∧ h s ≠ ∞})
        (Kernel.historyKernel (eligibleStateKernel Q hh)) 0 (fun _ => s) := by
  let := eligibleStateKernel_isMarkovKernel Q hh harmonic
  let := reproductionKernel_isMarkovKernel Q hh harmonic
  let E := S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}
  let P := State.pathKernel (reproductionKernel Q h) (some (Sum.inr s))
  have hgood := ae_pathKernel_unique_distinguished Q hh harmonic s
  have hstep : ∀ n, ∀ᵐ history ∂P.map (frestrictLe n),
      (State.generationHistoryKernel (reproductionKernel Q h) n history).map
        (distinguishedState d) =
      Kernel.historyKernel (eligibleStateKernel Q hh) n
        (fun k => distinguishedState d (history k)) := by
    intro n
    have hG : MeasurableSet {history : Π k : Iic n,
        (Unit × (Fin k.1 → ι)) → Option E |
        ∃! p, (history ⟨n, by simp⟩ p).any Sum.isRight = true} :=
      measurableSet_unique_distinguished.preimage (measurable_pi_apply _)
    have hg : ∀ᵐ history ∂P.map (frestrictLe n),
        ∃! p, (history ⟨n, by simp⟩ p).any Sum.isRight = true :=
      (ae_map_iff (measurable_frestrictLe n).aemeasurable hG).mpr
        (hgood.mono fun x hx => hx n)
    filter_upwards [hg] with history ht
    obtain ⟨p, hp, hu⟩ := ht
    obtain ⟨v, hv⟩ : ∃ v, history ⟨n, by simp⟩ p = some (Sum.inr v) := by
      cases he : history ⟨n, by simp⟩ p with
      | none => simp [he] at hp
      | some a => cases a with
        | inl a => simp [he] at hp
        | inr v => exact ⟨v, rfl⟩
    have ho : ∀ q, q ≠ p → (history ⟨n, by simp⟩ q).any Sum.isRight ≠ true :=
      fun q hqp hq => hqp (hu q hq)
    have hread := distinguishedState_eq d (history ⟨n, by simp⟩) p v hv ho
    change (State.generationKernel (reproductionKernel Q h) n
      (history ⟨n, by simp⟩)).map (distinguishedState d) =
        eligibleStateKernel Q hh (distinguishedState d (history ⟨n, by simp⟩))
    rw [hread]
    exact generationKernel_distinguished_state Q hh harmonic d n _ p v hv ho
  have hpath := Kernel.map_eq_trajMeasure
    (X := fun n => (Unit × (Fin n → ι)) → Option E)
    (Y := fun _ => {s // h s ≠ 0 ∧ h s ≠ ∞}) id monotone_id
    (State.generationHistoryKernel (Root := Unit) (reproductionKernel Q h))
    (Kernel.historyKernel (eligibleStateKernel Q hh)) P
    (fun _ => distinguishedState d) (fun _ => measurable_distinguishedState d)
    hstep (fun n => State.pathKernel_oneStep _ _ n)
  have hroot : distinguishedState d
      (fun _ : Unit × (Fin 0 → ι) => (some (Sum.inr s) : Option E)) = s := by
    apply distinguishedState_eq d _ ((), fun i : Fin 0 => i.elim0) s rfl
    intro j hj
    exact False.elim (hj (Subsingleton.elim _ _))
  change P.map (fun x n => distinguishedState d (x n)) =
    Kernel.trajMeasure ((P.map (fun x => x 0)).map (distinguishedState d))
      (Kernel.historyKernel (eligibleStateKernel Q hh)) at hpath
  have hinit := State.pathKernel_initial (reproductionKernel Q h) (some (Sum.inr s))
  rw [hinit, Measure.map_dirac' (measurable_distinguishedState d),
    hroot] at hpath
  have htree := State.treeKernel_generations (reproductionKernel Q h) (some (Sum.inr s))
  have hobs := congrArg (Measure.map (fun x n => distinguishedState d (x n))) htree
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hobs
  change (treeKernel Q hh harmonic (some (Sum.inr s))).map (statePath d) = _ at hobs
  rw [hobs, hpath, Kernel.trajMeasure, Measure.map_dirac' (by fun_prop),
    Measure.dirac_bind (Kernel.measurable _)]
  rfl

/-- The identified path law satisfies the generic Doob-chain Markov property. -/
theorem statePath_isMarkovChain (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (d s : {s // h s ≠ 0 ∧ h s ≠ ∞}) :
    letI := eligibleStateKernel_isMarkovKernel Q hh harmonic
    IsMarkovChain (fun n (x : ℕ → {s // h s ≠ 0 ∧ h s ≠ ∞}) => x n)
      Filtration.piLE ((treeKernel Q hh harmonic (some (Sum.inr s))).map (statePath d))
      (eligibleStateKernel Q hh) := by
  let := eligibleStateKernel_isMarkovKernel Q hh harmonic
  simpa only [← treeKernel_statePath Q hh harmonic d s] using
    isMarkovChain_traj_historyKernel (eligibleStateKernel Q hh) s

end LiteratureProofTest.Shi2015

#print axioms LiteratureProofTest.Shi2015.ae_treeKernel_statePath
#print axioms LiteratureProofTest.Shi2015.treeKernel_statePath
#print axioms LiteratureProofTest.Shi2015.statePath_isMarkovChain
