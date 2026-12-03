/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.Basic
public import BranchProc.Probability.BranchingProcess.State.Observation.History
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation.Path

namespace BranchProc

/-!
# Finite-history density of an arbitrary local spinal bias

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.treeKernel_finiteHistory`
  identifies the erased history law as `P(Hₙ∈dx).withDensity(totalWeight B n)`.
  It requires only the existing admissible local bias and countable child slots,
  not a harmonic function, offspring moment or global absolute continuity.

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.treeKernel_fixedAddress_measure`
  gives the joint observed-history and selected-address law `P(Hₙ∈dx) R_z(x)`.
* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_totalWeight`
  proves `E_P[totalWeight B n Hₙ]=1` for every finite generation.
* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_totalWeight_le_one`
  extends the upper bound to arbitrary root states, including absent and
  ineligible roots, without a measurable-singleton condition on states.
* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_biasedTree_addressWeight_supported`
  transports nonzero-address endpoint support to the actual biased tagged tree,
  simultaneously over all addresses, using only finite-history absolute continuity.

This sums the unique fixed-address induction of `Density.Basic` over the
realized spine, following Zhan Shi, *Branching Random Walks* (2015),
Theorem 4.3, (4.11)–(4.13), DOI 10.1007/978-3-319-25372-5.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.Finset _root_.Preorder
open scoped _root_.ENNReal

/-- Forgetting the distinguished address sums its local product densities. -/
theorem treeKernel_finiteHistory {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q)
    (s : B.domain) (n : ℕ) :
    (treeKernel Q B hB (some (Sum.inr s))).map
      (fun t (k : Iic n) (p : Unit × (Fin k.1 → ι)) =>
        (t (List.ofFn p.2)).map (Sum.elim id Subtype.val)) =
    ((State.treeKernel Q (some s.1)).map
      (fun t (k : Iic n) (p : Unit × (Fin k.1 → ι)) => t (List.ofFn p.2))).withDensity
        (totalWeight B n) := by
  classical
  let E := S ⊕ B.domain
  have he : Measurable (fun t : List ι → Option E =>
      fun k : Iic n => fun p : Unit × (Fin k.1 → ι) =>
        (t (List.ofFn p.2)).map (Sum.elim id Subtype.val)) := by
    have hm : Measurable (fun o : Option E => o.map (Sum.elim id Subtype.val)) :=
      measurable_option_map (measurable_id.sumElim measurable_subtype_coe)
    fun_prop
  have ht : Measurable (fun t : List ι → Option S =>
      fun k : Iic n => fun p : Unit × (Fin k.1 → ι) => t (List.ofFn p.2)) := by fun_prop
  have htag : Measurable (fun o : Option E => o.any Sum.isRight) :=
    measurable_option_elim false (measurable_const.sumElim measurable_const)
  apply Measure.ext_of_lintegral
  intro g hg
  have hWg : Measurable (fun x : Π k : Iic n,
      (Unit × (Fin k.1 → ι)) → Option S => totalWeight B n x * g x) :=
    (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n).mul hg
  rw [lintegral_map hg he, lintegral_withDensity_eq_lintegral_mul _
    (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n) hg]
  simp only [Pi.mul_apply]
  rw [lintegral_map hWg ht]
  have hG (z : Fin n → ι) : Measurable (fun t : List ι → Option E =>
      if (t (List.ofFn z)).any Sum.isRight = true then
        g (fun k p => (t (List.ofFn p.2)).map (Sum.elim id Subtype.val)) else 0) :=
    (hg.comp he).ite ((MeasurableSet.singleton true).preimage
      (htag.comp (measurable_pi_apply _))) measurable_const
  calc
    _ = ∫⁻ t, ∑' z : Fin n → ι,
        (if (t (List.ofFn z)).any Sum.isRight = true then
          g (fun k p => (t (List.ofFn p.2)).map (Sum.elim id Subtype.val)) else 0)
        ∂treeKernel Q B hB (some (Sum.inr s)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_treeKernel_unique_spine Q B hB s] with t hgood
      obtain ⟨f, ⟨hf, hc⟩, _⟩ := hgood
      obtain ⟨p, hp, hu⟩ := existsUnique_distinguished_generation t f hf hc n
      symm
      rw [tsum_eq_single p.2]
      · simp only [ite_eq_left hp]
      · intro z hzp
        have hz : (t (List.ofFn z)).any Sum.isRight ≠ true := by
          intro hz
          exact hzp (congrArg Prod.snd (hu ((), z) hz))
        exact ite_eq_right hz
    _ = ∑' z : Fin n → ι, ∫⁻ t,
        (if (t (List.ofFn z)).any Sum.isRight = true then
          g (fun k p => (t (List.ofFn p.2)).map (Sum.elim id Subtype.val)) else 0)
        ∂treeKernel Q B hB (some (Sum.inr s)) :=
      lintegral_tsum (fun z => (hG z).aemeasurable)
    _ = ∑' z : Fin n → ι, ∫⁻ t,
        addressWeight B n z (fun k p => t (List.ofFn p.2)) *
          g (fun k p => t (List.ofFn p.2)) ∂State.treeKernel Q (some s.1) := by
      apply tsum_congr
      intro z
      exact lintegral_treeKernel_fixedAddress Q B hB s n z hg
    _ = _ := by
      have hprod (z : Fin n → ι) : Measurable (fun t : List ι → Option S =>
          addressWeight B n z (fun k p => t (List.ofFn p.2)) *
            g (fun k p => t (List.ofFn p.2))) :=
        ((measurable_addressWeight B hB.measurableSet_domain hB.measurable_density n z).comp ht).mul (hg.comp ht)
      rw [← lintegral_tsum (fun z => (hprod z).aemeasurable)]
      apply lintegral_congr
      intro t
      exact ENNReal.tsum_mul_right


/-- The joint finite-history law on a fixed terminal-spine event (Shi (4.12)). -/
theorem treeKernel_fixedAddress_measure {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q)
    (s : B.domain) (n : ℕ) (z : Fin n → ι) :
    ((treeKernel Q B hB (some (Sum.inr s))).restrict
      {t | (t (List.ofFn z)).any Sum.isRight = true}).map
      (fun t (k : Iic n) (p : Unit × (Fin k.1 → ι)) =>
        (t (List.ofFn p.2)).map (Sum.elim id Subtype.val)) =
    ((State.treeKernel Q (some s.1)).map
      (fun t (k : Iic n) (p : Unit × (Fin k.1 → ι)) => t (List.ofFn p.2))).withDensity
        (addressWeight B n z) := by
  let E := S ⊕ B.domain
  have he : Measurable (fun t : List ι → Option E =>
      fun k : Iic n => fun p : Unit × (Fin k.1 → ι) =>
        (t (List.ofFn p.2)).map (Sum.elim id Subtype.val)) := by
    have hm : Measurable (fun o : Option E => o.map (Sum.elim id Subtype.val)) :=
      measurable_option_map (measurable_id.sumElim measurable_subtype_coe)
    fun_prop
  have ht : Measurable (fun t : List ι → Option S =>
      fun k : Iic n => fun p : Unit × (Fin k.1 → ι) => t (List.ofFn p.2)) := by fun_prop
  have htag : Measurable (fun o : Option E => o.any Sum.isRight) :=
    measurable_option_elim false (measurable_const.sumElim measurable_const)
  have hA : MeasurableSet {t : List ι → Option E |
      (t (List.ofFn z)).any Sum.isRight = true} :=
    (MeasurableSet.singleton true).preimage (htag.comp (measurable_pi_apply _))
  apply Measure.ext_of_lintegral
  intro g hg
  have hWg : Measurable (fun x : Π k : Iic n,
      (Unit × (Fin k.1 → ι)) → Option S => addressWeight B n z x * g x) :=
    (measurable_addressWeight B hB.measurableSet_domain hB.measurable_density n z).mul hg
  rw [lintegral_map hg he, ← lintegral_indicator hA,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_addressWeight B hB.measurableSet_domain hB.measurable_density n z) hg]
  simp only [Pi.mul_apply, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [lintegral_map hWg ht]
  exact lintegral_treeKernel_fixedAddress Q B hB s n z hg

/-- The finite-generation tree density has expectation one (normalization in Shi Lemma 4.1). -/
theorem lintegral_totalWeight {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q)
    (s : B.domain) (n : ℕ) :
    (∫⁻ t, totalWeight B n (fun _k p => t (List.ofFn p.2))
      ∂State.treeKernel Q (some s.1)) = 1 := by
  let E := S ⊕ B.domain
  have he : Measurable (fun t : List ι → Option E =>
      fun k : Iic n => fun p : Unit × (Fin k.1 → ι) =>
        (t (List.ofFn p.2)).map (Sum.elim id Subtype.val)) := by
    have hm : Measurable (fun o : Option E => o.map (Sum.elim id Subtype.val)) :=
      measurable_option_map (measurable_id.sumElim measurable_subtype_coe)
    fun_prop
  have ht : Measurable (fun t : List ι → Option S =>
      fun k : Iic n => fun p : Unit × (Fin k.1 → ι) => t (List.ofFn p.2)) := by fun_prop
  rw [← lintegral_map (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n) ht]
  have hl := congrArg (fun μ => ∫⁻ _x, (1 : ℝ≥0∞) ∂μ)
    (treeKernel_finiteHistory Q B hB s n)
  rw [lintegral_map measurable_const he,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n) measurable_const] at hl
  simpa only [Pi.mul_apply, mul_one, lintegral_const, measure_univ] using hl.symm


private lemma addressWeight_zero_of_root_not_eligible {S α : Type*}
    (B : LocalBias S α) (t : List α → Option S)
    (ht : ∀ s ∈ B.domain, t [] ≠ some s) (n : ℕ) (z : Fin (n+1) → α) :
    addressWeight B (n+1) z (State.treeHistory (n+1) t) = 0 := by
  induction n with
  | zero =>
    simp only [addressWeight, State.treeHistory, List.ofFn_zero, one_mul]
    cases he : t [] with
    | none => simp [stepWeight]
    | some s =>
      have hs : s ∉ B.domain := fun h => ht s h he
      simp [stepWeight, hs]
  | succ n ih =>
    change addressWeight B (n+1) (Fin.init z) (State.treeHistory (n+1) t) * _ = 0
    rw [ih, zero_mul]

/-- Starting outside the eligible domain kills every positive-generation
weight. Thus original-law continuation mass has mean at most one from any
optional state, not just an eligible present one. -/
theorem lintegral_totalWeight_le_one {S α : Type*} [MeasurableSpace S]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (o : Option S) (n : ℕ) :
    (∫⁻ t, totalWeight B n (State.treeHistory n t) ∂State.treeKernel Q o) ≤ 1 := by
  classical
  cases n with
  | zero => simp [totalWeight, addressWeight]
  | succ n =>
    by_cases ho : ∃ s ∈ B.domain, o = some s
    · obtain ⟨s, hs, rfl⟩ := ho
      exact le_of_eq (lintegral_totalWeight Q B hB ⟨s, hs⟩ (n+1))
    · have hm : MeasurableSet {v : Option S | ¬∃ s ∈ B.domain, v = some s} := by
        convert (measurableSet_option_some_image hB.measurableSet_domain).compl using 1
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image]
        simp only [eq_comm]
      have hroot : ∀ᵐ t ∂State.treeKernel Q o, ¬∃ s ∈ B.domain, t [] = some s := by
        have ha := (ae_dirac_iff hm).mpr ho
        rw [← State.treeKernel_root Q o] at ha
        exact ae_of_ae_map (measurable_pi_apply []).aemeasurable ha
      have hz : (fun t => totalWeight B (n+1) (State.treeHistory (n+1) t))
          =ᵐ[State.treeKernel Q o] 0 := by
        filter_upwards [hroot] with t ht
        change (∑' z, addressWeight B (n+1) z (State.treeHistory (n+1) t)) = 0
        apply tsum_eq_zero_iff.mpr
        intro z
        apply addressWeight_zero_of_root_not_eligible B t
        intro s hs he
        exact ht ⟨s, hs, he⟩
      rw [lintegral_congr_ae hz]
      simp


set_option backward.isDefEq.respectTransparency false in
/-- Local absolute continuity transports original address support to the
actual biased tree, simultaneously at all addresses. Global absolute
continuity and uniform integrability are not required. -/
theorem ae_biasedTree_addressWeight_supported {S α : Type*} [MeasurableSpace S]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (Q : Kernel S (Step α S)) [IsMarkovKernel Q]
    (B : LocalBias S α) (hB : B.IsAdmissible Q) (s : B.domain) :
    ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)), ∀ n (z : Fin n → α),
      addressWeight B n z (State.treeHistory n
        (fun u => (t u).map (Sum.elim id Subtype.val))) ≠ 0 →
      ∃ v, t (List.ofFn z) = some v ∧ Sum.elim id Subtype.val v ∈ B.domain := by
  classical
  simp only [ae_all_iff]
  intro n z
  let E := Set.range (some ∘ (Subtype.val : B.domain → S))
  have hE : MeasurableSet E := (measurableEmbedding_option_some.comp
    (MeasurableEmbedding.subtype_coe hB.measurableSet_domain)).measurableSet_range
  let A := {x : Π k : Iic n, (Unit × (Fin k.1 → α)) → Option S |
    addressWeight B n z x = 0 ∨ x ⟨n, by simp⟩ ((),z) ∈ E}
  have hA : MeasurableSet A :=
    ((measurable_addressWeight B hB.measurableSet_domain hB.measurable_density n z)
      (measurableSet_singleton 0)).union
      (hE.preimage ((measurable_pi_apply _).comp (measurable_pi_apply _)))
  have ht : Measurable (State.treeHistory (S := S) (ι := α) n) := State.measurable_treeHistory n
  have ha : ∀ᵐ x ∂(State.treeKernel Q (some s.1)).map (State.treeHistory n), x ∈ A := by
    apply (ae_map_iff ht.aemeasurable hA).mpr
    filter_upwards [ae_addressWeight_supported Q B hB s n z] with t ht
    by_cases hz : addressWeight B n z (State.treeHistory n t) = 0
    · exact Or.inl hz
    · obtain ⟨v,hv,hD⟩ := ht hz
      exact Or.inr (show t (List.ofFn z) ∈ E from ⟨⟨v,hD⟩,hv.symm⟩)
  have hb := (withDensity_absolutelyContinuous
    ((State.treeKernel Q (some s.1)).map (State.treeHistory n)) (totalWeight B n)).ae_le ha
  change ∀ᵐ x ∂(((State.treeKernel Q (some s.1)).map
    (fun t : List α → Option S => fun k : Iic n =>
      fun p : Unit × (Fin k.1 → α) => t (List.ofFn p.2))).withDensity (totalWeight B n)), x ∈ A at hb
  rw [← treeKernel_finiteHistory Q B hB s n] at hb
  have he : Measurable (fun t : List α → Option (S ⊕ B.domain) =>
      fun k : Iic n => fun p : Unit × (Fin k.1 → α) =>
        (t (List.ofFn p.2)).map (Sum.elim id Subtype.val)) := by
    have hm := measurable_option_map
      (show Measurable (Sum.elim id (Subtype.val : B.domain → S)) from
        measurable_id.sumElim measurable_subtype_coe)
    fun_prop
  filter_upwards [ae_of_ae_map he.aemeasurable hb] with t ht hz
  obtain ⟨v,hv⟩ := ht.resolve_left hz
  change some v.1 = (t (List.ofFn z)).map (Sum.elim id Subtype.val) at hv
  cases hstate : t (List.ofFn z) with
  | none => simp [hstate] at hv
  | some a =>
    refine ⟨a,rfl,?_⟩
    rw [hstate] at hv
    have heq : v.1 = Sum.elim id Subtype.val a := Option.some.inj hv
    exact heq ▸ v.2

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
