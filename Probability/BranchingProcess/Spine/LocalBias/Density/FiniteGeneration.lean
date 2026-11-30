/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.BranchingProcess.Spine.LocalBias.Density.Basic
public import Probability.BranchingProcess.State.Observation.History
public import Probability.BranchingProcess.Spine.Tree.Observation.Path

/-!
# Finite-history density of an arbitrary local spinal bias

## Public declarations

* `ProbabilityTheory.BranchingProcess.Spine.LocalBias.treeKernel_finiteHistory`
  identifies the erased history law as `P(Hₙ∈dx).withDensity(totalWeight B n)`.
  It requires only the existing admissible local bias and countable child slots,
  not a harmonic function, offspring moment or global absolute continuity.

* `ProbabilityTheory.BranchingProcess.Spine.LocalBias.treeKernel_fixedAddress_measure`
  gives the joint observed-history and selected-address law `P(Hₙ∈dx) R_z(x)`.
* `ProbabilityTheory.BranchingProcess.Spine.LocalBias.lintegral_totalWeight`
  proves `E_P[totalWeight B n Hₙ]=1` for every finite generation.

This sums the unique fixed-address induction of `Density.Basic` over the
realized spine, following Zhan Shi, *Branching Random Walks* (2015),
Theorem 4.3, (4.11)–(4.13), DOI 10.1007/978-3-319-25372-5.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open MeasureTheory Combinatorics.Branching Finset Preorder
open scoped ENNReal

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

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
