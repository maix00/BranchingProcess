/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.FiniteGeneration
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Observation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym

namespace BranchProc

/-!
# Conditional spine location for a general local bias

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `condLExp_treeKernel_fixedAddress` gives `P̂(wₙ=z | Hₙ)=R_z(Hₙ)/Mₙ(Hₙ)`,
  where `R_z` is the product of the local family-dependent factors and `Mₙ`
  is their sum over generation `n`. `Hₙ` observes the entire erased finite tree.
* `condLExp_treeKernel_spinePrefix` uses the actual measurable spine address
  instead of its almost-surely equivalent distinguished-role event.
* `ae_treeKernel_totalWeight` proves `0 < Mₙ(Hₙ) < ∞` under the biased law.

These generalize Zhan Shi, *Branching Random Walks* (2015), Theorem 4.4(i),
(4.9), pp. 34–35, DOI 10.1007/978-3-319-25372-5. The only branching
hypotheses are those constructing the existing admissible local bias; no
harmonic function, finite offspring mean, second moment or global AC is added.
The proof is the same finite-history density argument, using native `rnDeriv_map`
and `rnDeriv_withDensity`; it constructs no second conditional law.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.Finset _root_.Preorder
open scoped _root_.ENNReal

/-- Shi Theorem 4.4(i), (4.9), conditioned on the full untyped finite tree. -/
theorem condLExp_treeKernel_fixedAddress {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q)
    (s : B.domain) (n : ℕ) (z : Fin n → ι) :
    let P := treeKernel Q B hB (some (Sum.inr s))
    P⁻[(fun t => if (t (List.ofFn z)).any Sum.isRight = true then 1 else 0) |
      MeasurableSpace.comap (untypedHistory Subtype.val n) inferInstance] =ᵐ[P]
      fun t => addressWeight B n z (untypedHistory Subtype.val n t) /
        totalWeight B n (untypedHistory Subtype.val n t) := by
  let P := treeKernel Q B hB (some (Sum.inr s))
  let H := untypedHistory (ι := ι) (T := B.domain) Subtype.val n
  let μ := (State.treeKernel Q (some s.1)).map
    (fun t (k : Iic n) (p : Unit × (Fin k.1 → ι)) => t (List.ofFn p.2))
  let ν := P.map H
  let A := {t : List ι → Option (S ⊕ B.domain) |
    (t (List.ofFn z)).any Sum.isRight = true}
  have hH : Measurable H := measurable_untypedHistory measurable_subtype_coe n
  have ht : Measurable (fun t : List ι → Option S =>
      fun k : Iic n => fun p : Unit × (Fin k.1 → ι) => t (List.ofFn p.2)) := by fun_prop
  have hM : Measurable (totalWeight (ι := ι) B n) := measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n
  have hw : Measurable (addressWeight B n z) := measurable_addressWeight B hB.measurableSet_domain hB.measurable_density n z
  have hratio : Measurable (fun x => addressWeight B n z x / totalWeight B n x) := hw.div hM
  have htag : Measurable (fun o : Option (S ⊕ B.domain) =>
      o.any Sum.isRight) := measurable_option_elim false
        (measurable_const.sumElim measurable_const)
  have hA : MeasurableSet A := (MeasurableSet.singleton true).preimage
    (htag.comp (measurable_pi_apply _))
  have hlaw : ν = μ.withDensity (totalWeight B n) :=
    treeKernel_finiteHistory Q B hB s n
  have hfixed : (P.restrict A).map H = μ.withDensity (addressWeight B n z) :=
    treeKernel_fixedAddress_measure Q B hB s n z
  have hmass : (∫⁻ x, totalWeight B n x ∂μ) = 1 := by
    rw [lintegral_map hM ht]
    exact lintegral_totalWeight Q B hB s n
  have hfinite : ∀ᵐ x ∂μ, totalWeight B n x ≠ ∞ :=
    (ae_lt_top hM (hmass.trans_ne (by simp))).mono (fun _ hx => hx.ne)
  have hcancel : (fun x => totalWeight B n x *
      (addressWeight B n z x / totalWeight B n x)) =ᵐ[μ] addressWeight B n z := by
    filter_upwards [hfinite] with x hx
    by_cases hzero : totalWeight B n x = 0
    · have hwzero : addressWeight B n z x = 0 := le_antisymm
        (hzero ▸ le_tsum (fun u => addressWeight B n u x) z) bot_le
      simp only [hzero, hwzero, zero_mul]
    · exact ENNReal.mul_div_cancel hzero hx
  have hdensity : ν.withDensity (fun x => addressWeight B n z x / totalWeight B n x) =
      (P.restrict A).map H := by
    rw [hlaw, ← withDensity_mul μ hM hratio, hfixed]
    exact withDensity_congr_ae hcancel
  have hRn : ((P.restrict A).map H).rnDeriv ν =ᵐ[ν]
      (fun x => addressWeight B n z x / totalWeight B n x) := by
    rw [← hdensity]
    exact Measure.rnDeriv_withDensity ν hratio
  have hmap := rnDeriv_map (Measure.absolutelyContinuous_restrict (μ := P) (s := A)) hH
  have hself := Measure.rnDeriv_restrict_self P hA
  have hconditional := condLExp_congr_ae
    (mΩ := MeasurableSpace.comap H inferInstance) hself
  have hindicator : A.indicator (1 : (List ι →
      Option (S ⊕ B.domain)) → ℝ≥0∞) =
      (fun t => if (t (List.ofFn z)).any Sum.isRight = true then 1 else 0) := by
    funext t
    by_cases ht : (t (List.ofFn z)).any Sum.isRight = true <;> simp [A, ht]
  rw [hindicator] at hconditional
  exact (hmap.trans hconditional).symm.trans (ae_of_ae_map hH.aemeasurable hRn)

/-- The denominator in Shi (4.9) is positive and finite under the changed tree law. -/
theorem ae_treeKernel_totalWeight {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q)
    (s : B.domain) (n : ℕ) :
    ∀ᵐ t ∂treeKernel Q B hB (some (Sum.inr s)),
      totalWeight B n (untypedHistory Subtype.val n t) ≠ 0 ∧
        totalWeight B n (untypedHistory Subtype.val n t) ≠ ∞ := by
  let μ := (State.treeKernel Q (some s.1)).map
    (fun t (k : Iic n) (p : Unit × (Fin k.1 → ι)) => t (List.ofFn p.2))
  have hM : Measurable (totalWeight (ι := ι) B n) := measurable_totalWeight B hB.measurableSet_domain hB.measurable_density n
  have ht : Measurable (fun t : List ι → Option S =>
      fun k : Iic n => fun p : Unit × (Fin k.1 → ι) => t (List.ofFn p.2)) := by fun_prop
  have hmass : (∫⁻ x, totalWeight B n x ∂μ) = 1 := by
    rw [lintegral_map hM ht]
    exact lintegral_totalWeight Q B hB s n
  have hf : ∀ᵐ x ∂μ, totalWeight B n x ≠ ∞ :=
    (ae_lt_top hM (hmass.trans_ne (by simp))).mono (fun _ hx => hx.ne)
  have ha : ∀ᵐ x ∂μ.withDensity (totalWeight B n),
      totalWeight B n x ≠ 0 ∧ totalWeight B n x ≠ ∞ := by
    apply (ae_withDensity_iff hM).mpr
    filter_upwards [hf] with x hx hpos
    exact ⟨hpos, hx⟩
  have hlaw := treeKernel_finiteHistory Q B hB s n
  change (treeKernel Q B hB (some (Sum.inr s))).map (untypedHistory Subtype.val n) =
    μ.withDensity (totalWeight B n) at hlaw
  rw [← hlaw] at ha
  exact ae_of_ae_map (measurable_untypedHistory measurable_subtype_coe n).aemeasurable ha

/-- Shi (4.9), written with the measurable prefix of the actual realized spine. -/
theorem condLExp_treeKernel_spinePrefix {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q)
    (s : B.domain) (defaultChild : ι) (n : ℕ) (z : Fin n → ι) :
    let P := treeKernel Q B hB (some (Sum.inr s))
    P⁻[(fun t => if spinePrefix defaultChild t n = z then 1 else 0) |
      MeasurableSpace.comap (untypedHistory Subtype.val n) inferInstance] =ᵐ[P]
      fun t => addressWeight B n z (untypedHistory Subtype.val n t) /
        totalWeight B n (untypedHistory Subtype.val n t) := by
  classical
  have he : (fun t => if spinePrefix defaultChild t n = z then (1 : ℝ≥0∞) else 0) =ᵐ[
      treeKernel Q B hB (some (Sum.inr s))]
      (fun t => if (t (List.ofFn z)).any Sum.isRight = true then 1 else 0) := by
    filter_upwards [ae_treeKernel_spinePrefix Q B hB s defaultChild] with t ht
    simp only [ht n z]
  exact (condLExp_congr_ae
    (mΩ := MeasurableSpace.comap (untypedHistory Subtype.val n) inferInstance) he).trans
      (condLExp_treeKernel_fixedAddress Q B hB s n z)

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
