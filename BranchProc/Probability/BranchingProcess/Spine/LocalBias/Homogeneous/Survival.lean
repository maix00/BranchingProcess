/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Convergence.UniformIntegrability
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Weight.Concatenation
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace BranchProc

/-!
# Supercritical positive-weight families and infinite rays

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.not_ae_no_weightedRay_of_supercritical_positiveWeightCount`
  derives positive-probability weighted-ray survival from mean positive-weight
  child count above one, with no finite family, weight moment or normalization.

This module derives positive-probability weighted-ray survival in the actual
homogeneous state-tree law by a bounded supercritical subfamily and the existing
UI / absolute-continuity spine criterion. Its private finite-family calculations
do not define a second branching-process law.

The source implication is the survival input to A. E. Kyprianou, *Martingale
convergence and the stopped branching random walk* (2000), Theorem 9,
pp. 414–415, DOI 10.1007/s004409900036. The auxiliary criterion is Russell
Lyons, *A Simple Path to Biggins' Martingale Convergence for Branching Random
Walk* (1997), corrected 20 April 2012, p. 5,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.Classical _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.BranchProc.Combinatorics.UlamHarris _root_.Filter _root_.Finset _root_.Preorder
open scoped _root_.ENNReal _root_.Topology
set_option backward.isDefEq.respectTransparency false
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

private theorem bounded_constant_ui
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (c : ℝ≥0∞) (hc : 0 < c) (hc1 : c < 1)
    (hvalues : ∀ ξ i, r ξ i = 0 ∨ r ξ i = c)
    (K : ℝ≥0∞) (hK : K ≠ ∞) (hbound : ∀ ξ, ∑' i, r ξ i ≤ K)
    (s : S) :
    UniformIntegrable (fun n t => (totalWeight (ofFamilyDensity r) n
      (State.treeHistory n t)).toReal) 1 (State.treeKernel (Kernel.const S μ) (some s)) := by
  have hcfin : c ≠ ∞ := (hc1.trans_le le_top).ne
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hcfin
  have hcR1 : c.toReal < 1 := by
    exact_mod_cast (ENNReal.toReal_lt_toReal hcfin ENNReal.one_ne_top).mpr hc1
  have hlog : Real.log c.toReal < 0 := Real.log_neg hcR hcR1
  have he (i : ι) (ξ : Step ι S) :
      r ξ i * ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0) =
        r ξ i * ENNReal.ofReal (max (-Real.log c.toReal) 0) := by
    rcases hvalues ξ i with h | h <;> simp [h]
  have hn : (∑' i, ∫⁻ ξ, r ξ i *
      ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0) ∂μ) < ∞ := by
    simp_rw [he]
    rw [← lintegral_tsum (fun i => ((hr i).mul_const _).aemeasurable)]
    simp_rw [ENNReal.tsum_mul_right]
    rw [lintegral_mul_const _ (Measurable.tsum hr), hmass, one_mul]
    exact ENNReal.ofReal_lt_top
  let B := ofFamilyDensity r
  let hB := ofFamilyDensity_isAdmissible μ r hr hmass hs
  let ν := familyChildKernel (Kernel.const S μ) B s
  let := familyChildKernel_isProbabilityMeasure (Kernel.const S μ) B hB s (Set.mem_univ s)
  have hi := integral_familyChildKernel_normalized μ r hr hmass s
    (g := fun _ => Real.log c.toReal) measurable_const (integrable_const _)
  have hmean : (∑' i, ∫ ξ, (r ξ i).toReal * Real.log (r ξ i).toReal ∂μ) = Real.log c.toReal := by
    have hp i : (fun ξ => (r ξ i).toReal * Real.log (r ξ i).toReal) =
        (fun ξ => (r ξ i).toReal * Real.log c.toReal) := by
      funext ξ
      rcases hvalues ξ i with h | h <;> simp [h]
    simp only [integral_const, probReal_univ, one_smul] at hi
    simpa only [hp] using hi.symm
  have hf : (∫⁻ ξ, (∑' i, r ξ i) *
      ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ) < ∞ := by
    have hb (ξ) : (∑' i, r ξ i) * ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ≤
        K * ENNReal.ofReal (max (Real.log K.toReal) 0) := by
      have hyfin : (∑' i, r ξ i) ≠ ∞ := ne_top_of_le_ne_top hK (hbound ξ)
      by_cases hy : (∑' i, r ξ i) = 0
      · simp [hy]
      have hl := Real.log_le_log (ENNReal.toReal_pos hy hyfin)
        (ENNReal.toReal_mono hK (hbound ξ))
      exact mul_le_mul (hbound ξ) (ENNReal.ofReal_le_ofReal (max_le_max_right 0 hl)) zero_le zero_le
    calc
      _ ≤ ∫⁻ _ξ : Step ι S, K * ENNReal.ofReal (max (Real.log K.toReal) 0) ∂μ := lintegral_mono hb
      _ = K * ENNReal.ofReal (max (Real.log K.toReal) 0) := by simp
      _ < ∞ := ENNReal.mul_lt_top hK.lt_top ENNReal.ofReal_lt_top
  exact uniformIntegrable_totalWeight_of_homogeneous_moments μ r hr hmass hs hn
    (hmean ▸ hlog) hf s

private theorem exists_bounded_ui_subfamily
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (hcount : 1 < ∫⁻ ξ, ∑' i, if r ξ i = 0 then (0 : ℝ≥0∞) else 1 ∂μ)
    (s : S) :
    ∃ a : Step ι S → ι → ℝ≥0∞, (∀ i, Measurable (a · i)) ∧
      (∫⁻ ξ, ∑' i, a ξ i ∂μ) = 1 ∧
      (∀ ξ i, a ξ i ≠ 0 → r ξ i ≠ 0) ∧
      UniformIntegrable (fun n t => (totalWeight (ofFamilyDensity a) n
        (State.treeHistory n t)).toReal) 1 (State.treeKernel (Kernel.const S μ) (some s)) := by
  let q (ξ : Step ι S) i : ℝ≥0∞ := if r ξ i = 0 then 0 else 1
  have hq i : Measurable (q · i) := measurable_const.ite
    ((measurableSet_singleton 0).preimage (hr i)) measurable_const
  have hqle ξ i : q ξ i ≤ 1 := by dsimp only [q]; split_ifs <;> simp
  have ht : 1 < ∑' i, ∫⁻ ξ, q ξ i ∂μ := by
    rw [← lintegral_tsum (fun i => (hq i).aemeasurable)]
    exact hcount
  rw [tsum_eq_iSup_sum] at ht
  obtain ⟨F, hF⟩ := lt_iSup_iff.mp ht
  let m : ℝ≥0∞ := ∑ i ∈ F, ∫⁻ ξ, q ξ i ∂μ
  have hm : 1 < m := hF
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'
  have hmfin : m ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro i _
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (by
      calc
        (∫⁻ ξ, q ξ i ∂μ) ≤ ∫⁻ _ξ : Step ι S, (1 : ℝ≥0∞) ∂μ := lintegral_mono (fun ξ => hqle ξ i)
        _ = 1 := by simp)
  let c := m⁻¹
  have hc : 0 < c := ENNReal.inv_pos.mpr hmfin
  have hc1 : c < 1 := ENNReal.inv_lt_one.mpr hm
  let a (ξ : Step ι S) i : ℝ≥0∞ := if i ∈ F then q ξ i * c else 0
  have ha i : Measurable (a · i) := by
    dsimp only [a]
    by_cases hi : i ∈ F
    · simpa only [hi, ite_true] using (hq i).mul_const c
    · simp only [hi, ite_false]; exact measurable_const
  have hsum ξ : (∑' i, a ξ i) = ∑ i ∈ F, q ξ i * c := by
    rw [tsum_eq_sum (s := F) (fun i hi => by simp [a, hi])]
    exact Finset.sum_congr rfl fun i hi => by simp [a, hi]
  have hnorm : (∫⁻ ξ, ∑' i, a ξ i ∂μ) = 1 := by
    simp_rw [hsum]
    rw [lintegral_finsetSum _ (fun i _ => (hq i).mul_const c)]
    simp_rw [lintegral_mul_const _ (hq _)]
    rw [← Finset.sum_mul]
    exact ENNReal.mul_inv_cancel hm0 hmfin
  have hsub ξ i : a ξ i ≠ 0 → r ξ i ≠ 0 := by
    intro hn hz
    apply hn
    simp [a, q, hz]
  have has : ∀ᵐ ξ ∂μ, ∀ i, a ξ i ≠ 0 → ∃ t, ξ i = some t :=
    hs.mono fun ξ hξ i hi => hξ i (hsub ξ i hi)
  have hvalues ξ i : a ξ i = 0 ∨ a ξ i = c := by
    by_cases hi : i ∈ F <;> by_cases hz : r ξ i = 0 <;> simp [a, q, hi, hz]
  have hb ξ : (∑' i, a ξ i) ≤ (F.card : ℝ≥0∞) * c := by
    rw [hsum]
    calc
      _ ≤ ∑ i ∈ F, c := Finset.sum_le_sum fun i _ =>
        by
          calc
            q ξ i * c ≤ 1 * c := mul_le_mul (hqle ξ i) le_rfl zero_le zero_le
            _ = c := one_mul c
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨a, ha, hnorm, hsub, ?_⟩
  exact bounded_constant_ui μ a ha hnorm has c hc hc1 hvalues ((F.card : ℝ≥0∞) * c)
    (ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr hm0)) hb s

omit [MeasurableSpace S] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
private lemma address_ofFn (B : LocalBias S ι) (t : List ι → Option S)
    (n : ℕ) (z : Fin n → ι) :
    addressWeight B (List.ofFn z).length (List.ofFn z).get
      (State.treeHistory (List.ofFn z).length t) = addressWeight B n z (State.treeHistory n t) := by
  let w (p : Σ k : ℕ, Fin k → ι) := addressWeight B p.1 p.2 (State.treeHistory p.1 t)
  exact congrArg w (List.equivSigmaTuple.apply_symm_apply ⟨n,z⟩)

/-- A supercritical mean positive-weight child count gives positive-probability
weighted-ray survival. The law may have countably infinite families and the
weights need not have any finite moment or expected normalization. -/
theorem not_ae_no_weightedRay_of_supercritical_positiveWeightCount
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (hcount : 1 < ∫⁻ ξ, ∑' i, if r ξ i = 0 then (0 : ℝ≥0∞) else 1 ∂μ)
    (s : S) :
    ¬ ∀ᵐ x ∂State.pathKernel (Kernel.const S μ) (some s),
      ∀ f : ℕ → ι, ∃ n, addressWeight (ofFamilyDensity r)
        (lineagePrefix f n).length (lineagePrefix f n).get
        (State.treeHistory (lineagePrefix f n).length (fun u => State.stateAt ((), u) x)) = 0 := by
  obtain ⟨a, ha, hnorm, hsub, hui⟩ := exists_bounded_ui_subfamily μ r hr hs hcount s
  have has : ∀ᵐ ξ ∂μ, ∀ i, a ξ i ≠ 0 → ∃ t, ξ i = some t :=
    hs.mono fun ξ hξ i hi => hξ i (hsub ξ i hi)
  let Q := Kernel.const S μ
  let A := ofFamilyDensity a
  let B := ofFamilyDensity r
  let hA := ofFamilyDensity_isAdmissible μ a ha hnorm has
  let v : A.domain := ⟨s, Set.mem_univ s⟩
  have hι : Nonempty ι := by
    by_contra hn
    have : IsEmpty ι := not_nonempty_iff.mp hn
    simp at hnorm
  let d : ι := Classical.choice hι
  let erase : (List ι → Option (S ⊕ A.domain)) → List ι → Option S :=
    fun t u => (t u).map (Sum.elim id Subtype.val)
  have he : Measurable erase := Step.map_measurable
    (measurable_id.sumElim measurable_subtype_coe)
  have hac := (uniformIntegrable_totalWeight_iff Q A hA v).mp hui
  intro hn
  have hi : Measurable (fun t : List ι → Option S =>
      fun n (p : Unit × (Fin n → ι)) => t (List.ofFn p.2)) := by fun_prop
  rw [← State.treeKernel_generations Q (some s)] at hn
  have hnT : ∀ᵐ t ∂State.treeKernel Q (some s), ∀ f : ℕ → ι, ∃ n,
      addressWeight B (lineagePrefix f n).length (lineagePrefix f n).get
        (State.treeHistory (lineagePrefix f n).length t) = 0 := by
    simpa only [State.stateAt, List.ofFn_get] using ae_of_ae_map hi.aemeasurable hn
  have hnA := ae_of_ae_map he.aemeasurable (hac.ae_le hnT)
  have hfalse : ∀ᵐ t ∂treeKernel Q A hA (some (Sum.inr v)), False := by
    filter_upwards [hnA, ae_treeKernel_spineRay Q A hA v d,
      ae_spineWeight_ne_zero Q A hA v d] with t ht hf hp
    obtain ⟨n, hn⟩ := ht (spineRay d t)
    have heq := spinePrefix_eq_of_isRay d t (spineRay d t) hf.1 hf.2 n
    have haW : addressWeight A n (spinePrefix d t n) (State.treeHistory n (erase t)) ≠ 0 := by
      have h := hp n
      change addressWeight (A.comap (Sum.elim id Subtype.val)) n
        (spinePrefix d t n) (State.treeHistory n t) ≠ 0 at h
      rw [addressWeight_comap] at h
      have hh : State.treeHistory n (erase t) =
          (fun k p => ((State.treeHistory n t) k p).map (Sum.elim id Subtype.val)) := rfl
      rw [hh]
      exact h
    have hbW : addressWeight B n (spinePrefix d t n) (State.treeHistory n (erase t)) ≠ 0 :=
      addressWeight_ne_zero_of_density B A (fun _ _ => Set.mem_univ _)
        (fun _ _ ξ i hi => hsub ξ i hi) n _ _ haW
    have haddr : addressWeight B (lineagePrefix (spineRay d t) n).length
        (lineagePrefix (spineRay d t) n).get
        (State.treeHistory (lineagePrefix (spineRay d t) n).length (erase t)) ≠ 0 := by
      rw [← heq, address_ofFn]
      exact hbW
    exact haddr hn

  exact (Filter.Eventually.exists hfalse).elim (fun _ h => h)

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
