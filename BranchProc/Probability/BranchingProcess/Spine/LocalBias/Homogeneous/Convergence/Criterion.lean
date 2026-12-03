/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Convergence.UniformIntegrability
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Convergence.Degeneracy

namespace BranchProc

/-!
# The homogeneous density convergence criterion

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `not_ae_limsup_totalWeight_eq_zero_iff_homogeneous_moments`: under finite
  selected negative log moment and nonzero selected absolute log moment,
  a nonzero terminal density is equivalent to finite `E[Y log⁺Y]` and
  strictly negative weighted log-factor mean.
* `uniformIntegrable_totalWeight_iff_homogeneous_moments` gives the equivalent UI criterion.
* `lintegral_limsup_totalWeight_eq_one_iff_homogeneous_moments` gives the equivalent
  preservation of unit terminal expected mass.

These are implications (ii)–(iv) of Russell Lyons, *A Simple Path to Biggins'
Martingale Convergence for Branching Random Walk* (1997), corrected 20 April
2012, pp. 2, 4–5, https://rdlyons.pages.iu.edu/pdf/biggins3.pdf, for the actual
homogeneous family-biased tree. The absolute moment need not be finite in
advance: its nonzero condition excludes zero-log-increment cases, including
the conserved unit-weight exception. Finiteness follows when the family log
moment is finite.
Supercritical positive-weight child count implies this nondegeneracy by the
existing moment theorem. No supplied spinal iid assumption or new tree law is
used. Identification of the zero set with physical extinction is a separate
claim, not part of these three equivalences.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.Filter
open scoped _root_.ENNReal
set_option backward.isDefEq.respectTransparency false
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

/-- Lyons (1997), (ii) ⇔ (iv), corrected version pp. 2, 4–5, under the
explicit nonzero selected-log condition and only its finite negative moment. -/
theorem not_ae_limsup_totalWeight_eq_zero_iff_homogeneous_moments
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (hneg : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0) ∂μ) < ∞)
    (hnontrivial : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ) ≠ 0)
    (s : S) :
    (¬(fun t => limsup (fun n => totalWeight (ofFamilyDensity r) n
      (State.treeHistory n t)) atTop) =ᵐ[State.treeKernel (Kernel.const S μ) (some s)] 0) ↔
      (∫⁻ ξ, (∑' i, r ξ i) * ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ) < ∞ ∧
      (∑' i, ∫ ξ, (r ξ i).toReal * Real.log (r ξ i).toReal ∂μ) < 0 := by
  constructor
  · intro hn
    have hfamily : (∫⁻ ξ, (∑' i, r ξ i) *
        ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ) < ∞ := by
      by_contra h
      exact hn (ae_limsup_totalWeight_eq_zero_of_infinite_homogeneous_logMoment
        μ r hr hmass hs hneg (not_lt_top_iff.mp h) s)
    refine ⟨hfamily, ?_⟩
    have habs := weighted_logMoment_lt_top_of_negativePart_and_family μ r hr
      (hmass.trans_ne ENNReal.one_ne_top) hneg hfamily
    by_contra hd
    have hd' := le_of_not_gt hd
    rcases hd'.eq_or_lt with he | hp
    · exact hn (ae_limsup_totalWeight_eq_zero_of_zero_homogeneous_logMean
        μ r hr hmass hs habs he.symm hnontrivial s)
    · exact hn (ae_limsup_totalWeight_eq_zero_of_positive_homogeneous_logMean
        μ r hr hmass hs habs hp s)
  · rintro ⟨hfamily, hd⟩ hz
    let B := ofFamilyDensity r
    let hB := ofFamilyDensity_isAdmissible μ r hr hmass hs
    let v : B.domain := ⟨s, Set.mem_univ s⟩
    have hUI := uniformIntegrable_totalWeight_of_homogeneous_moments
      μ r hr hmass hs hneg hd hfamily s
    have hac := (uniformIntegrable_totalWeight_iff (Kernel.const S μ) B hB v).mp hUI
    have hm := (absolutelyContinuous_iff_lintegral_limsup_totalWeight_eq_one
      (Kernel.const S μ) B hB v).mp hac
    have he := lintegral_congr_ae hz
    rw [hm] at he
    simp at he

/-- Lyons (1997), (iii) ⇔ (iv), corrected version pp. 2, 4–5: exact original-
law UI criterion, with no assumed full absolute selected-log moment. -/
theorem uniformIntegrable_totalWeight_iff_homogeneous_moments
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (hneg : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0) ∂μ) < ∞)
    (hnontrivial : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ) ≠ 0)
    (s : S) :
    UniformIntegrable (fun n t => (totalWeight (ofFamilyDensity r) n
      (State.treeHistory n t)).toReal) 1 (State.treeKernel (Kernel.const S μ) (some s)) ↔
      (∫⁻ ξ, (∑' i, r ξ i) * ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ) < ∞ ∧
      (∑' i, ∫ ξ, (r ξ i).toReal * Real.log (r ξ i).toReal ∂μ) < 0 := by
  constructor
  · intro hUI
    apply (not_ae_limsup_totalWeight_eq_zero_iff_homogeneous_moments
      μ r hr hmass hs hneg hnontrivial s).mp
    intro hz
    let B := ofFamilyDensity r
    let hB := ofFamilyDensity_isAdmissible μ r hr hmass hs
    let v : B.domain := ⟨s, Set.mem_univ s⟩
    have hm := (absolutelyContinuous_iff_lintegral_limsup_totalWeight_eq_one
      (Kernel.const S μ) B hB v).mp
      ((uniformIntegrable_totalWeight_iff (Kernel.const S μ) B hB v).mp hUI)
    have he := lintegral_congr_ae hz
    rw [hm] at he
    simp at he
  · rintro ⟨hf, hd⟩
    exact uniformIntegrable_totalWeight_of_homogeneous_moments μ r hr hmass hs hneg hd hf s

/-- The unit-terminal-mean form of the same homogeneous criterion. All three
forms use the same actual family law and RN density martingale. -/
theorem lintegral_limsup_totalWeight_eq_one_iff_homogeneous_moments
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (hneg : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0) ∂μ) < ∞)
    (hnontrivial : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ) ≠ 0)
    (s : S) :
    (∫⁻ t, limsup (fun n => totalWeight (ofFamilyDensity r) n
      (State.treeHistory n t)) atTop ∂State.treeKernel (Kernel.const S μ) (some s)) = 1 ↔
      (∫⁻ ξ, (∑' i, r ξ i) * ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ) < ∞ ∧
      (∑' i, ∫ ξ, (r ξ i).toReal * Real.log (r ξ i).toReal ∂μ) < 0 := by
  let B := ofFamilyDensity r
  let hB := ofFamilyDensity_isAdmissible μ r hr hmass hs
  let v : B.domain := ⟨s, Set.mem_univ s⟩
  exact ((uniformIntegrable_totalWeight_iff (Kernel.const S μ) B hB v).trans
    (absolutelyContinuous_iff_lintegral_limsup_totalWeight_eq_one
      (Kernel.const S μ) B hB v)).symm.trans
    (uniformIntegrable_totalWeight_iff_homogeneous_moments μ r hr hmass hs hneg hnontrivial s)

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
