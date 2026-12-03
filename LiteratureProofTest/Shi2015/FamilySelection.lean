/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.Family.Marginals

open BranchProc

@[expose] public section

/-!
# Preserved harmonic child-support argument (advisory)

`LiteratureProofTest.Shi2015.ae_biasedFamilyChild_eligible` retains the
historical harmonic proof that the selected child exists and has positive
finite weight. Reference: Zhan Shi, *Branching Random Walks*, Lecture Notes
in Mathematics 2151, Springer (2015), §4.4, construction after (4.8),
pp. 33–34; DOI 10.1007/978-3-319-25372-5.

Recovered from `f2e7516ae1fb2560871a637a2dceb44977715082`. The production
entry of the same short name now derives support directly from
`LocalBias.ae_familyChildKernel_eligible`, assuming only a.s. finite total
child weight, not a harmonic mean or probability normalization.

This historical argument passes through the selected-state Doob marginal,
its probability normalization and the positive finite-weight support of that
marginal, then transfers support to the joint family/child measure. Those
steps are retained below, not replaced by a call to the new support theorem.
The book's selected-child support assertion is checked; this metadata does
not claim that every Doob-marginal step is literally printed in the book.
-/

namespace LiteratureProofTest.Shi2015
open _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.ProbabilityTheory.BranchingProcess _root_.BranchProc.ProbabilityTheory.BranchingProcess.Spine
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal

variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι]

/-- The distinguished child exists and remains in the finite positive-weight domain. -/
theorem ae_biasedFamilyChild_eligible [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h) (s : S)
    (hzero : h s ≠ 0) (htop : h s ≠ ∞)
    (harmonic : (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s) :
    ∀ᵐ p ∂biasedFamilyChild Q h s,
      ∃ t, p.1 p.2 = some t ∧ h t ≠ 0 ∧ h t ≠ ∞ := by
  let C : Set S := {t | h t ≠ 0 ∧ h t ≠ ∞}
  have hC : MeasurableSet C :=
    (hh (MeasurableSet.singleton 0).compl).inter (hh (MeasurableSet.singleton ∞).compl)
  have hmean : (∫⁻ t, h t ∂meanChildKernel Q s) = h s :=
    (lintegral_meanChildKernel Q hh s).trans harmonic
  let : IsProbabilityMeasure (biasedFamilyChild Q h s) :=
    biasedFamilyChild_isProbabilityMeasure Q hh s hzero htop harmonic
  let : IsProbabilityMeasure (BranchProc.ProbabilityTheory.Kernel.doobTransform (K := (meanChildKernel Q)) h s) :=
    Kernel.doobTransform_isProbabilityMeasure _ hh s hzero htop hmean
  have hgood : BranchProc.ProbabilityTheory.Kernel.doobTransform (K := (meanChildKernel Q)) h s C = 1 := by
    apply (mem_ae_iff_prob_eq_one hC).mp
    exact (Kernel.ae_doobTransform_weight_ne_zero _ hh s).and
      (Kernel.ae_doobTransform_weight_ne_top _ hh s (hmean.trans_ne htop))
  have heval : Measurable (fun p : Step ι S × ι => p.1 p.2) :=
    measurable_from_prod_countable_left (fun i => measurable_pi_apply i)
  have hsC := measurableSet_option_some_image hC
  have hmass : (biasedFamilyChild Q h s) ((fun p => p.1 p.2) ⁻¹' (some '' C)) = 1 := by
    rw [← Kernel.map_apply' _ heval s hsC,
      ← Kernel.comapRight_apply' _ measurableEmbedding_option_some s hC]
    change spineChildKernel Q h s C = 1
    rw [spineChildKernel_eq_doobTransform Q hh]
    exact hgood
  have hA := (mem_ae_iff_prob_eq_one (hsC.preimage heval)).mpr hmass
  filter_upwards [hA] with p hp
  obtain ⟨t, ht, he⟩ := hp
  exact ⟨t, he.symm, ht⟩

end LiteratureProofTest.Shi2015

#print axioms LiteratureProofTest.Shi2015.ae_biasedFamilyChild_eligible
