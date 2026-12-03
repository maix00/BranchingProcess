/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.Family.Marginals
public import BranchProc.Probability.BranchingProcess.Spine.Observation
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Construction
public import BranchProc.Probability.Kernel.DoobTransform.Trajectory
public import BranchProc.Probability.Kernel.DoobTransform.Restriction
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StateChain.Basic

namespace BranchProc

/-!
# The state chain associated with the spine transition

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine`:

* `eligibleStateKernel Q hh` is the generic Doob transform of the mean
  offspring kernel, restricted to `E = {s | 0 < h(s) < ∞}`.
* `eligibleStateKernel_isMarkovKernel`: the offspring harmonicity
  `E_s[∑ᵢ h(ξᵢ)] = h(s)` on `E` makes this kernel Markov.
* `eligibleStateKernel_eq_stateKernel` identifies this Doob kernel with the
  general local-bias selected-state projection, assuming only s-finite `Q`.
* `eligibleStateKernel_map`: forgetting the eligible-state subtype gives
  exactly the selected-child marginal `spineChildKernel Q h`.
* `reproductionKernel_distinguished_state` identifies the observed actual
  distinguished offspring law with the same generic Doob transition.
* `partialTraj_spineChildKernel`: when `h` is finite and positive everywhere,
  the finite state-chain law has density `h(x_b)/h(x_a)` relative to the
  finite histories of the mean offspring kernel.

These are direct applications of the independent Doob-transform API.
The complete realized-tree path identification is proved separately in
`Spine/Tree/PathLaw.lean` from the conditional reproduction laws. Compare
Zhan Shi, *Branching Random Walks*, LNM 2151 (2015), Chapter 4, §4.4,
Theorem 4.4(ii) and (4.8), DOI 10.1007/978-3-319-25372-5.
-/

@[expose] public section

namespace ProbabilityTheory.BranchingProcess.Spine
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.Finset
open scoped _root_.ENNReal

variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι]

/-- The spine transition on finite positive-weight states uses the generic Doob kernel. -/
noncomputable def eligibleStateKernel (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h) :
    Kernel {s // h s ≠ 0 ∧ h s ≠ ∞} {s // h s ≠ 0 ∧ h s ≠ ∞} :=
  Kernel.doobTransformOnPositive (meanChildKernel Q) hh

omit [MeasurableSpace ι] in
/-- Mean-harmonic offspring weights normalize the eligible spine transition. -/
theorem eligibleStateKernel_isMarkovKernel (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s) :
    IsMarkovKernel (eligibleStateKernel Q hh) := by
  apply Kernel.doobTransformOnPositive_isMarkovKernel
  intro s hs ht
  exact (lintegral_meanChildKernel Q hh s).trans (harmonic s hs ht)

/-- The abstract chain's transition is the concrete joint bias's selected-child marginal. -/
theorem eligibleStateKernel_map [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞}) :
    (eligibleStateKernel Q hh s).map Subtype.val = spineChildKernel Q h s.1 := by
  rw [spineChildKernel_eq_doobTransform Q hh]
  exact Kernel.doobTransformOnPositive_map _ hh
    (fun s hs ht => (lintegral_meanChildKernel Q hh s).trans (harmonic s hs ht)) s

/-- The finite spine-state path density is inherited from the general Doob identity. -/
theorem partialTraj_spineChildKernel [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (hzero : ∀ s, h s ≠ 0) (htop : ∀ s, h s ≠ ∞)
    {a b : ℕ} (hab : a ≤ b) (x : Iic a → S) :
    Kernel.partialTraj (X := fun _ => S) (Kernel.historyKernel (spineChildKernel Q h)) a b x =
      (Kernel.partialTraj (X := fun _ => S)
        (Kernel.historyKernel (meanChildKernel Q)) a b x).withDensity
        (fun y => h (y ⟨b, by simp⟩) / h (x ⟨a, by simp⟩)) := by
  rw [spineChildKernel_eq_doobTransform Q hh]
  exact Kernel.partialTraj_doobTransform _ hh hzero htop hab x

set_option backward.isDefEq.respectTransparency false in
/-- In the harmonic case, the general selected-state transition is the
existing restricted Doob kernel, not an additional state-chain law. -/
theorem eligibleStateKernel_eq_stateKernel [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s) :
    eligibleStateKernel Q hh = LocalBias.stateKernel Q (LocalBias.ofWeight h)
      (LocalBias.ofWeight_isAdmissible Q hh harmonic).measurableSet_domain := by
  let hB := LocalBias.ofWeight_isAdmissible Q hh harmonic
  have hP : MeasurableSet {s | h s ≠ 0 ∧ h s ≠ ∞} :=
    (hh (MeasurableSet.singleton 0).compl).inter
      (hh (MeasurableSet.singleton ∞).compl)
  have he : MeasurableEmbedding
      (some ∘ (Subtype.val : {s // h s ≠ 0 ∧ h s ≠ ∞} → S)) :=
    measurableEmbedding_option_some.comp (MeasurableEmbedding.subtype_coe hP)
  have hpoint (s : {s // h s ≠ 0 ∧ h s ≠ ∞}) :
      eligibleStateKernel Q hh s = LocalBias.stateKernel Q (LocalBias.ofWeight h)
        hB.measurableSet_domain s := by
    apply he.map_injective
    have hg : (LocalBias.stateKernel Q (LocalBias.ofWeight h) hB.measurableSet_domain s).map
        (some ∘ (Subtype.val : {s // h s ≠ 0 ∧ h s ≠ ∞} → S)) =
        (biasedFamilyChild Q h s.1).map (fun p => p.1 p.2) :=
      LocalBias.stateKernel_map Q (LocalBias.ofWeight h) hB.measurableSet_domain
        hB.measurable_density s (hB.supported s.1 s.2)
    rw [hg]
    have ho := congrArg (Measure.map (some : S → Option S))
      (eligibleStateKernel_map Q hh harmonic s)
    rw [Measure.map_map measurable_option_some measurable_subtype_coe] at ho
    rw [ho]
    have hm : Measurable (fun p : Step ι S × ι => p.1 p.2) :=
      measurable_from_prod_countable_left (fun i => measurable_pi_apply i)
    rw [spineChildKernel, Kernel.comapRight_apply,
      measurableEmbedding_option_some.map_comap, Kernel.map_apply _ hm]
    apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff hm.aemeasurable
      measurableEmbedding_option_some.measurableSet_range).mpr
    filter_upwards [LocalBias.ae_familyChildKernel_eligible Q (LocalBias.ofWeight h)
      hB.measurableSet_domain hB.measurable_density s.1 (hB.supported s.1 s.2)] with p hp
    obtain ⟨v, hv, _⟩ := hp
    exact ⟨v, hv.symm⟩
  exact Kernel.ext hpoint

/-- The harmonic offspring observation specializes the general local-bias law. -/
theorem reproductionKernel_distinguished_state {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (d s : {s // h s ≠ 0 ∧ h s ≠ ∞}) :
    (reproductionKernel Q h (Sum.inr s)).map (distinguishedState d) =
      eligibleStateKernel Q hh s := by
  rw [eligibleStateKernel_eq_stateKernel Q hh harmonic]
  let hB := LocalBias.ofWeight_isAdmissible Q hh harmonic
  exact LocalBias.reproductionKernel_distinguished_state Q (LocalBias.ofWeight h)
    hB.measurableSet_domain hB.measurable_density d s (hB.supported s.1 s.2)

end ProbabilityTheory.BranchingProcess.Spine

end
