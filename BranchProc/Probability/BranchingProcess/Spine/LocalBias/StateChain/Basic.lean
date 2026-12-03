/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree
public import BranchProc.Probability.BranchingProcess.Spine.Observation
public import Mathlib.Probability.Kernel.Composition.MapComap

namespace BranchProc

/-!
# The selected-state transition of a local spinal bias

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `stateKernel Q B hD` is the existing family/child kernel projected to the
  selected state in `B.domain`, using native input and output comaps.
* `stateKernel_map` identifies its pushforward by `s ↦ some s.val` with the
  selected-child observation of the joint kernel. It needs only measurable
  densities and support at the current parent, not normalization.
* `stateKernel_isMarkovKernel` proves probability normalization for this
  state transition. The original offspring kernel need only be s-finite.
* `reproductionKernel_distinguished_state` proves that observing the unique
  distinguished state in a biased brood has exactly this transition law.

These generalize the one-generation construction behind Zhan Shi,
*Branching Random Walks* (2015), §4.4, Theorem 4.4(ii), (4.10),
DOI 10.1007/978-3-319-25372-5. Local factors may depend on the whole family;
no harmonic function, offspring moment, state order or standard Borel space
is required. No second biased offspring law or path law is constructed.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

/-- The selected eligible state is a projection of the single joint bias. -/
noncomputable def stateKernel (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    (B : LocalBias S ι) (hD : MeasurableSet B.domain) : Kernel B.domain B.domain :=
  (((familyChildKernel Q B).map (fun p => p.1 p.2)).comap
    Subtype.val measurable_subtype_coe).comapRight
      (measurableEmbedding_option_some.comp (MeasurableEmbedding.subtype_coe hD))

/-- Restricting to eligible states loses no selected-child mass. -/
theorem stateKernel_map (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    (B : LocalBias S ι) (hD : MeasurableSet B.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => B.density s ξ i)))
    (s : B.domain)
    (hsupport : ∀ᵐ ξ ∂Q s.1, ∀ i, B.density s.1 ξ i ≠ 0 →
      ∃ t, ξ i = some t ∧ t ∈ B.domain) :
    (stateKernel Q B hD s).map (some ∘ Subtype.val) =
      (familyChildKernel Q B s.1).map (fun p => p.1 p.2) := by
  have he := measurableEmbedding_option_some.comp
    (MeasurableEmbedding.subtype_coe hD)
  have hm : Measurable (fun p : Step ι S × ι => p.1 p.2) :=
    measurable_from_prod_countable_left (fun i => measurable_pi_apply i)
  rw [stateKernel, Kernel.comapRight_apply, Kernel.comap_apply,
    Kernel.map_apply _ hm, he.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff hm.aemeasurable he.measurableSet_range).mpr
  filter_upwards [ae_familyChildKernel_eligible Q B hD
    hr s.1 hsupport] with p hp
  obtain ⟨v, hv, hD⟩ := hp
  exact ⟨⟨v, hD⟩, hv.symm⟩

/-- A locally admissible bias normalizes the selected-state chain even when
its original offspring kernel is only s-finite. -/
theorem stateKernel_isMarkovKernel (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    (B : LocalBias S ι) (hB : B.IsAdmissible Q) :
    IsMarkovKernel (stateKernel Q B hB.measurableSet_domain) := by
  constructor
  intro s
  let := familyChildKernel_isProbabilityMeasure Q B hB s.1 s.2
  have hi := congrArg (fun μ : Measure (Option S) => μ Set.univ)
    (stateKernel_map Q B hB.measurableSet_domain hB.measurable_density s
      (hB.supported s.1 s.2))
  rw [Measure.map_apply (measurable_option_some.comp measurable_subtype_coe)
    MeasurableSet.univ, Set.preimage_univ] at hi
  exact ⟨hi.trans (measure_univ (μ := (familyChildKernel Q B s.1).map (fun p => p.1 p.2)))⟩

/-- Reading the actual distinguished offspring gives the same selected-state kernel. -/
theorem reproductionKernel_distinguished_state
    (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    (B : LocalBias S ι) (hD : MeasurableSet B.domain)
    (hr : ∀ i, Measurable (Function.uncurry (fun s ξ => B.density s ξ i)))
    (d s : B.domain)
    (hsupport : ∀ᵐ ξ ∂Q s.1, ∀ i, B.density s.1 ξ i ≠ 0 →
      ∃ t, ξ i = some t ∧ t ∈ B.domain) :
    (reproductionKernel Q B (Sum.inr s)).map (distinguishedState d) =
      stateKernel Q B hD s := by
  classical
  have he := measurableEmbedding_option_some.comp
    (MeasurableEmbedding.subtype_coe hD)
  apply he.map_injective
  rw [Measure.map_map he.measurable (measurable_distinguishedState d),
    stateKernel_map Q B hD hr s hsupport, reproductionKernel_distinguished Q B hD,
    Measure.map_map (he.measurable.comp (measurable_distinguishedState d))
      (Step.distinguishChild_measurable (P := B.domain.Mem) hD)]
  apply Measure.map_congr
  filter_upwards [ae_familyChildKernel_eligible Q B hD
    hr s.1 hsupport] with p hp
  obtain ⟨v, hv, hD⟩ := hp
  have hd : distinguishedState d (Step.distinguishChild B.domain.Mem p.1 p.2) =
      (⟨v, hD⟩ : B.domain) := by
    apply distinguishedState_eq d _ p.2 _
      (Step.distinguishChild_selected _ _ _ hv hD)
    intro j hji
    rw [Step.distinguishChild_other _ _ _ _ hji]
    cases p.1 j <;> simp
  change some ((distinguishedState d (Step.distinguishChild B.domain.Mem p.1 p.2)).1) = _
  simp only [hd, hv]

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
