/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Tree.Family

namespace BranchProc

/-!
# Homogeneous offspring-family biases

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `ofFamilyDensity` embeds a parent-independent density `r(ξ,i)` into the
  existing local bias, with every state eligible.
* `ofFamilyDensity_isAdmissible` derives admissibility from measurable `r`,
  `E_μ ∑ᵢr(ξ,i)=1`, and zero weight at absent children. No offspring-count
  or logarithmic moment assumption is imposed.
* `familyChildKernel_const` proves that the actual joint family/index law
  for constant reproduction and parent-independent bias is independent of
  the current parent state.
* `generationKernel_familyChild_const` identifies that same constant law
  at any specified distinguished parent in any whole generation.

These are the homogeneous one-step ingredients of Russell Lyons, *A Simple
Path to Biggins' Martingale Convergence for Branching Random Walk* (1997),
construction pp. 3–4 and proof of (iv) ⇒ (iii), p. 5, corrected version of
20 April 2012, https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. They use the
existing `familyChildKernel` and `State.generationKernel`; no second biased
law is constructed. Independence over successive actual spinal generations
is a separate path-law obligation, not a premise or conclusion here.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι]

/-- Parent-independent family/index bias, with no restriction on the parent state. -/
def ofFamilyDensity (r : Step ι S → ι → ℝ≥0∞) : LocalBias S ι where
  domain := Set.univ
  density := fun _ ξ i => r ξ i

omit [MeasurableSpace ι] [Countable ι] in
/-- Exactly unit expected weight and support at existing children normalize
homogeneous reproduction. The offspring family may be countably infinite. -/
theorem ofFamilyDensity_isAdmissible (μ : Measure (Step ι S))
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t) :
    (ofFamilyDensity r).IsAdmissible (Kernel.const S μ) where
  measurableSet_domain := MeasurableSet.univ
  measurable_density := fun i => (hr i).comp measurable_snd
  normalized := fun _ _ => hmass
  supported := by
    intro s _
    filter_upwards [hs] with ξ hξ i hi
    obtain ⟨t, ht⟩ := hξ i hi
    exact ⟨t, ht, Set.mem_univ t⟩

/-- The joint family/index kernel is constant in the parent state. -/
theorem familyChildKernel_const (μ : Measure (Step ι S)) [SFinite μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i)) (s t : S) :
    familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) s =
      familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) t := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) (fun i => (hr i).comp measurable_snd) hg,
    lintegral_familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) (fun i => (hr i).comp measurable_snd) hg]
  rfl

/-- A specified distinguished parent's joint offspring observation has the
same law at every generation and parent state, even in an arbitrary population. -/
theorem generationKernel_familyChild_const [MeasurableSingletonClass ι]
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (d : ι) (n : ℕ)
    (x : (Unit × (Fin n → ι)) → Option (S ⊕ (ofFamilyDensity r).domain))
    (p : Unit × (Fin n → ι)) (s : (ofFamilyDensity r).domain) (t : S)
    (hp : x p = some (Sum.inr s)) :
    letI := reproductionKernel_isMarkovKernel (Kernel.const S μ) (ofFamilyDensity r)
      (ofFamilyDensity_isAdmissible μ r hr hmass hs)
    (State.generationKernel (reproductionKernel (Kernel.const S μ) (ofFamilyDensity r)) n x).map
      (fun y => familyChild Subtype.val d (fun i => y (p.1, Fin.snoc p.2 i))) =
        familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) t := by
  exact (generationKernel_familyChild (Kernel.const S μ) (ofFamilyDensity r)
    (ofFamilyDensity_isAdmissible μ r hr hmass hs) d n x p s hp).trans
      (familyChildKernel_const μ r hr s t)

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
