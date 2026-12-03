/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Convergence.LogSlope
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Moments
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Density.UniformIntegrability

namespace BranchProc

/-!
# Biggins' sufficient criterion from the original homogeneous offspring law

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `uniformIntegrable_totalWeight_of_homogeneous_moments` derives UI directly
  from `E_μY=1`, support at present children, finite weighted negative log-factor
  moment, negative weighted mean log factor and `E_μ[Y log⁺Y]<∞`, where
  `Y=∑ᵢr(ξ,i)`. Actual spinal independence, identical distributions, means and
  family log moments are derived, not input assumptions.

This is the sufficient implication (iv) ⇒ (iii) in Russell Lyons, *A Simple
Path to Biggins' Martingale Convergence for Branching Random Walk* (1997),
p. 5, corrected version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf, for general family-dependent
homogeneous weights, countably many children and arbitrary measurable states.
It reuses the single local-bias immigration/UI proof and the actual spinal
family product law. No supercritical count condition is needed for this
sufficient mean-one assertion. No converse is asserted here.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching
open scoped _root_.ENNReal
set_option backward.isDefEq.respectTransparency false
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

/-- Lyons (1997), (iv) ⇒ (iii), corrected version p. 5: original-law
logarithmic moments and negative drift imply uniform
integrability, with all actual spinal distribution premises derived. -/
theorem uniformIntegrable_totalWeight_of_homogeneous_moments
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (hlogFactorNeg : (∑' i, ∫⁻ ξ, r ξ i *
      ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0) ∂μ) < ∞)
    (hdrift : (∑' i, ∫ ξ, (r ξ i).toReal * Real.log (r ξ i).toReal ∂μ) < 0)
    (hlogFamily : (∫⁻ ξ, (∑' i, r ξ i) *
      ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ) < ∞)
    (s : S) :
    UniformIntegrable
      (fun n t => (totalWeight (ofFamilyDensity r) n (State.treeHistory n t)).toReal)
      1 (State.treeKernel (Kernel.const S μ) (some s)) := by
  classical
  have hlogFactor := weighted_logMoment_lt_top_of_negativePart_and_family μ r hr
    (hmass.trans_ne ENNReal.one_ne_top) hlogFactorNeg hlogFamily
  have hι : Nonempty ι := by
    by_contra hn
    have : IsEmpty ι := not_nonempty_iff.mp hn
    simp at hmass
  let d : ι := Classical.choice hι
  let Q := Kernel.const S μ
  let B := ofFamilyDensity r
  let hB := ofFamilyDensity_isAdmissible μ r hr hmass hs
  let v : B.domain := ⟨s, Set.mem_univ s⟩
  let P := treeKernel Q B hB (some (Sum.inr v))
  let ν := familyChildKernel Q B s
  let := familyChildKernel_isProbabilityMeasure Q B hB s (Set.mem_univ s)
  let F := fun (t : List ι → Option (S ⊕ B.domain)) n =>
    generationFamilyChild Subtype.val d n (fun p => t (List.ofFn p.2))
  have hF (n : ℕ) : Measurable (fun t => F t n) := by fun_prop
  have hmap : P.map F = iidSequenceLaw ν := treeKernel_spineFamilyPath μ r hr hmass hs s d
  have hcoord (n : ℕ) : P.map (fun t => F t n) = ν := by
    have he := congrArg (Measure.map (fun x : ℕ → Step ι S × ι => x n)) hmap
    rw [Measure.map_map (by fun_prop) (by fun_prop), iidSequenceLaw_map_apply] at he
    exact he
  have hident (n : ℕ) : IdentDistrib (fun t => F t n) id P ν :=
    ⟨(hF n).aemeasurable, measurable_id.aemeasurable, by simpa using hcoord n⟩
  let Y := fun p : Step ι S × ι => (∑' i, r p.1 i).toReal
  have hY : Measurable Y := ((Measurable.tsum hr).comp measurable_fst).ennreal_toReal
  have hactual := ae_homogeneous_spineScores μ r hr hmass hs s d
  have hyeq (n : ℕ) : (fun t => Y (F t n)) =ᵐ[P]
      (fun t => (spineFamilyWeight B d n t).toReal) :=
    hactual.mono fun t ht => congrArg ENNReal.toReal (ht n).1.symm
  have hy (n : ℕ) : IdentDistrib (fun t => (spineFamilyWeight B d n t).toReal) Y P ν :=
    (IdentDistrib.of_ae_eq ((hY.comp (hF n)).aemeasurable) (hyeq n)).symm.trans
      ((hident n).comp hY)
  have hlog : Integrable (fun p : Step ι S × ι => max (Real.log (Y p)) 0) ν := by
    have hg : Measurable (fun ξ : Step ι S => max (Real.log (∑' i, r ξ i).toReal) 0) := by
      have hsum : Measurable (fun ξ => ∑' i, r ξ i) := Measurable.tsum hr
      fun_prop
    apply (integrable_familyChildKernel_family_iff μ r hr s hg).mpr
    simpa only [abs_of_nonneg (le_max_right (α := ℝ) _ 0)] using hlogFamily
  have hlogActual : Integrable (fun t =>
      max (Real.log (spineFamilyWeight B d 0 t).toReal) 0) P :=
    ((hy 0).comp (show Measurable (fun x : ℝ => max (Real.log x) 0) from by fun_prop)).integrable_iff.mpr hlog
  exact uniformIntegrable_totalWeight_of_negative_spineSlope Q B hB v d hdrift
    (ae_homogeneous_spineLog_slope μ r hr hmass hs hlogFactor s d)
    (fun n => (hy n).trans (hy 0).symm) hlogActual

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
