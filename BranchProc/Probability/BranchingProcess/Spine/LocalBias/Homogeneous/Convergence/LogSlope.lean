/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Observation
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Moments
public import BranchProc.Probability.Sequence.IID.StrongLaw

namespace BranchProc

/-!
# Actual spinal logarithmic slope from the original offspring law

## Public declarations

* `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.ae_homogeneous_spineLog_slope`
  proves `log R_n / n → ∑ᵢ E_μ[rᵢ log rᵢ]` almost surely under the actual
  biased tree, from the finite original-law weighted absolute log moment.
  No sign condition or family logarithmic moment is needed.

This is Russell Lyons, *A Simple Path to Biggins' Martingale Convergence for
Branching Random Walk* (1997), (3)–(4), p. 4, corrected version of 20 April
2012, https://rdlyons.pages.iu.edu/pdf/biggins3.pdf, for arbitrary measurable
state marks and family-dependent homogeneous weights. The proof transports
Mathlib's strong law through the established actual increment product law.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching _root_.Filter
open scoped _root_.ENNReal _root_.Topology
set_option backward.isDefEq.respectTransparency false
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι]

/-- Lyons (1997), (3)–(4), corrected version p. 4: the actual log-prefix
slope is the original-law weighted log-factor mean. -/
theorem ae_homogeneous_spineLog_slope
    (μ : Measure (Step ι S)) [IsProbabilityMeasure μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hs : ∀ᵐ ξ ∂μ, ∀ i, r ξ i ≠ 0 → ∃ t, ξ i = some t)
    (hlogFactor : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ) < ∞)
    (s : S) (d : ι) :
    ∀ᵐ t ∂treeKernel (Kernel.const S μ) (ofFamilyDensity r)
      (ofFamilyDensity_isAdmissible μ r hr hmass hs) (some (Sum.inr ⟨s, Set.mem_univ s⟩)),
      Tendsto (fun n => Real.log (spineWeight (ofFamilyDensity r) d n t).toReal / (n : ℝ))
        atTop (𝓝 (∑' i, ∫ ξ, (r ξ i).toReal * Real.log (r ξ i).toReal ∂μ)) := by
  let Q := Kernel.const S μ
  let B := ofFamilyDensity r
  let hB := ofFamilyDensity_isAdmissible μ r hr hmass hs
  let v : B.domain := ⟨s, Set.mem_univ s⟩
  let ν := familyChildKernel Q B s
  let := familyChildKernel_isProbabilityMeasure Q B hB s (Set.mem_univ s)
  let X := fun p : Step ι S × ι => Real.log (r p.1 p.2).toReal
  have hrjoint : Measurable (fun p : Step ι S × ι => r p.1 p.2) :=
    measurable_from_prod_countable_left hr
  have hX : Measurable X := by fun_prop
  have hi : Integrable X ν := (integrable_familyChildKernel_iff μ r hr s hX).mpr hlogFactor
  have hraw : Integrable id (ν.map X) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hX.aemeasurable).mpr hi
  have hInc (n : ℕ) : Measurable (spineLogIncrement B d n) :=
    measurable_spineLogIncrement B hB.measurableSet_domain hB.measurable_density d n
  have hLaw : HasLaw (fun t n => spineLogIncrement B d n t) (iidSequenceLaw (ν.map X))
      (treeKernel Q B hB (some (Sum.inr v))) :=
    ⟨(measurable_pi_iff.mpr hInc).aemeasurable,
      treeKernel_spineLogIncrementPath μ r hr hmass hs s d⟩
  have ht := BranchProc.ProbabilityTheory.HasLaw.ae_tendsto_average (hX := hLaw) hraw
  have he : (∫ x : ℝ, x ∂ν.map X) = ∫ p, X p ∂ν :=
    integral_map (f := fun x : ℝ => x) hX.aemeasurable measurable_id.aestronglyMeasurable
  rw [he] at ht
  have hmean := integral_familyChildKernel_normalized μ r hr hmass s hX hi
  rw [hmean] at ht
  simpa only [sum_spineLogIncrement, smul_eq_mul, div_eq_mul_inv, mul_comm] using ht

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
