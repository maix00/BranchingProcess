/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Original-law moment formulas for homogeneous spinal families

## Public declarations

In `ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

* `lintegral_familyChildKernel_family` integrates a family-only observation
  under the existing joint bias: `E_bias g(ξ)=E_μ[(∑ᵢrᵢ)g(ξ)]`.
* `integrable_familyChildKernel_iff` gives the exact original-law absolute
  moment criterion for any measurable real family/index score `g`:
  `∑ᵢ E_μ[rᵢ |g(ξ,i)|] < ∞`.
* `integrable_familyChildKernel_family_iff` gives the total-weight criterion
  `E_μ[Y |g(ξ)|] < ∞`, including `g=log⁺Y`.
* `ae_familyDensity_lt_top` derives finite individual densities from finite
  original expected total weight.
* `integral_familyChildKernel_normalized` removes the explicit density
  finiteness premise when `E_μ Y=1`.
* `integral_familyChildKernel` gives the signed mean
  `E_bias g=∑ᵢ E_μ[rᵢ g(ξ,i)]`, under score integrability and a.s. finite
  individual densities.

No independent biased family measure, offspring moment, normalized mass or
assumed independence is introduced. These formulas apply in particular to
`g(ξ,i)=log r(ξ,i)` and family-only `log⁺(∑ᵢr(ξ,i))`: the latter yields the
usual original-law `Y log⁺Y` condition. See Russell Lyons, *A Simple Path to
Biggins' Martingale Convergence for Branching Random Walk* (1997), (3) p. 4
and proof of (iv) ⇒ (iii), p. 5, corrected version of 20 April 2012,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf. These are one-step moment
identities, not an assertion of successive-observation independence.
-/

@[expose] public section
namespace ProbabilityTheory.BranchingProcess.Spine.LocalBias
open MeasureTheory Combinatorics.Branching
set_option backward.isDefEq.respectTransparency false
open scoped ENNReal
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι]

/-- Family observables are biased by total weight, using the existing joint law. -/
theorem lintegral_familyChildKernel_family (μ : Measure (Step ι S)) [SFinite μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (s : S) {g : Step ι S → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g p.1 ∂familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) s) =
      ∫⁻ ξ, (∑' i, r ξ i) * g ξ ∂μ := by
  rw [lintegral_familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) (fun i => (hr i).comp measurable_snd)
    (g := fun p => g p.1) (hg.comp measurable_fst) s]
  simp only [ofFamilyDensity, Kernel.const_apply]
  calc
    _ = ∫⁻ ξ, ∑' i, r ξ i * g ξ ∂μ :=
      (lintegral_tsum (μ := μ) (f := fun i ξ => r ξ i * g ξ)
        (fun i => ((hr i).mul hg).aemeasurable)).symm
    _ = _ := lintegral_congr fun ξ => ENNReal.tsum_mul_right

/-- The absolute moment under the joint bias is an original-law weighted sum. -/
theorem integrable_familyChildKernel_iff (μ : Measure (Step ι S)) [SFinite μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (s : S) {g : Step ι S × ι → ℝ} (hg : Measurable g) :
    Integrable g (familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) s) ↔
      (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal |g (ξ, i)| ∂μ) < ∞ := by
  rw [Integrable, and_iff_right hg.aestronglyMeasurable, HasFiniteIntegral]
  rw [lintegral_familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) (fun i => (hr i).comp measurable_snd)
    hg.eNorm]
  simp only [ofFamilyDensity, Kernel.const_apply, Real.eNorm_eq_ofReal_abs]

/-- Family-only absolute moments are weighted by the whole family mass. -/
theorem integrable_familyChildKernel_family_iff (μ : Measure (Step ι S)) [SFinite μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (s : S) {g : Step ι S → ℝ} (hg : Measurable g) :
    Integrable (fun p => g p.1)
        (familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) s) ↔
      (∫⁻ ξ, (∑' i, r ξ i) * ENNReal.ofReal |g ξ| ∂μ) < ∞ := by
  have hgm : AEStronglyMeasurable (fun p : Step ι S × ι => g p.1)
      (familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) s) :=
    (hg.comp measurable_fst).aestronglyMeasurable
  rw [Integrable, and_iff_right hgm, HasFiniteIntegral]
  simp only [Real.eNorm_eq_ofReal_abs]
  rw [lintegral_familyChildKernel_family μ r hr s
    (g := fun ξ => ENNReal.ofReal |g ξ|) (by fun_prop)]

omit [MeasurableSpace ι] in
/-- Unit expected mass already ensures finite individual local densities. -/
theorem ae_familyDensity_lt_top (μ : Measure (Step ι S))
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) ≠ ∞) (i : ι) :
    ∀ᵐ ξ ∂μ, r ξ i < ∞ := by
  filter_upwards [ae_lt_top (Measurable.tsum hr) hmass] with ξ hξ
  exact lt_of_le_of_lt (le_tsum (fun i => r ξ i) i) hξ

/-- The signed one-step score mean, with no second moments or finite offspring. -/
theorem integral_familyChildKernel (μ : Measure (Step ι S)) [SFinite μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (s : S) {g : Step ι S × ι → ℝ} (hg : Measurable g)
    (hfinite : ∀ i, ∀ᵐ ξ ∂μ, r ξ i < ∞)
    (hint : Integrable g (familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) s)) :
    (∫ p, g p ∂familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) s) =
      ∑' i, ∫ ξ, (r ξ i).toReal * g (ξ, i) ∂μ := by
  unfold familyChildKernel at hint ⊢
  rw [Kernel.sum_apply] at hint ⊢
  rw [integral_sum_measure hint]
  apply tsum_congr
  intro i
  rw [Kernel.map_apply _ (by fun_prop), integral_map (by fun_prop) hg.aestronglyMeasurable]
  have hd : Measurable (Function.uncurry
      (fun s ξ => (ofFamilyDensity r).density s ξ i)) := (hr i).comp measurable_snd
  rw [Kernel.withDensity_apply (Kernel.const S μ) hd s]
  exact integral_withDensity_eq_integral_toReal_smul (hr i) (hfinite i) _

/-- For normalized reproduction the signed mean needs no separate density
finiteness assumption; normalization supplies it. -/
theorem integral_familyChildKernel_normalized (μ : Measure (Step ι S)) [SFinite μ]
    (r : Step ι S → ι → ℝ≥0∞) (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (s : S) {g : Step ι S × ι → ℝ} (hg : Measurable g)
    (hint : Integrable g (familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) s)) :
    (∫ p, g p ∂familyChildKernel (Kernel.const S μ) (ofFamilyDensity r) s) =
      ∑' i, ∫ ξ, (r ξ i).toReal * g (ξ, i) ∂μ :=
  integral_familyChildKernel μ r hr s hg
    (ae_familyDensity_lt_top μ r hr (by rw [hmass]; exact ENNReal.one_ne_top)) hint

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
