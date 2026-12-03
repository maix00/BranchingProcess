/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.Homogeneous.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace BranchProc

/-!
# Original-law moment formulas for homogeneous spinal families

## Public declarations

In `BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias`:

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
* `weighted_logMoment_lt_top_of_negativePart_and_family`: a finite weighted
  negative logarithmic moment and finite family `Y log⁺Y` imply the full
  weighted absolute logarithmic moment is finite.
* `logMoment_ne_zero_of_supercritical_positiveWeightCount`: unit expected
  weight and mean positive-weight child count greater than one exclude the
  zero-increment degeneracy.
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
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.Combinatorics.Branching
set_option backward.isDefEq.respectTransparency false
open scoped _root_.ENNReal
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

omit [MeasurableSpace ι] in
/-- The positive selected log-factor moment is controlled by family `Y log⁺Y`.
Consequently only a negative selected-log moment is needed in addition to
that family moment. No probability or finite offspring assumption is used. -/
theorem weighted_logMoment_lt_top_of_negativePart_and_family
    (μ : Measure (Step ι S)) (r : Step ι S → ι → ℝ≥0∞)
    (hr : ∀ i, Measurable (r · i))
    (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) ≠ ∞)
    (hneg : (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0) ∂μ) < ∞)
    (hfamily : (∫⁻ ξ, (∑' i, r ξ i) *
      ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ) < ∞) :
    (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ) < ∞ := by
  have hm (i : ι) : Measurable (fun ξ => r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal|) := by fun_prop
  have hn (i : ι) : Measurable
      (fun ξ => r ξ i * ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0)) := by fun_prop
  have hb : ∀ᵐ ξ ∂μ,
      (∑' i, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal|) ≤
        (∑' i, r ξ i * ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0)) +
        (∑' i, r ξ i) * ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) := by
    filter_upwards [ae_lt_top (Measurable.tsum hr) hmass] with ξ hξ
    calc
      _ ≤ ∑' i, (r ξ i * ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0) +
          r ξ i * ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0)) := by
        apply tsum_le_tsum
        intro i
        have hri : r ξ i < ∞ := lt_of_le_of_lt (le_tsum (fun i => r ξ i) i) hξ
        have hlog : Real.log (r ξ i).toReal ≤ max (Real.log (∑' i, r ξ i).toReal) 0 := by
          by_cases hz : r ξ i = 0
          · simp only [hz, ENNReal.toReal_zero, Real.log_zero]
            exact le_max_right _ _
          · exact (Real.log_le_log (ENNReal.toReal_pos hz hri.ne)
              (ENNReal.toReal_mono hξ.ne (le_tsum (fun i => r ξ i) i))).trans (le_max_left _ _)
        have hab : |Real.log (r ξ i).toReal| ≤
            max (-Real.log (r ξ i).toReal) 0 + max (Real.log (∑' i, r ξ i).toReal) 0 := by
          rw [abs_le]
          constructor <;> linarith [le_max_left (-Real.log (r ξ i).toReal) 0,
            le_max_right (-Real.log (r ξ i).toReal) 0,
            le_max_right (Real.log (∑' i, r ξ i).toReal) 0]
        dsimp only
        rw [← mul_add, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
        exact mul_le_mul le_rfl (ENNReal.ofReal_le_ofReal hab) zero_le zero_le
      _ = _ := by rw [tsum_add, ENNReal.tsum_mul_right]
  calc
    _ = ∫⁻ ξ, ∑' i, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ :=
      (lintegral_tsum (fun i => (hm i).aemeasurable)).symm
    _ ≤ ∫⁻ ξ, (∑' i, r ξ i * ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0)) +
        (∑' i, r ξ i) * ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ :=
      lintegral_mono_ae hb
    _ = (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal (max (-Real.log (r ξ i).toReal) 0) ∂μ) +
        ∫⁻ ξ, (∑' i, r ξ i) * ENNReal.ofReal (max (Real.log (∑' i, r ξ i).toReal) 0) ∂μ := by
      rw [lintegral_add_left (Measurable.tsum hn), lintegral_tsum (fun i => (hn i).aemeasurable)]
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨hneg, hfamily⟩

omit [MeasurableSpace ι] in
/-- Supercriticality of the **positive-weight** child count excludes zero
selected logarithmic increments. Physical offspring count alone is insufficient
when zero weights are allowed. This is the nondegeneracy role of the source
supercriticality assumption in Lyons (1997), corrected version pp. 1–2, 4. -/
theorem logMoment_ne_zero_of_supercritical_positiveWeightCount
    (μ : Measure (Step ι S)) (r : Step ι S → ι → ℝ≥0∞)
    (hr : ∀ i, Measurable (r · i)) (hmass : (∫⁻ ξ, ∑' i, r ξ i ∂μ) = 1)
    (hcount : 1 < ∫⁻ ξ, ∑' i, if r ξ i = 0 then (0 : ℝ≥0∞) else 1 ∂μ) :
    (∑' i, ∫⁻ ξ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ) ≠ 0 := by
  classical
  intro hz
  have he (i : ι) : ∀ᵐ ξ ∂μ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| = 0 := by
    apply (lintegral_eq_zero_iff' (by fun_prop)).mp
    exact le_antisymm (by
      rw [← hz]
      exact le_tsum (fun i => ∫⁻ ξ, r ξ i * ENNReal.ofReal |Real.log (r ξ i).toReal| ∂μ) i) bot_le
  have heq : (fun ξ => ∑' i, if r ξ i = 0 then (0 : ℝ≥0∞) else 1) =ᵐ[μ]
      (fun ξ => ∑' i, r ξ i) := by
    filter_upwards [ae_all_iff.mpr he,
      ae_lt_top (Measurable.tsum hr) (hmass.trans_ne ENNReal.one_ne_top)] with ξ he hf
    apply tsum_congr
    intro i
    by_cases hi : r ξ i = 0
    · simp [hi]
    have hlog : Real.log (r ξ i).toReal = 0 := by
      have hh := (mul_eq_zero.mp (he i)).resolve_left hi
      have hle := ENNReal.ofReal_eq_zero.mp hh
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    have hri : r ξ i ≠ ∞ := (lt_of_le_of_lt (le_tsum (fun i => r ξ i) i) hf).ne
    have hone := Real.eq_one_of_pos_of_log_eq_zero (ENNReal.toReal_pos hi hri) hlog
    have hweight : r ξ i = 1 := by
      rw [← ENNReal.ofReal_toReal hri, hone, ENNReal.ofReal_one]
    simp [hweight]
  have hh := lintegral_congr_ae heq
  rw [hmass] at hh
  exact (lt_irrefl (1 : ℝ≥0∞)) (hcount.trans_eq hh)

end ProbabilityTheory.BranchingProcess.Spine.LocalBias
