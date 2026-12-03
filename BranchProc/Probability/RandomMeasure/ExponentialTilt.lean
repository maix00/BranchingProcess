/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import BranchProc.MeasureTheory.Measure.WithDensity

namespace BranchProc

/-!
# Exponentially tilted laws of random measures

This construction starts from a law on measures over an arbitrary measurable
space.  It uses integration against each sampled measure and therefore does
not require an enumeration of its atoms or a countable ambient space.

## Public declarations

- `exponentialWeight` and `weightedImage` define
  $w(x)=e^{\theta F(x)}$ and $(w\nu)\circ F^{-1}$; `tiltedLaw` is the
  mixture of these weighted image measures under a law on measures.
- `exponentialWeight_measurable` and `weightedImage_measurable` provide the
  measurability needed for this construction; the general fixed-density
  transformation is in `MeasureTheory.Measure.WithDensity`.
- `lintegral_weightedImage` and `lintegral_tiltedLaw` give, respectively,
  $\int f\,d((w\nu)\circ F^{-1})=\int w(x)f(F(x))\,d\nu(x)$ and the
  corresponding iterated-integral formula under the law on measures.
- `tiltedLaw_eq_weightedImage_bind` identifies the mixture with the weighted
  image of the native mean measure `law.bind id`.
- `lintegral_tiltedLaw_exp_mul` and `withDensity_tiltedLaw` give
  $e^{\eta y}\,d\nu_\theta(y)=d\nu_{\theta+\eta}(y)$, with arbitrary
  outer law and no finiteness assumptions; tests may have infinite integral.
- `tilted_tiltedLaw_zero` identifies Mathlib's normalized `Measure.tilted`
  of the potential intensity with a scalar multiple of `tiltedLaw`, including
  the zero convention for nonintegrable exponentials. No second normalized
  law is defined.
- `lintegral_tiltedLaw_cancel` specializes the shift identity to `η=-θ`:
  multiplying by
  $e^{-\theta y}$ cancels the exponential tilt inside the integral.
- `HasNormalization` says the expected total exponential weight is $1$;
  `tiltedLaw_isProbability` proves that this condition makes the tilted law a
  probability measure.

The exponential shift underlying *Branching random walk*, Fudan University
lecture notes (Fall 2023), Chapter II, p. 25, Exercise 5 (author not specified
in the supplied copy), is proved here before normalization or logarithms.
The log identity for the native normalized tilt is in
`Probability.MeasureTheory.Moments.Tilted`.
-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory.RandomMeasure
open _root_.ProbabilityTheory

/-- Exponential weight associated with a real-valued measurable observation. -/
noncomputable def exponentialWeight {E : Type*} [MeasurableSpace E]
    (potential : E → ℝ) (θ : ℝ) (x : E) : ENNReal :=
  ENNReal.ofReal (Real.exp (θ * potential x))

theorem exponentialWeight_measurable
    {E : Type*} [MeasurableSpace E]
    {potential : E → ℝ} (hpotential : Measurable potential) (θ : ℝ) :
    Measurable (exponentialWeight potential θ) :=
  ((measurable_const.mul hpotential).exp).ennreal_ofReal

/-- Weight a measure exponentially and map it through the potential. -/
noncomputable def weightedImage
    {E : Type*} [MeasurableSpace E]
    (potential : E → ℝ) (θ : ℝ) (ν : Measure E) : Measure ℝ :=
  (ν.withDensity (exponentialWeight potential θ)).map potential

theorem weightedImage_measurable
    {E : Type*} [MeasurableSpace E]
    {potential : E → ℝ} (hpotential : Measurable potential) (θ : ℝ) :
    Measurable (weightedImage potential θ) := by
  exact (Measure.measurable_map potential hpotential).comp
    (Measure.measurable_withDensity_fixed
      (exponentialWeight_measurable hpotential θ))

/-- The tilted real law obtained by first sampling a measure and then sampling
from its exponentially weighted potential image. -/
noncomputable def tiltedLaw
    {E : Type*} [MeasurableSpace E]
    (potential : E → ℝ) (θ : ℝ) (law : Measure (Measure E)) : Measure ℝ :=
  law.bind (weightedImage potential θ)

theorem lintegral_weightedImage
    {E : Type*} [MeasurableSpace E]
    {potential : E → ℝ} (hpotential : Measurable potential) (θ : ℝ)
    (ν : Measure E) {f : ℝ → ENNReal} (hf : Measurable f) :
    (∫⁻ y, f y ∂weightedImage potential θ ν) =
      ∫⁻ x, exponentialWeight potential θ x * f (potential x) ∂ν := by
  rw [weightedImage, lintegral_map hf hpotential]
  simpa only [Pi.mul_apply, Function.comp_apply] using
    (lintegral_withDensity_eq_lintegral_mul ν
      (exponentialWeight_measurable hpotential θ) (hf.comp hpotential))

theorem lintegral_tiltedLaw
    {E : Type*} [MeasurableSpace E]
    {potential : E → ℝ} (hpotential : Measurable potential) (θ : ℝ)
    (law : Measure (Measure E)) {f : ℝ → ENNReal} (hf : Measurable f) :
    (∫⁻ y, f y ∂tiltedLaw potential θ law) =
      ∫⁻ ν, ∫⁻ x,
        exponentialWeight potential θ x * f (potential x) ∂ν ∂law := by
  rw [tiltedLaw, Measure.lintegral_bind
    (weightedImage_measurable hpotential θ).aemeasurable hf.aemeasurable]
  apply lintegral_congr
  intro ν
  exact lintegral_weightedImage hpotential θ ν hf

/-- Mixing the random measure first gives the same tilted law. The mean
measure is the native Giry mixture `law.bind id`; no atom enumeration or
finiteness assumption is introduced. -/
theorem tiltedLaw_eq_weightedImage_bind
    {E : Type*} [MeasurableSpace E]
    {potential : E → ℝ} (hpotential : Measurable potential) (θ : ℝ)
    (law : Measure (Measure E)) :
    tiltedLaw potential θ law = weightedImage potential θ (law.bind id) := by
  apply Measure.ext
  intro A hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
  refine (lintegral_tiltedLaw hpotential θ law
    (f := A.indicator 1) (measurable_const.indicator hA)).trans ?_
  rw [lintegral_weightedImage hpotential θ (law.bind id)
    (f := A.indicator 1) (measurable_const.indicator hA)]
  exact (Measure.lintegral_bind measurable_id.aemeasurable
    (((exponentialWeight_measurable hpotential θ).mul
      ((measurable_const.indicator hA).comp hpotential)).aemeasurable)).symm

/-- Changing the exponential parameter commutes with integration against the
random measure. No normalization, finite mass or exponential moment is needed. -/
theorem lintegral_tiltedLaw_exp_mul
    {E : Type*} [MeasurableSpace E]
    {potential : E → ℝ} (hpotential : Measurable potential) (θ η : ℝ)
    (law : Measure (Measure E)) {f : ℝ → ENNReal} (hf : Measurable f) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (η * y)) * f y
        ∂tiltedLaw potential θ law) =
      ∫⁻ y, f y ∂tiltedLaw potential (θ + η) law := by
  rw [lintegral_tiltedLaw hpotential θ law (by fun_prop),
    lintegral_tiltedLaw hpotential (θ + η) law hf]
  apply lintegral_congr
  intro ν
  apply lintegral_congr
  intro x
  simp only [exponentialWeight, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_mul]

/-- The parameter-shift identity as an equality of measures. -/
theorem withDensity_tiltedLaw
    {E : Type*} [MeasurableSpace E]
    {potential : E → ℝ} (hpotential : Measurable potential) (θ η : ℝ)
    (law : Measure (Measure E)) :
    (tiltedLaw potential θ law).withDensity
        (fun y => ENNReal.ofReal (Real.exp (η * y))) =
      tiltedLaw potential (θ + η) law := by
  apply Measure.ext
  intro A hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
  exact (lintegral_withDensity_eq_lintegral_mul (tiltedLaw potential θ law)
    (show Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (η * y))) by fun_prop)
    (g := A.indicator 1) (measurable_const.indicator hA)).trans
      (lintegral_tiltedLaw_exp_mul hpotential θ η law (measurable_const.indicator hA))

/-- Normalization uses Mathlib's existing exponential tilt of the potential
intensity measure, rather than introducing another probability-law construction.
The identity also holds when an exponential is not integrable: Mathlib's
normalized tilt and the scalar on the right both vanish. -/
theorem tilted_tiltedLaw_zero
    {E : Type*} [MeasurableSpace E]
    {potential : E → ℝ} (hpotential : Measurable potential) (θ : ℝ)
    (law : Measure (Measure E)) :
    (tiltedLaw potential 0 law).tilted (fun y => θ * y) =
      ENNReal.ofReal ((∫ y, Real.exp (θ * y) ∂tiltedLaw potential 0 law)⁻¹) •
        tiltedLaw potential θ law := by
  rw [Measure.tilted]
  have hd : (fun y : ℝ => ENNReal.ofReal
      (Real.exp (θ * y) / ∫ z, Real.exp (θ * z) ∂tiltedLaw potential 0 law)) =
      ENNReal.ofReal ((∫ z, Real.exp (θ * z) ∂tiltedLaw potential 0 law)⁻¹) •
        (fun y => ENNReal.ofReal (Real.exp (θ * y))) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
      ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
  rw [hd, withDensity_smul _ (by fun_prop), withDensity_tiltedLaw hpotential]
  simp only [zero_add]

/-- Multiplication by the reciprocal exponential weight cancels the tilt and
leaves ordinary integration against the sampled measure. -/
theorem lintegral_tiltedLaw_cancel
    {E : Type*} [MeasurableSpace E]
    {potential : E → ℝ} (hpotential : Measurable potential) (θ : ℝ)
    (law : Measure (Measure E)) {f : ℝ → ENNReal} (hf : Measurable f) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-θ * y)) * f y
        ∂tiltedLaw potential θ law) =
      ∫⁻ ν, ∫⁻ x, f (potential x) ∂ν ∂law := by
  rw [lintegral_tiltedLaw_exp_mul hpotential θ (-θ) law hf]
  simpa [exponentialWeight] using
    lintegral_tiltedLaw hpotential 0 law hf

/-- Expected total exponential mass equals one. -/
def HasNormalization
    {E : Type*} [MeasurableSpace E]
    (potential : E → ℝ) (θ : ℝ) (law : Measure (Measure E)) : Prop :=
  (∫⁻ ν, ∫⁻ x, exponentialWeight potential θ x ∂ν ∂law) = 1

theorem tiltedLaw_isProbability
    {E : Type*} [MeasurableSpace E]
    {potential : E → ℝ} (hpotential : Measurable potential) (θ : ℝ)
    (law : Measure (Measure E))
    (hnormalization : HasNormalization potential θ law) :
    IsProbabilityMeasure (tiltedLaw potential θ law) := by
  rw [isProbabilityMeasure_iff]
  rw [← lintegral_one]
  rw [lintegral_tiltedLaw hpotential θ law measurable_const]
  simpa [HasNormalization] using hnormalization

end ProbabilityTheory.RandomMeasure
