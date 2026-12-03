/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.PointMeasure.Basic
public import BranchProc.Probability.RandomMeasure.ExponentialTilt
public import BranchProc.Probability.BranchingProcess.Offspring.Count
public import BranchProc.Probability.Distributions.Moments.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import BranchProc.Probability.MeasureTheory.Moments.ExponentialMoment
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

namespace BranchProc

/-!
# Non-degeneracy of the one-step spine law

Boundary normalization makes the exponentially tilted point-process law a
probability measure. If its second moment vanished, it would be concentrated
at zero. The cancellation identity for the tilted law would then identify the
expected offspring count with the boundary weight, contradicting
supercriticality.

Let `\widetilde μ = tiltedPotentialLaw realPotential (-1) (μ :
Measure (Step ι ℝ))`.  Boundary normalization and supercriticality imply

\[
0<\int^- \operatorname{ENNReal.ofReal}(y^2)\,
  \partial\widetilde\mu.
\]

The mechanism is that a zero second moment forces the expected number of
children to be one:

\[
\int^- \operatorname{ENNReal.ofReal}(y^2)\,
  \partial\widetilde\mu=0
\quad\Longrightarrow\quad
\mu.\operatorname{expectedChildCount}=1.
\]

Thus, when `\widetilde μ` has a centered finite second moment `σ²`, its real
second-moment parameter is strictly positive as well.

## Public declarations

* `isSupercritical_of_centered_positive_spineSecondMoment` derives the same
  conclusion from any strictly positive centered second-moment parameter.
* `isSupercritical_of_centered_nonzero_spine` proves the converse structural
  implication: an integrable centered nonzero spine forces `E[#Ξ]>1`, for
  arbitrary measurable marks and potentials, without nonempty offspring.


`expectedPointMass_eq_one_of_zero_tiltedSecondMoment` shows that boundary
normalization together with
`∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ tiltedLaw = 0` forces the expected total point
mass to equal `1`. Its offspring specialization
`expectedChildCount_eq_one_of_zero_spineSecondMoment` identifies the expected
child count with `1` under the boundary normalization. Consequently,
`spine_lintegral_secondMoment_pos_of_normalized_supercritical` proves that the
tilted spine law has strictly positive extended second moment whenever the
offspring law is supercritical. Given a centered finite second moment,
`spine_secondMoment_pos_of_normalized_supercritical` transfers this to strict
positivity of its real variance parameter.
-/

open _root_.MeasureTheory
open scoped _root_.ENNReal

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.RandomMeasure
open _root_.BranchProc.Combinatorics.Branching

/-- If a point-process law has boundary normalization and its tilted law has
zero second moment, then the expected total point mass is exactly one. -/
theorem expectedPointMass_eq_one_of_zero_tiltedSecondMoment
    {E : Type*} [MeasurableSpace E]
    {potential : E → ℝ} (hpotential : Measurable potential)
    (law : Measure (Measure E))
    (hnormalized : RandomMeasure.HasNormalization potential (-1) law)
    (hsecond : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂
      RandomMeasure.tiltedLaw potential (-1) law = 0) :
    ∫⁻ ν, ν Set.univ ∂law = 1 := by
  let Q := RandomMeasure.tiltedLaw potential (-1) law
  have hQae : ∀ᵐ y ∂Q, y = 0 := by
    exact ProbabilityTheory.ae_eq_zero_of_lintegral_sq_eq_zero
      (by simpa [Q] using hsecond)
  have hQprob : IsProbabilityMeasure Q := by
    dsimp [Q]
    exact RandomMeasure.tiltedLaw_isProbability hpotential (-1) law hnormalized
  have hexp : ∫⁻ y, ENNReal.ofReal (Real.exp y) ∂Q = 1 := by
    calc
      (∫⁻ y, ENNReal.ofReal (Real.exp y) ∂Q) =
          ∫⁻ y, (1 : ℝ≥0∞) ∂Q := by
            apply lintegral_congr_ae
            filter_upwards [hQae] with y hy
            simp [hy]
      _ = 1 := by rw [lintegral_one, hQprob.measure_univ]
  have hcancel := RandomMeasure.lintegral_tiltedLaw_cancel
    hpotential (-1) law (f := fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const
  have hmass :
      (∫⁻ ν, ∫⁻ x, (1 : ℝ≥0∞) ∂ν ∂law) = 1 := by
    calc
      (∫⁻ ν, ∫⁻ x, (1 : ℝ≥0∞) ∂ν ∂law) =
          ∫⁻ y, ENNReal.ofReal (Real.exp y) ∂Q := by
            simpa [Q] using hcancel.symm
      _ = 1 := hexp
  have hmassEq :
      (∫⁻ ν, ∫⁻ x, (1 : ℝ≥0∞) ∂ν ∂law) =
        ∫⁻ ν, ν Set.univ ∂law := by
    apply lintegral_congr
    intro ν
    exact lintegral_one
  rw [← hmassEq]
  exact hmass

/-- For a real-mark offspring law, zero second moment of the one-step spine
law forces the expected offspring count to equal the boundary weight. -/
theorem expectedChildCount_eq_one_of_zero_spineSecondMoment
    {ι : Type*} [Countable ι]
    (μ : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ι ℝ)
    (hnormalized : HasBoundaryNormalization realPotential
      (μ : Measure (Step ι ℝ)))
    (hsecond : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂
      tiltedPotentialLaw realPotential (-1) (μ : Measure (Step ι ℝ)) = 0) :
    μ.expectedChildCount = 1 := by
  have hpointNormalized := pointMeasure_hasNormalization realPotential
    (μ : Measure (Step ι ℝ)) hnormalized
  have hpointNormalized' : RandomMeasure.HasNormalization realPotential (-1)
      (μ.pointMeasureLaw : Measure (Measure ℝ)) := by
    rw [ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.pointMeasureLaw_toMeasure]
    exact hpointNormalized
  have hlaw := pointMeasure_tiltedLaw_eq_tiltedPotentialLaw realPotential (-1)
    (μ : Measure (Step ι ℝ))
  have hlaw' :
      RandomMeasure.tiltedLaw realPotential (-1)
          (μ.pointMeasureLaw : Measure (Measure ℝ)) =
        tiltedPotentialLaw realPotential (-1) (μ : Measure (Step ι ℝ)) := by
    rw [ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.pointMeasureLaw_toMeasure]
    exact hlaw
  have hsecondPoint :
      ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂
        RandomMeasure.tiltedLaw realPotential (-1)
          (μ.pointMeasureLaw : Measure (Measure ℝ)) = 0 := by
    rw [hlaw']
    exact hsecond
  have hmass := expectedPointMass_eq_one_of_zero_tiltedSecondMoment
    realPotential.measurable_toFun
    (μ.pointMeasureLaw : Measure (Measure ℝ)) hpointNormalized' hsecondPoint
  rw [ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.expectedChildCount_eq_lintegral_pointMeasureLaw_totalMass]
  exact hmass

/-- Boundary normalization and supercriticality rule out a degenerate spine
increment law. This is the extended second-moment positivity needed before
choosing its finite variance parameter. -/
theorem spine_lintegral_secondMoment_pos_of_normalized_supercritical
    {ι : Type*} [Countable ι]
    (μ : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ι ℝ)
    (hnormalized : HasBoundaryNormalization realPotential
      (μ : Measure (Step ι ℝ)))
    (hsupercritical : μ.IsSupercritical) :
    0 < ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂
      tiltedPotentialLaw realPotential (-1) (μ : Measure (Step ι ℝ)) := by
  by_contra hnot
  have hzero :
      ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂
        tiltedPotentialLaw realPotential (-1) (μ : Measure (Step ι ℝ)) = 0 :=
    le_antisymm (le_of_not_gt hnot) zero_le
  have hcount := expectedChildCount_eq_one_of_zero_spineSecondMoment
    μ hnormalized hzero
  change 1 < μ.expectedChildCount at hsupercritical
  rw [hcount] at hsupercritical
  exact (lt_irrefl 1 hsupercritical)

/-- Under the usual finite-second-moment premise, the spine's real second
moment is strictly positive. This packages the extended-moment
non-degeneracy with the integrability needed to identify it with the Bochner
integral in `IsCenteredSecondMoment`. -/
theorem spine_secondMoment_pos_of_normalized_supercritical
    {ι : Type*} [Countable ι]
    (μ : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ι ℝ)
    (hnormalized : HasBoundaryNormalization realPotential
      (μ : Measure (Step ι ℝ)))
    (hsupercritical : μ.IsSupercritical)
    {variance : ℝ}
    (hspineMoment : ProbabilityTheory.IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) (μ : Measure (Step ι ℝ))) variance)
    (hsquare : Integrable
      (fun y : ℝ => y ^ 2)
      (tiltedPotentialLaw realPotential (-1) (μ : Measure (Step ι ℝ)))) :
    0 < variance :=
  ProbabilityTheory.positive_realSecondMoment_of_positive_lintegral
    hspineMoment hsquare
    (spine_lintegral_secondMoment_pos_of_normalized_supercritical
      μ hnormalized hsupercritical)

/-- A centered nondegenerate normalized spine forces supercritical offspring,
without a nonempty-offspring assumption or any positive exponential moment.
The cancellation identity gives `E[#Ξ]=E_spine[exp X]>1`; the strict inequality
is Mathlib's strict Jensen inequality, allowing an infinite right-hand side. -/
theorem isSupercritical_of_centered_nonzero_spine
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (μ : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ι X)
    (φ : Potential X) (hnormalized : HasBoundaryNormalization φ (μ : Measure (Step ι X)))
    (hint : Integrable (fun x : ℝ => x)
      (tiltedPotentialLaw φ (-1) (μ : Measure (Step ι X))))
    (hcenter : (∫ x, x ∂tiltedPotentialLaw φ (-1) (μ : Measure (Step ι X))) = 0)
    (hnonzero : ¬∀ᵐ x ∂tiltedPotentialLaw φ (-1) (μ : Measure (Step ι X)), x = 0) :
    μ.IsSupercritical := by
  let ν := tiltedPotentialLaw φ (-1) (μ : Measure (Step ι X))
  let := tiltedPotentialLaw_isProbability φ (μ : Measure (Step ι X)) hnormalized
  have hstrict := ProbabilityTheory.one_lt_lintegral_exp_of_centered_not_ae_zero
    ν id hint hcenter hnonzero
  have hcancel := RandomMeasure.lintegral_tiltedLaw_cancel φ.measurable_toFun (-1)
    ((μ.pointMeasureLaw : ProbabilityMeasure (Measure X)) : Measure (Measure X))
    (f := fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const
  rw [ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.pointMeasureLaw_toMeasure,
    pointMeasure_tiltedLaw_eq_tiltedPotentialLaw] at hcancel
  simp only [neg_neg, one_mul, mul_one, lintegral_one] at hcancel
  change 1 < μ.expectedChildCount
  rw [expectedChildCount_eq_lintegral_pointMeasureLaw_totalMass]
  rw [ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.pointMeasureLaw_toMeasure]
  rw [← hcancel]
  exact hstrict

/-- A positive centered spinal second moment is enough for supercriticality.
Positivity makes the Bochner square integral nonzero, which supplies square
integrability; strict Jensen is invoked through the nonzero-spine theorem.
No nonempty-offspring assumption is used. -/
theorem isSupercritical_of_centered_positive_spineSecondMoment
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (μ : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ι X)
    (φ : Potential X) (hnormalized : HasBoundaryNormalization φ (μ : Measure (Step ι X)))
    {v : ℝ} (hv : 0 < v)
    (hspine : ProbabilityTheory.IsCenteredSecondMoment
      (tiltedPotentialLaw φ (-1) (μ : Measure (Step ι X))) v) :
    μ.IsSupercritical := by
  let ν := tiltedPotentialLaw φ (-1) (μ : Measure (Step ι X))
  let := tiltedPotentialLaw_isProbability φ (μ : Measure (Step ι X)) hnormalized
  have hs : Integrable (fun x : ℝ => x ^ 2) ν := by
    apply Integrable.of_integral_ne_zero
    rw [hspine.2]
    exact hv.ne'
  have hi : Integrable (fun x : ℝ => x) ν :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 hs).integrable (by norm_num)
  have hnonzero : ¬∀ᵐ x ∂ν, x = 0 := by
    intro hz
    have he : (∫ x, x ^ 2 ∂ν) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      simp [hx]
    rw [hspine.2] at he
    exact hv.ne' he
  exact isSupercritical_of_centered_nonzero_spine μ φ hnormalized hi hspine.1 hnonzero

end ProbabilityTheory.BranchingRandomWalk.Spine

end
