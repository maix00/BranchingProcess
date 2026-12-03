/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.Law
public import BranchProc.Probability.BranchingRandomWalk.Step.PointMeasure.Basic
public import BranchProc.Probability.RandomMeasure.ExponentialTilt

namespace BranchProc

/-!
# Point-measure representation of the spine increment law

The abstract tilted law integrates against a random measure and has no atom
enumeration parameter.  A countable-slot branching step maps to that law, and
the resulting measure agrees with the slotwise construction.

For a step law `μ` and measurable `f : ℝ → [0,∞]`, put
`R_{φ,θ,μ} = RandomMeasure.tiltedLaw φ θ (μ.map stepPointMeasure)`.
Its defining integral identity is

\[
\int^- f(y)\,dR_{\varphi,\theta,\mu}(y)
=\int^- \sum'_{i:\iota} w_{\varphi,\theta}(\xi,i)
  f(V_\varphi(\xi,i))\,d\mu(\xi),
\]

where `w_{φ,θ}(ξ,i) = realizedPotentialWeight φ θ ξ i` and
`V_φ(ξ,i) = ξ.potentialValue' φ i`.  Boundary normalization at `θ=-1`
makes the random-measure tilted law a probability measure.

## Public declarations

- `lintegral_pointMeasure_tiltedLaw`: expresses the integrated exponential
  potential weight by integration against the offspring random measure.
- `pointMeasure_tiltedLaw_eq_tiltedPotentialLaw`: the random-measure tilted
  law agrees with the law obtained by summing over child slots.
- `pointMeasure_hasNormalization` and
  `pointMeasure_tiltedLaw_isProbability`: transfer unit expected exponential
  mass at arbitrary real `θ` to the random-measure representation and show
  its tilted law is a probability measure. No offspring moment is required.
-/

open _root_.MeasureTheory
open scoped _root_.ENNReal

@[expose] public section

namespace ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.ProbabilityTheory

open _root_.BranchProc.Combinatorics.Branching _root_.MeasureTheory

theorem lintegral_pointMeasure_tiltedLaw
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (θ : ℝ)
    (μ : Measure (Combinatorics.Branching.Step ι X))
    {f : ℝ → ENNReal} (hf : Measurable f) :
    (∫⁻ y, f y ∂RandomMeasure.tiltedLaw φ θ
        (μ.map stepPointMeasure)) =
      ∫⁻ ξ, ∑' i : ι, realizedPotentialWeight φ θ ξ i *
        f (ξ.potentialValue' φ i) ∂μ := by
  rw [RandomMeasure.lintegral_tiltedLaw φ.measurable_toFun θ _ hf]
  have hintegrand : Measurable (fun x : X =>
      RandomMeasure.exponentialWeight φ θ x * f (φ x)) :=
    (RandomMeasure.exponentialWeight_measurable φ.measurable_toFun θ).mul
      (hf.comp φ.measurable_toFun)
  have hmeasureFunctional : Measurable (fun ν : Measure X =>
      ∫⁻ x, RandomMeasure.exponentialWeight φ θ x * f (φ x) ∂ν) :=
    Measure.measurable_lintegral hintegrand
  rw [lintegral_map hmeasureFunctional stepPointMeasure_measurable]
  apply lintegral_congr
  intro ξ
  exact lintegral_stepPointMeasure_potential φ θ ξ hf

theorem pointMeasure_tiltedLaw_eq_tiltedPotentialLaw
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (θ : ℝ)
    (μ : Measure (Combinatorics.Branching.Step ι X)) :
    RandomMeasure.tiltedLaw φ θ (μ.map stepPointMeasure) =
      tiltedPotentialLaw φ θ μ := by
  ext s hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  calc
    (∫⁻ a, s.indicator 1 a
        ∂RandomMeasure.tiltedLaw φ θ (μ.map stepPointMeasure)) =
        ∫⁻ ξ, ∑' i : ι, realizedPotentialWeight φ θ ξ i *
          s.indicator 1 (ξ.potentialValue' φ i) ∂μ :=
      lintegral_pointMeasure_tiltedLaw φ θ μ
        (measurable_const.indicator hs)
    _ = ∫⁻ a, s.indicator 1 a ∂tiltedPotentialLaw φ θ μ :=
      (lintegral_tiltedPotentialLaw φ θ μ _
        (measurable_const.indicator hs)).symm

theorem pointMeasure_hasNormalization
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) {θ : ℝ}
    (μ : Measure (Combinatorics.Branching.Step ι X))
    (hnormalization : (∫⁻ ξ, totalPotentialWeight φ θ ξ ∂μ) = 1) :
    RandomMeasure.HasNormalization φ θ (μ.map stepPointMeasure) := by
  unfold RandomMeasure.HasNormalization
  have hintegrand : Measurable (fun x : X =>
      RandomMeasure.exponentialWeight φ θ x) :=
    RandomMeasure.exponentialWeight_measurable φ.measurable_toFun θ
  have hmeasureFunctional : Measurable (fun ν : Measure X =>
      ∫⁻ x, RandomMeasure.exponentialWeight φ θ x ∂ν) :=
    Measure.measurable_lintegral hintegrand
  rw [lintegral_map hmeasureFunctional stepPointMeasure_measurable]
  simp_rw [show ∀ ξ : Combinatorics.Branching.Step ι X,
      (∫⁻ x, RandomMeasure.exponentialWeight φ θ x
          ∂stepPointMeasure ξ) = totalPotentialWeight φ θ ξ by
    intro ξ
    simpa only [mul_one, totalPotentialWeight] using
      (lintegral_stepPointMeasure_potential φ θ ξ
        (f := fun _ => 1) measurable_const)]
  exact hnormalization

theorem pointMeasure_tiltedLaw_isProbability
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) {θ : ℝ}
    (μ : Measure (Combinatorics.Branching.Step ι X))
    (hnormalization : (∫⁻ ξ, totalPotentialWeight φ θ ξ ∂μ) = 1) :
    IsProbabilityMeasure
      (RandomMeasure.tiltedLaw φ θ (μ.map stepPointMeasure)) :=
  RandomMeasure.tiltedLaw_isProbability φ.measurable_toFun θ
    (μ.map stepPointMeasure) (pointMeasure_hasNormalization φ μ hnormalization)

end ProbabilityTheory.BranchingRandomWalk.Spine
