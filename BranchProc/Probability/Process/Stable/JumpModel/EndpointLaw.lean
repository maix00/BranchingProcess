/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.Stable.Basic
public import BranchProc.Probability.Distributions.InfinitelyDivisible.LevyKhintchine.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import BranchProc.MeasureTheory.Measure.Levy.Cutoff
public import BranchProc.Probability.Process.Levy.Jump.PoissonConfiguration.Endpoint
import BranchProc.Probability.Distributions.Stable.LevyMeasure.Cutoff.Drift
import BranchProc.Probability.Distributions.Stable.LevyMeasure.Cutoff.Variation
import BranchProc.Probability.Distributions.Stable.Exponent.Basic
import BranchProc.Probability.RandomMeasure.Poisson.CharacteristicFunction.LevyCutoff
import BranchProc.Probability.RandomMeasure.Poisson.Intensity.LevyCutoff

namespace BranchProc

/-!
# Endpoint law of the stable jump-sum model

For an index below one, every fixed small/large jump cutoff yields the
given strictly stable law at unit time. The proof uses the uncompensated
characteristic exponent and imposes no moment on the large jumps.

Let `Ω_s` and `Ω_b` carry independent probability measures `P_s` and `P_b`,
and let the cutoff point families be `Ks`, `Xs` and `Kb`, `Xb`. Set
`J_n(ω) = ∫ x N_s(ω.1)(d(r,x)) + ∫ x N_b(ω.2)(d(r,x))`, where
`N_s(ω_s) = poissonRandomMeasure Ks Xs ω_s` and
`N_b(ω_b) = poissonRandomMeasure Kb Xb ω_b`. For a measurable
`S ⊆ unitInterval`, let `J_n(S,ω)` be the same sum with each integrand `x`
replaced by `if r ∈ S then x else 0`. Write `λ_S(x)=|S|^{1/α}x`, where
`|S|` is the Lebesgue measure of `S`. For `0<α<1`, the pushforward laws
under the product probability measure of the two Poisson sources satisfy

\[
(P_s\otimes P_b).map(J_n)=μ,
\qquad
(P_s\otimes P_b).map(J_n(S))=μ.map(λ_S).
\]

The endpoint of the cutoff entrance path has the same law `μ` as `J_n`.

## Public declarations

* `IsStrictlyAlphaStable.law_unitTime_split_poissonRandomMeasures` identifies
  the sum of the small- and large-jump Poisson integrals with `μ`.
* `IsStrictlyAlphaStable.law_poissonEntrancePath_cutoff_top` identifies the
  cutoff entrance-path endpoint with `μ`.
* `IsStrictlyAlphaStable.law_timeWindow_split_poissonRandomMeasures` gives the
  time-window law `μ.map (x ↦ |S|^(1/α) * x)` for every measurable window `S`.
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory

attribute [local instance] Classical.propDecidable

/-- The sum of small- and large-jump Poisson integrals has the prescribed
strictly stable law at unit time for every fixed cutoff. -/
theorem IsStrictlyAlphaStable.law_unitTime_split_poissonRandomMeasures
    {α : ℝ} {μ : Measure ℝ} (h : IsStrictlyAlphaStable α μ)
    (T : LevyKhintchineTriple)
    [SigmaFinite T.levyMeasure]
    (hT : ∀ ξ : ℝ, charFun μ ξ = Complex.exp (T.exponent ξ))
    (hα : α < 1)
    {Ωs Ωb : Type} [MeasurableSpace Ωs] [MeasurableSpace Ωb]
    {Ks : ℕ → Ωs → ℕ} {Xs : ℕ → ℕ → Ωs → unitInterval × ℝ}
    {Kb : ℕ → Ωb → ℕ} {Xb : ℕ → ℕ → Ωb → unitInterval × ℝ}
    {Ps : Measure Ωs} {Pb : Measure Ωb}
    [IsProbabilityMeasure Ps] [IsProbabilityMeasure Pb]
    (n : ℕ)
    (hds : IsPoissonPointFamily Ks Xs
      ((volume : Measure unitInterval).prod
        (T.levyMeasure.restrict (smallJumpBand n))) Ps)
    (hdb : IsPoissonPointFamily Kb Xb
      ((volume : Measure unitInterval).prod
        (T.levyMeasure.restrict (largeJumpBand n))) Pb) :
    (Ps.prod Pb).map (fun ω : Ωs × Ωb =>
      (∫ z, z.2 ∂(poissonRandomMeasure Ks Xs ω.1)) +
      (∫ z, z.2 ∂(poissonRandomMeasure Kb Xb ω.2))) = μ := by
  let : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hsmall : Integrable smallJumpDisplacement T.levyMeasure :=
    integrable_smallJumpDisplacement (h.levyMeasure_integrableOn_small T hT hα)
  have hsfirst : Integrable (fun z : unitInterval × ℝ => z.2)
      ((volume : Measure unitInterval).prod
        (T.levyMeasure.restrict (smallJumpBand n))) :=
    T.isLevyMeasure.integrable_unitTime_smallJumpMark n
      (h.levyMeasure_smallJumpMoment_lt_top T hT hα)
  exact ProbabilityTheory.law_unitTime_split_poissonRandomMeasures
    T.isLevyMeasure hsmall n hds hdb hsfirst
    (T.isLevyMeasure.measure_largeJumpBand_lt_top n)
    (h.charFun_eq_exp_integral_uncompensated T hT hα)

/-- The endpoint of the actual cutoff path in the one-jump entrance
construction has the prescribed stable law. -/
theorem IsStrictlyAlphaStable.law_poissonEntrancePath_cutoff_top
    {α : ℝ} {μ : Measure ℝ} (h : IsStrictlyAlphaStable α μ)
    (T : LevyKhintchineTriple) [SigmaFinite T.levyMeasure]
    (hT : ∀ ξ : ℝ, charFun μ ξ = Complex.exp (T.exponent ξ))
    (hα : α < 1)
    {Ωs Ωb : Type} [MeasurableSpace Ωs] [MeasurableSpace Ωb]
    {Ks : ℕ → Ωs → ℕ} {Xs : ℕ → ℕ → Ωs → unitInterval × ℝ}
    {Kb : ℕ → Ωb → ℕ} {Xb : ℕ → ℕ → Ωb → unitInterval × ℝ}
    {Ps : Measure Ωs} {Pb : Measure Ωb}
    [IsProbabilityMeasure Ps] [IsProbabilityMeasure Pb]
    (n : ℕ)
    (hds : IsPoissonPointFamily Ks Xs
      ((volume : Measure unitInterval).prod
        (T.levyMeasure.restrict (smallJumpBand n))) Ps)
    (hdb : IsPoissonPointFamily Kb Xb
      ((volume : Measure unitInterval).prod
        (T.levyMeasure.restrict (largeJumpBand n))) Pb) :
    (Ps.prod Pb).map (poissonEntrancePath Ks Xs Kb Xb
      (Set.univ ×ˢ smallJumpBand n) (Set.univ ×ˢ largeJumpBand n) ⊤) = μ := by
  rw [Measure.map_congr (ae_poissonEntrancePath_cutoff_top_eq_integral n hds hdb)]
  exact h.law_unitTime_split_poissonRandomMeasures T hT hα n hds hdb

/-- For every measurable time window, the cutoff jump-sum has the stable
law at the window's elapsed clock mass. This is a one-increment law; joint
laws of disjoint windows require an additional independence argument. -/
theorem IsStrictlyAlphaStable.law_timeWindow_split_poissonRandomMeasures
    {α : ℝ} {μ : Measure ℝ} (h : IsStrictlyAlphaStable α μ)
    (T : LevyKhintchineTriple) [SigmaFinite T.levyMeasure]
    (hT : ∀ ξ : ℝ, charFun μ ξ = Complex.exp (T.exponent ξ))
    (hα : α < 1)
    {Ωs Ωb : Type} [MeasurableSpace Ωs] [MeasurableSpace Ωb]
    {Ks : ℕ → Ωs → ℕ} {Xs : ℕ → ℕ → Ωs → unitInterval × ℝ}
    {Kb : ℕ → Ωb → ℕ} {Xb : ℕ → ℕ → Ωb → unitInterval × ℝ}
    {Ps : Measure Ωs} {Pb : Measure Ωb}
    [IsProbabilityMeasure Ps] [IsProbabilityMeasure Pb]
    (n : ℕ)
    (hds : IsPoissonPointFamily Ks Xs
      ((volume : Measure unitInterval).prod
        (T.levyMeasure.restrict (smallJumpBand n))) Ps)
    (hdb : IsPoissonPointFamily Kb Xb
      ((volume : Measure unitInterval).prod
        (T.levyMeasure.restrict (largeJumpBand n))) Pb)
    (S : Set unitInterval) (hS : MeasurableSet S) :
    (Ps.prod Pb).map (fun ω : Ωs × Ωb =>
      (∫ z, (if z.1 ∈ S then z.2 else 0 : ℝ)
        ∂(poissonRandomMeasure Ks Xs ω.1)) +
      (∫ z, (if z.1 ∈ S then z.2 else 0 : ℝ)
        ∂(poissonRandomMeasure Kb Xb ω.2))) =
      μ.map (fun x => (((volume : Measure unitInterval) S).toReal ^ (1 / α)) * x) := by
  let : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hsmall : Integrable smallJumpDisplacement T.levyMeasure :=
    integrable_smallJumpDisplacement (h.levyMeasure_integrableOn_small T hT hα)
  have hsfirst : Integrable (fun z : unitInterval × ℝ => z.2)
      ((volume : Measure unitInterval).prod
        (T.levyMeasure.restrict (smallJumpBand n))) :=
    T.isLevyMeasure.integrable_unitTime_smallJumpMark n
      (h.levyMeasure_smallJumpMoment_lt_top T hT hα)
  apply ProbabilityTheory.law_timeWindow_split_poissonRandomMeasures
    T.isLevyMeasure hsmall n hds hdb hsfirst
    (T.isLevyMeasure.measure_largeJumpBand_lt_top n) S hS
  intro ξ
  let τ : ℝ := ((volume : Measure unitInterval) S).toReal
  have hτ : 0 ≤ τ := ENNReal.toReal_nonneg
  rw [charFun_map_mul, hT, h.exponent_time T hT hτ ξ,
    h.exponent_eq_integral_uncompensated T hT hα ξ]
  simp only [τ, Complex.real_smul]

end ProbabilityTheory
