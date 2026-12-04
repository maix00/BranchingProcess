/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.VariableUpper
public import BranchProc.Probability.Process.RandomWalk.Path.Window.ContinuousBoundary
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.ContinuousBoundary
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.ClosedGrid
public import BranchProc.Analysis.Asymptotics.Sequence.Exponential.LogRate
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Stable.Normalization
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility

namespace BranchProc

/-!
# Continuous-corridor probabilities uniform over every initial position

## Public declarations

* `ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.eventually_closedGridProbability_le_exp_of_stableDomain`:
  for continuous f<g, raw scalar stable attraction and a small-deviation
  scale, every D>d C 2^α∫(g−f)^(-α) eventually bounds all initial positions
  by `P(f(j/n)≤x+S_j/a_n≤g(j/n),0≤j≤n)≤exp(D n/κ_X(a_n))`.
  No initial-interior, mark-tail or increment-moment assumption is needed.
* `ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.exists_sup_closedGridLogRate_of_stableDomain`:
  the supremum over all initial positions is eventually positive and has
  normalized logarithmic rate d C 2^α∫(g−f)^(-α). No condition that the
  initial section contain zero is needed: its midpoint supplies the lower bound.
  Lower and upper estimates share the same escape witness.

The variable-horizon range-partition theorem supplies the public upper bound.
The original finite-initial-cover proof of B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Corollary 2.5, p.5 (published Corollary 2.1, p.372), is independently retained
in Research. In that proof a finite cover of
[f(0),g(0)] and enlarged unmarked corridors give the upper bound; starts
outside that interval give the empty event. The original escape constant
C (halfwidth one) and raw clock d are retained, rather than identified
with the printed unit-width C_* without a scale conversion.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The upper direction of Mallein v2 Corollary 2.5, with the actual raw clock. -/
theorem eventually_closedGridProbability_le_exp_of_stableDomain
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α d C : ℝ} {normalization scale : ℕ → ℝ}
    {R : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure R]
    (hsmall : Asymptotics.IsSmallDeviationScale scale normalization)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hd : 0 < d)
    (hclock : Tendsto (fun n : ℕ => stableScaleTime α ν (normalization n) / (n : ℝ))
      atTop (𝓝 d)) (hEscape : HasStableProcessEscapeRate α μ R C)
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    {D : ℝ} (hD : d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper < D) :
    ∀ᶠ n : ℕ in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν (closedGridCorridorEvent lower upper scale n initial) ≤
        ENNReal.ofReal (Real.exp (D * (n : ℝ) / stableScaleTime α ν (scale n))) := by
  have hStable := hEscape.isStableClockProcessLaw.strictlyStable.isAlphaStable
  have h := eventually_variableClosedGridProbability_le_exp_of_stableDomain ν hDOA hEscape hd
    hclock lower upper hw (fun _ => lower) (fun _ => upper)
    (fun ε hε => Eventually.of_forall (fun n t => by linarith))
    (fun ε hε => Eventually.of_forall (fun n t => by linarith)) hD
    scale id hsmall.tendsto_atTop (eventually_gt_atTop (0 : ℕ))
    (tendsto_stableScaleTime_div_of_smallDeviationScale hsmall hStable hDOA)
  exact h

/-- Mallein v2 Corollary 2.5, with a derived raw-clock constant and the actual full grid. -/
theorem exists_sup_closedGridLogRate_of_stableDomain
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ (lower upper : C(unitInterval, ℝ)), (∀ t, lower t < upper t) →
          ∀ (scale : ℕ → ℝ), Asymptotics.IsSmallDeviationScale scale B →
          let probability := fun n => ⨆ x : ℝ,
            iidSequenceLaw ν (closedGridCorridorEvent lower upper scale n x)
          (∀ᶠ n : ℕ in atTop, 0 < (probability n).toReal) ∧
          Tendsto (fun n => stableScaleTime α ν (scale n) / (n : ℝ) *
            Real.log (probability n).toReal) atTop
            (𝓝 (d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper)) := by
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hLower⟩ :=
    exists_closedGridCorridorLowerRate_of_stableDomain ν hDOA hStable hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro lower upper hw scale hsmall
  dsimp only
  let κ := fun n => stableScaleTime α ν (scale n)
  let L := d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper
  let probability := fun n => ⨆ x : ℝ,
    iidSequenceLaw ν (closedGridCorridorEvent lower upper scale n x)
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos hStable.alpha_le_two
      (hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
        (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable))).comp hsmall.tendsto_atTop
  have hLowerBound : ∀ D < L, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (D / (κ n / (n : ℝ)))) ≤ probability n := by
    intro D hD
    have h := hLower lower upper ((lower ⊥ + upper ⊥) / 2) D hw
      (by linarith [hw ⊥]) (by linarith [hw ⊥]) hD scale hsmall.tendsto_atTop
      (tendsto_stableScaleTime_div_of_smallDeviationScale hsmall hStable hDOA)
    filter_upwards [h] with n hn
    refine le_trans ?_ (le_iSup (fun x : ℝ =>
      iidSequenceLaw ν (closedGridCorridorEvent lower upper scale n x)) ((lower ⊥ + upper ⊥) / 2))
    simpa only [div_div_eq_mul_div] using hn
  have hUpperBound : ∀ D > L, ∀ᶠ n : ℕ in atTop,
      probability n ≤ ENNReal.ofReal (Real.exp (D / (κ n / (n : ℝ)))) := by
    intro D hD
    have h := eventually_closedGridProbability_le_exp_of_stableDomain hsmall hDOA
      hd hclock hEscape lower upper hw hD
    filter_upwards [h] with n hn
    apply iSup_le
    intro x
    simpa only [div_div_eq_mul_div] using hn x
  exact Asymptotics.tendsto_mul_log_of_eventually_exp_bounds
    (by filter_upwards [hκ.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hk hn
        exact div_pos hk (by exact_mod_cast hn)) hLowerBound hUpperBound

end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
end
