/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.ContinuousLower
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.Uniform
public import BranchProc.Analysis.Asymptotics.Sequence.Exponential.LogRate
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Stable.Normalization
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility

namespace BranchProc

/-!
# The stable marked continuous-corridor logarithmic rate

## Public declarations

* `eventually_continuousCorridor_probability_le_exp`: the marked
  continuous-corridor probability is eventually at most `exp (D n / κ(a_n))`
  uniformly over every initial position, for every `D` above the stable
  corridor rate.
* `ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_continuousCorridorLogRate_of_stableDomain`:
  the infimum over a nonempty compact initial interval of the actual marked
  full-grid corridor probabilities is eventually positive, and its logarithm
  times κ(a_n)/n tends to `d C 2^α ∫(g−f)^(-α)`. The stable escape constant
  C and raw-clock factor d are identified, including all 0<α≤2. The original
  joint law, every generation 0,…,n and the common cutoff are retained.

This follows B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 2.6, pp.6–7: the finite moving-event lower
product and continuous energy approximation, and Theorem 2.3 for the
unmarked upper comparison after an arbitrarily small enlargement. The raw
clock is not silently normalized to one. No moment, independent increment/mark
pair, derivative or extra modulus assumption is added.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter _root_.BranchProc.MeasureTheory
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Uniform-in-initial-position marked upper bound: for a stable domain and any
exponent above the stable corridor rate, every initial position eventually has
marked continuous-corridor probability at most `exp (D n / κ(a_n))`. This is
the `sup_z` input for the conditional continuation bounds; it is the marked
counterpart of the unmarked uniform upper estimate. -/
theorem eventually_continuousCorridor_probability_le_exp
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α d C : ℝ} {B scale : ℕ → ℝ}
    {R : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure R]
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hd : 0 < d)
    (hclock : Tendsto (fun n : ℕ => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ))
      atTop (𝓝 d)) (hEscape : HasStableProcessEscapeRate α μ R C)
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (initial D : ℝ)
    (hD : d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper < D)
    (hsmall : Asymptotics.IsSmallDeviationScale scale B) (threshold : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      iidSequenceLaw ν (continuousCorridorEvent lower upper scale threshold n initial) ≤
        ENNReal.ofReal (Real.exp (D * (n : ℝ) /
          stableScaleTime α (ν.map Prod.fst) (scale n))) := by
  have h := eventually_closedGridProbability_le_exp_of_stableDomain hsmall hDOA
    hd hclock hEscape lower upper hw hD
  filter_upwards [h] with n hn
  exact (measure_continuousCorridorEvent_le_closedGrid ν lower upper scale threshold n initial).trans
    (hn initial)

/-- The complete continuous marked full-grid rate, uniform over the initial
interval, with its original stable-law constant and identified raw clock. -/
theorem exists_continuousCorridorLogRate_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ (lower upper : C(unitInterval, ℝ)) (left right : ℝ),
          (∀ t, lower t < upper t) → lower ⊥ < left → left ≤ right → right < upper ⊥ →
          ∀ (scale threshold : ℕ → ℝ), Asymptotics.IsSmallDeviationScale scale B →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
            ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
          let probability := fun n => ⨅ x : Set.Icc left right,
            iidSequenceLaw ν (continuousCorridorEvent lower upper scale threshold n x)
          (∀ᶠ n : ℕ in atTop, 0 < (probability n).toReal) ∧
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ) *
            Real.log (probability n).toReal) atTop
            (𝓝 (d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper)) := by
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hLower⟩ :=
    exists_continuousCorridorLowerRate_of_stableDomain ν hDOA hStable hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro lower upper left right hw hl hlr hu scale threshold hsmall htail
  dsimp only
  let κ := fun n => stableScaleTime α (ν.map Prod.fst) (scale n)
  let L := d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper
  let probability := fun n => ⨅ x : Set.Icc left right,
    iidSequenceLaw ν (continuousCorridorEvent lower upper scale threshold n x)
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos hStable.alpha_le_two
      (hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
        (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable))).comp hsmall.tendsto_atTop
  have hLowerBound : ∀ D < L, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (D / (κ n / (n : ℝ)))) ≤ probability n := by
    intro D hD
    have h := hLower lower upper left right D hw hl hlr hu hD scale threshold hsmall.tendsto_atTop
      (tendsto_stableScaleTime_div_of_smallDeviationScale hsmall hStable hDOA) htail
    filter_upwards [h] with n hn
    apply le_iInf
    intro x
    simpa only [div_div_eq_mul_div] using hn x x.property
  have hUpperBound : ∀ D > L, ∀ᶠ n : ℕ in atTop,
      probability n ≤ ENNReal.ofReal (Real.exp (D / (κ n / (n : ℝ)))) := by
    intro D hD
    have h := eventually_continuousCorridor_probability_le_exp ν hDOA hd hclock
      hEscape lower upper hw left D hD hsmall threshold
    filter_upwards [h] with n hn
    refine (iInf_le _ (⟨left, le_rfl, hlr⟩ : Set.Icc left right)).trans ?_
    simpa only [div_div_eq_mul_div] using hn
  exact Asymptotics.tendsto_mul_log_of_eventually_exp_bounds
    (by filter_upwards [hκ.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hk hn
        exact div_pos hk (by exact_mod_cast hn)) hLowerBound hUpperBound

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
