/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.ContinuousLower
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.ContinuousBoundary
public import BranchProc.Analysis.Asymptotics.Sequence.Exponential.LogRate
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Stable.Normalization
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility

namespace BranchProc

/-!
# The stable marked continuous-corridor logarithmic rate

## Public declarations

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

private lemma eventually_continuousCorridor_probability_le_exp
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α d C : ℝ} {B scale : ℕ → ℝ}
    {R : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure R]
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hd : 0 < d)
    (hclock : Tendsto (fun n : ℕ => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ))
      atTop (𝓝 d)) (hEscape : HasStableProcessEscapeRate α μ R C)
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (initial D : ℝ) (hl : lower ⊥ < initial) (hu : initial < upper ⊥)
    (hD : d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper < D)
    (hsmall : Asymptotics.IsSmallDeviationScale scale B) (threshold : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      iidSequenceLaw ν (continuousCorridorEvent lower upper scale threshold n initial) ≤
        ENNReal.ofReal (Real.exp (D * (n : ℝ) /
          stableScaleTime α (ν.map Prod.fst) (scale n))) := by
  let K := d * C * 2 ^ α
  have hc : ContinuousAt (fun ε : ℝ => K * continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (2 * ε))) 0 := by
    have h := (continuousAt_continuousBoundaryRealEnergy_shift α lower upper hw).comp_of_eq
      (show ContinuousAt (fun ε : ℝ => 2 * ε) 0 by fun_prop) (by ring : 2 * (0 : ℝ) = 0)
    exact h.const_mul K
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, K * continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (2 * ε)) < D :=
    hc.tendsto.eventually (gt_mem_nhds (by simpa [K] using hD))
  obtain ⟨ε, hε, hεD⟩ := hnear.exists_gt
  let l := lower - ContinuousMap.const unitInterval (initial + ε)
  let u := upper - ContinuousMap.const unitInterval (initial - ε)
  have hwidth : ∀ t, l t < u t := by intro t; dsimp [l, u]; linarith [hw t]
  have hl0 : l ⊥ < 0 := by dsimp [l]; linarith
  have hu0 : 0 < u ⊥ := by dsimp [u]; linarith
  have hE : continuousBoundaryRealEnergy α l u = continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (2 * ε)) := by
    unfold continuousBoundaryRealEnergy continuousBoundaryDensity
    congr 1
    funext t
    dsimp [l, u]
    congr 1
    ring
  have hRate := continuousBoundary_logRate_of_stableDomain hsmall hStable hDOA hcdf
    hd hclock hEscape l u hwidth hl0 hu0
  have hupper := hRate.2.eventually (gt_mem_nhds (by simpa only [hE, K] using hεD))
  have hcomparison := eventually_measure_continuousCorridorEvent_le_enlargedPath
    ν lower upper initial hε scale threshold
  have hκ : Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n)) atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos hStable.alpha_le_two
      (hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
        (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable))).comp hsmall.tendsto_atTop
  filter_upwards [hupper, hcomparison, hRate.1, hκ.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with n hn hcomp hp hk hnpos
  let p := iidSequenceLaw (ν.map Prod.fst) {increment : ℕ → ℝ |
    terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ relativeContinuousBoundaryCorridorSet l u}
  have hr : 0 < stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ) :=
    div_pos hk (by exact_mod_cast hnpos)
  have hlog : Real.log p.toReal ≤ D * (n : ℝ) /
      stableScaleTime α (ν.map Prod.fst) (scale n) := by
    have hmul : Real.log p.toReal *
        (stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ)) ≤ D := by
      change stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ) * Real.log p.toReal < D at hn
      nlinarith
    have h := (le_div_iff₀ hr).2 hmul
    simpa only [div_div_eq_mul_div] using h
  have hreal := (Real.log_le_iff_le_exp hp).1 hlog
  have hpn : p ≠ ⊤ := measure_ne_top _ _
  exact hcomp.trans (by
    change p ≤ ENNReal.ofReal (Real.exp (D * (n : ℝ) /
      stableScaleTime α (ν.map Prod.fst) (scale n)))
    rw [← ENNReal.ofReal_toReal hpn]
    exact ENNReal.ofReal_le_ofReal hreal)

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
    have h := eventually_continuousCorridor_probability_le_exp ν hDOA hStable hcdf hd hclock
      hEscape lower upper hw left D hl (hlr.trans_lt hu) hD hsmall threshold
    filter_upwards [h] with n hn
    refine (iInf_le _ (⟨left, le_rfl, hlr⟩ : Set.Icc left right)).trans ?_
    simpa only [div_div_eq_mul_div] using hn
  exact Asymptotics.tendsto_mul_log_of_eventually_exp_bounds
    (by filter_upwards [hκ.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hk hn
        exact div_pos hk (by exact_mod_cast hn)) hLowerBound hUpperBound

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
