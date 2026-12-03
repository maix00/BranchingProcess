/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.Moments.Truncated.Basic
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Gaussian.Path.TerminalLeft.Basic
import BranchProc.Probability.Process.Brownian.Construction.Existence

namespace BranchProc

/-!
# Finite-variance specialization of the normal-domain Mogul'skii rate

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Gaussian.tendsto_scaledLog_sourceProbability_of_finiteVariance`:
  for a finite-variance Gaussian-domain walk and a source path class $G$,
  $x_n^2n^{-1}\log\mathbb P(s_n\in G)\to
  -\pi^2\sigma^2 H_2(G)/2$.

The normal-domain theorem allows infinite variance.  When the second moment is
finite, the truncated second moment tends to the variance, giving the familiar
variance-scaled exponent as a direct consequence of Theorem 3, Section 4,
p. 764 of A. A. Mogul'skii, “Small deviations in the sample function space,”
*Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765; English
translation, “Small Deviations in a Space of Trajectories,” *Theory of
Probability and Its Applications* 19(4) (1975), 726--736, DOI 10.1137/1119081.
-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

@[expose] public section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Gaussian
open _root_.ProbabilityTheory

open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Gaussian.Path

/-- For finite-variance increments in the normal domain, this is the
variance-scaled specialization of Theorem 3, Section 4, p. 764 of A. A.
Mogul'skii, “Small deviations in the sample function space,” *Teoriya
Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765; English translation,
“Small Deviations in a Space of Trajectories,” *Theory of Probability and Its
Applications* 19(4) (1975), 726--736, DOI 10.1137/1119081. The underlying
normal-domain theorem remains applicable without this finite-moment
assumption. -/
theorem tendsto_scaledLog_sourceProbability_of_finiteVariance
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization scale : ℕ → ℝ}
    (hscale : IsStableMogulskiiScale 2 ν normalization scale)
    (hDOA : IsInDomainOfAttractionAlong ν (gaussianReal 0 1)
      normalization (fun _ => 0))
    {G : Set (CadlagPath unitInterval ℝ)} (hG : HasVanishingEnergyGapApproximation 2 G)
    (hGmeas : MeasurableSet G)
    (hvariance : 0 < ∫ x : ℝ, x ^ 2 ∂ν) :
    ∃ H : ℝ, ∃ A : FiniteCorridorUnionApproximation 2 G, ∃ hLimits : FiniteCorridorUnionEnergyLimits A,
      H = hLimits.commonEnergy ∧
      Tendsto
        (fun n : ℕ => (scale n) ^ 2 / (n : ℝ) * Real.log
          ((iidSequenceLaw ν {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal))
        atTop (𝓝 (-(Real.pi ^ 2) / 2 * (∫ x : ℝ, x ^ 2 ∂ν) * hLimits.commonEnergy)) := by
  obtain ⟨Q, B, hB, _, _⟩ := ProbabilityTheory.exists_brownianReal
  let : IsProbabilityMeasure
      (Q : Measure (ℕ → CadlagPath unitInterval ℝ)) := Q.property
  obtain ⟨_, ⟨_, ⟨H, hRateData, _hUnique⟩⟩⟩ :=
    tendsto_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_source_index_two_of_brownian_explicit
      hscale hDOA hB hG hGmeas
  rcases hRateData with ⟨⟨A, hLimits, hH⟩, hRate⟩
  subst H
  have hsquare : Integrable (fun x : ℝ => x ^ 2) ν :=
    Integrable.of_integral_ne_zero (ne_of_gt hvariance)
  have htruncated := tendsto_truncatedSecondMoment ν hsquare
  have hvarianceLimit : Tendsto
      (fun n : ℕ => stableSlowVariation 2 ν (scale n)) atTop
      (𝓝 (∫ x : ℝ, x ^ 2 ∂ν)) := by
    have h := htruncated.comp hscale.scale_tendsto_atTop
    convert h using 1
    funext n
    exact stableSlowVariation_two ν (scale n)
  have hratePos : ∀ᶠ n : ℕ in atTop,
      0 < stableRateNormalization 2 ν scale n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hscale.eventually_scale_pos,
      hvarianceLimit.eventually (Ioi_mem_nhds hvariance)] with n hn hscaleN hL
    rw [stableRateNormalization_eq]
    have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
    have hscaleSq : 0 < (scale n) ^ (2 : ℝ) := Real.rpow_pos_of_pos hscaleN _
    exact div_pos (mul_pos hnReal hL) hscaleSq
  have hlogRate : Tendsto
      (fun n : ℕ => Real.log
        ((iidSequenceLaw ν {increment : ℕ → ℝ |
          RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
          stableRateNormalization 2 ν scale n)
      atTop (𝓝 (-(Real.pi ^ 2) / 2 * hLimits.commonEnergy)) := hRate
  have hproduct := hlogRate.mul hvarianceLimit
  have hfinal : Tendsto
      (fun n : ℕ => (scale n) ^ 2 / (n : ℝ) * Real.log
        ((iidSequenceLaw ν {increment : ℕ → ℝ |
          RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal))
      atTop (𝓝 (-(Real.pi ^ 2) / 2 * (∫ x : ℝ, x ^ 2 ∂ν) * hLimits.commonEnergy)) := by
    have hEq : (fun n : ℕ =>
        Real.log ((iidSequenceLaw ν {increment : ℕ → ℝ |
          RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal) /
          stableRateNormalization 2 ν scale n * stableSlowVariation 2 ν (scale n)) =ᶠ[atTop]
        (fun n : ℕ => (scale n) ^ 2 / (n : ℝ) * Real.log
          ((iidSequenceLaw ν {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ G}).toReal)) := by
      filter_upwards [eventually_gt_atTop (0 : ℕ), hscale.eventually_scale_pos,
        hvarianceLimit.eventually (Ioi_mem_nhds hvariance)] with n hn hscaleN hL
      rw [stableRateNormalization_eq, stableSlowVariation_two]
      have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hL' : 0 < truncatedSecondMoment ν (scale n) := by
        simpa using hL
      have hLne : truncatedSecondMoment ν (scale n) ≠ 0 := ne_of_gt hL'
      rw [Real.rpow_two]
      field_simp [hnReal, hLne]
    have hlimit := hproduct.congr' hEq
    convert hlimit using 1
    ring_nf
  exact ⟨hLimits.commonEnergy, A, hLimits, rfl, hfinal⟩

end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Gaussian

end
