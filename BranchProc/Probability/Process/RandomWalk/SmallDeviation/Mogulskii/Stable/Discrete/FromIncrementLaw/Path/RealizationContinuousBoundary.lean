/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.ContinuousBoundary
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.Realization
public import BranchProc.Probability.MeasureTheory.Asymptotics.SmallDeviation

namespace BranchProc
/-!
# Continuous-boundary rates for arbitrary i.i.d. realizations

The raw-source continuous-corridor theorem is first proved for the canonical
i.i.d. sequence law. This module transfers it to any independent measurable
sequence with the same one-coordinate law, using the measurable finite-step
corridor preimage. No path-space measurability assumption is added.

## Public declarations

- `exists_source_continuousBoundary_probability_rate_of_rawSource_of_iid`:
  for the event $E_n$ defined below, $P(E_n)>0$ eventually and
  $\frac{\log P(E_n)}{D_n}\to
  \operatorname{smallDeviationEnergyCoefficient}(\alpha,dC_{\mathrm{source}})
  \int_0^1\!\mathrm{continuousBoundaryDensity}(\alpha,l,u,t)\,dt$.
For
$S_n(\omega)=\mathrm{terminalLeftNormalizedStepCadlagPathIcc}(\mathrm{scale},n,
  (k\mapsto\mathrm{coordinate}(k,\omega)))$ and
$E_n=\{\omega\mid S_n(\omega)\in
\mathrm{relativeContinuousBoundaryCorridorSet}(l,u)\}$, it gives $d>0$
and $C_{\mathrm{source}}<0$ such that $P(E_n)>0$ eventually and

$$
\frac{\log P(E_n)}{D_n}\longrightarrow
\operatorname{smallDeviationEnergyCoefficient}(\alpha,dC_{\mathrm{source}})
\int_0^1\!\mathrm{continuousBoundaryDensity}(\alpha,l,u,t)\,dt,
\qquad D_n=\mathrm{probabilityRateDenominator}(\alpha,\nu,\mathrm{scale},n).
$$

This is the continuous-boundary realization form of the $0<\alpha<2$ case of
Theorem 1, equation (15), of A. A. Mogul'skii, “Small deviations in the
sample function space,” *Teoriya Veroyatnostei i ee Primeneniya* 19(4)
(1974), 755--765; English translation, “Small Deviations in a Space of
Trajectories,” *Theory of Probability and Its Applications* 19(4) (1975),
726--736, DOI 10.1137/1119081.
-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

@[expose] public section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.RandomWalk
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor

/-- The source continuous-boundary rate for an arbitrary i.i.d. realization.
The proof transfers the canonical-sequence result through the measurable
preimage event, and therefore retains exactly the raw stable-domain
assumptions. -/
theorem exists_source_continuousBoundary_probability_rate_of_rawSource_of_iid
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {normalization scale : ℕ → ℝ}
    (hsmall : Asymptotics.IsSmallDeviationScale scale normalization)
    (hStable : IsStrictlyAlphaStable α μ)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (hcenter : α ≠ 1 ∨ IsMogulskiiIndexOneCentered ν normalization)
    {coordinate : ℕ → Ω → ℝ}
    (hindep : iIndepFun coordinate P)
    (hmeasurable : ∀ k, Measurable (coordinate k))
    (hlaw : ∀ k, HasLaw (coordinate k) ν P)
    (lower upper : C(unitInterval, ℝ))
    (hwidth : ∀ t, lower t < upper t)
    (hstartLower : lower ⊥ < 0) (hstartUpper : 0 < upper ⊥) :
    ∃ d Csource : ℝ,
      0 < d ∧ Csource < 0 ∧
      (∀ᶠ n : ℕ in atTop,
        0 < (P {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
          (fun k => coordinate k ω) ∈
            relativeContinuousBoundaryCorridorSet lower upper}).toReal) ∧
      Tendsto
        (fun n : ℕ => Real.log
          (P {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
            (fun k => coordinate k ω) ∈
              relativeContinuousBoundaryCorridorSet lower upper}).toReal /
            probabilityRateDenominator α ν scale n)
        atTop (𝓝 (smallDeviationEnergyCoefficient α (d * Csource) *
          ∫ t : unitInterval, continuousBoundaryDensity α lower upper t ∂volume)) := by
  obtain ⟨d, Csource, hd, hCsource, hpositive, hrate⟩ :=
    exists_source_continuousBoundary_probability_rate_of_rawSource
      hsmall hStable hDOA hcdf hα₀ hα₂ hcenter lower upper hwidth
      hstartLower hstartUpper
  have hsequence : HasLaw (fun ω k => coordinate k ω)
      (iidSequenceLaw ν) P := BranchProc.ProbabilityTheory.iIndepFun.hasLaw_iidSequenceLaw (hindep := hindep) hmeasurable hlaw
  have hprobabilityEq (n : ℕ) :
      P {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
          (fun k => coordinate k ω) ∈
            relativeContinuousBoundaryCorridorSet lower upper} =
        iidSequenceLaw ν {increment : ℕ → ℝ |
          terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈
            relativeContinuousBoundaryCorridorSet lower upper} := by
    exact hsequence.measure_eq
      (measurableSet_terminalLeftNormalizedStepCadlagPathIcc_preimage_relativeContinuousBoundaryCorridorSet
        lower upper scale n)
  have hpositive' : ∀ᶠ n : ℕ in atTop,
      0 < (P {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
        (fun k => coordinate k ω) ∈
          relativeContinuousBoundaryCorridorSet lower upper}).toReal := by
    filter_upwards [hpositive] with n hn
    rw [hprobabilityEq n]
    exact hn
  have heq :
      (fun n : ℕ => Real.log
        (P {ω | terminalLeftNormalizedStepCadlagPathIcc scale n
          (fun k => coordinate k ω) ∈
            relativeContinuousBoundaryCorridorSet lower upper}).toReal /
          probabilityRateDenominator α ν scale n) =ᶠ[atTop]
      (fun n : ℕ => Real.log
        (iidSequenceLaw ν {increment : ℕ → ℝ |
          terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈
            relativeContinuousBoundaryCorridorSet lower upper}).toReal /
          probabilityRateDenominator α ν scale n) := by
    filter_upwards [] with n
    rw [hprobabilityEq n]
  exact ⟨d, Csource, hd, hCsource, hpositive', hrate.congr' heq.symm⟩

end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete

end
