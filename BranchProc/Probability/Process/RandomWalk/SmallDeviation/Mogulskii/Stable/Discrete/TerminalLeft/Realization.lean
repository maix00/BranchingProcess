/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Measure.InnerMeasure
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Path.Realization
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLimit.RandomWalk
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.TerminalLeft.PathClass.Rate
public import BranchProc.Probability.Process.Stable.Levy
public import BranchProc.Probability.Process.Stable.PathLaw.UnitInterval
public import BranchProc.Probability.MeasureTheory.Asymptotics.SmallDeviation
import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer

namespace BranchProc

/-!
# Stable-domain rates under arbitrary i.i.d. realizations

## Public declarations

This is the stable random-walk specialization of the generic realization
transfer. It derives each finite-corridor rate from the terminal-left path
Mogul'skii estimate, so callers provide the process and domain-of-attraction
inputs instead of a separate finite-union rate family.

The public theorem is
`BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.existsUnique_inner_outer_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_iid_of_sourceStableInputs`.
For an i.i.d. coordinate process $X_k$ on $(\Omega,P)$ and
$E_n(G)=\{\omega\mid
\mathrm{terminalLeftNormalizedStepCadlagPathIcc}(\mathrm{scale},n,
  (k\mapsto X_k(\omega)))\in G\}$, it gives an escape constant $C$ and a
unique energy $H>0$. Set
$p_n^{\mathrm{in}}=(P.\mathrm{innerMeasure}(E_n(G))).\mathrm{toReal}$ and
$p_n^{\mathrm{out}}=(P(E_n(G))).\mathrm{toReal}$. Both are eventually
positive, and their logarithmic ratios converge to

$$
\frac{\log p_n^{\mathrm{in}}}{D_n},\quad
\frac{\log p_n^{\mathrm{out}}}{D_n}
\longrightarrow \operatorname{smallDeviationEnergyCoefficient}(\alpha,C)H,
\qquad D_n=\operatorname{probabilityRateDenominator}(\alpha,\nu,\mathrm{scale},n).
$$

No measurability assumption on $G$ is needed.

The terminal-left path estimate is A. A. Mogul'skii, Theorem 1, equation (15),
“Small deviations in the sample function space,” *Teoriya Veroyatnostei i ee
Primeneniya* 19(4) (1974), 755--765; English translation, “Small Deviations
in a Space of Trajectories,” *Theory of Probability and Its Applications*
19(4) (1975), 726--736, DOI 10.1137/1119081.
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

@[expose] public section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory

open _root_.BranchProc.ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open ProbabilityTheory.RandomWalk.FunctionalLimit.Stable

/-- The terminal-left path stable Mogul'skii inner/outer rate for any realization of
an i.i.d. sequence. The finite-union rates required by the abstract
realization theorem are derived internally from the source corridor theorem.
No measurability assumption on the target path set is needed. -/
theorem existsUnique_inner_outer_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_iid_of_sourceStableInputs
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {normalization scale : ℕ → ℝ}
    (hscale : IsStableMogulskiiScale α ν normalization scale)
    (hα : 0 < α) (hα₂ : α ≤ 2)
    (hslow : Asymptotics.IsSlowlyVaryingAtTop (stableSlowVariation α ν))
    {XΩ : Type*} [MeasurableSpace XΩ]
    {X : ℝ≥0 → XΩ → ℝ} {Q : Measure XΩ} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (htightBase : IsTightMeasureSet
      (Set.range fun n => RandomWalk.normalizedStepPathLaw ν normalization n))
    {coordinate : ℕ → Ω → ℝ}
    (hindep : iIndepFun coordinate P)
    (hmeasurable : ∀ k, Measurable (coordinate k))
    (hlaw : ∀ k, HasLaw (coordinate k) ν P)
    {G : Set (CadlagPath unitInterval ℝ)}
    (hG : HasVanishingEnergyGapApproximation α G) :
    ∃ C, HasStableProcessEscapeRate α μ
        (hX.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      ∃! H : ℝ,
        ∃ A : FiniteCorridorUnionApproximation α G,
          ∃ hLimits : FiniteCorridorUnionEnergyLimits A,
            H = hLimits.commonEnergy ∧
            (∀ᶠ n : ℕ in atTop,
              0 < ((BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω |
                RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n
                  (fun k => coordinate k ω) ∈ G}).toReal)) ∧
            (∀ᶠ n : ℕ in atTop,
              0 < (P {ω |
                RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n
                  (fun k => coordinate k ω) ∈ G}).toReal) ∧
            0 < H ∧ H ≤ FiniteCorridorUnion.realEnergy (A.inner 0) ∧
            Tendsto (fun n : ℕ => Real.log
              ((BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω |
                RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n
                  (fun k => coordinate k ω) ∈ G}).toReal) /
                  probabilityRateDenominator α ν scale n)
              atTop (𝓝 (smallDeviationEnergyCoefficient α C * H)) ∧
            Tendsto (fun n : ℕ => Real.log
              ((P {ω |
                RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n
                  (fun k => coordinate k ω) ∈ G}).toReal) /
                  probabilityRateDenominator α ν scale n)
              atTop (𝓝 (smallDeviationEnergyCoefficient α C * H)) := by
  obtain ⟨C, hEscape⟩ :=
    hX.isStableClockProcessLaw_unitIntervalPathLaw
      |>.hasStableProcessEscapeRate_of_isStableLevyProcess hX hcdf
  let paths : ℕ → Ω → CadlagPath unitInterval ℝ := fun n ω =>
    RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n (fun k => coordinate k ω)
  let denominator : ℕ → ℝ := probabilityRateDenominator α ν scale
  let κ : ℝ := smallDeviationEnergyCoefficient α C
  have hκ : 0 < κ := smallDeviationEnergyCoefficient_pos hEscape.negative
  have hdenom : Tendsto denominator atTop atBot := by
    simpa [denominator] using probabilityRateDenominator_tendsto_atBot
      hscale hα hα₂ hslow
  have hStepCorridorRate : ∀ c : ContinuousAdmissibleStepCorridor,
      (∀ n : ℕ, NullMeasurableSet
        {increment : ℕ → ℝ |
          RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ c.toSet}
        (iidSequenceLaw ν)) ∧
      (∀ᶠ n : ℕ in atTop,
        0 < (iidSequenceLaw ν
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ c.toSet}).toReal) ∧
      Tendsto (fun n : ℕ => Real.log
        (iidSequenceLaw ν
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ c.toSet}).toReal /
              denominator n)
        atTop (𝓝 (κ * (c.energy α).toReal)) := by
    intro c
    simpa [denominator, κ] using
      terminalLeftNormalizedStepCorridor_admissibleStepCorridor_rate
        hscale hα hα₂ hslow hEscape hX hcdf hDOA htightBase c
  have hFiniteUnionRate : ∀ C₃ : FiniteCorridorUnion α,
      (∀ᶠ n : ℕ in atTop,
        0 < (iidSequenceLaw ν
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ C₃.toSet}).toReal) ∧
      Tendsto (fun n : ℕ => Real.log
        (iidSequenceLaw ν
          {increment : ℕ → ℝ |
            RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ C₃.toSet}).toReal /
              denominator n)
        atTop (𝓝 (κ * C₃.realEnergy)) := by
    intro C₃
    let hpieces := fun i : Fin C₃.count => hStepCorridorRate (C₃.pieces i)
    have h := tendsto_log_finiteCorridorUnion_preimage_probability_ratio_of_nullMeasurable
      (iidSequenceLaw ν) C₃
      (fun n increment => RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n increment)
      denominator hdenom hκ
      (fun n i => (hpieces i).1 n)
      (fun i => (hpieces i).2.1)
      (fun i => by simpa [FiniteCorridorUnion.realEnergy] using (hpieces i).2.2)
    exact ⟨h.2.1, h.2.2⟩
  refine ⟨C, hEscape, ?_⟩
  exact existsUnique_inner_outer_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_iid
    P hdenom hκ hindep hmeasurable hlaw scale hFiniteUnionRate hG

end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete

end
