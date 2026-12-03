/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Analysis.Asymptotics.RegularVariation.Basic
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.CDF
public import BranchProc.MeasureTheory.Measure.CadlagPath.PathClass.StepCorridor.Partition.UpperEnergy
public import BranchProc.Probability.Distributions.DomainOfAttraction.Basic
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Basic
public import BranchProc.Probability.Process.RandomWalk.Path.Representation.Cadlag
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.Core
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Scale.Basic
public import BranchProc.Probability.Process.Stable.Levy
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Basic
public import BranchProc.Probability.Sequence.IID.Basic
import BranchProc.Topology.Order.Limit
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.Partition.EnergyUpper
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.Partition.Lower.EnergyLower

namespace BranchProc

/-!
# Exact discrete finite-partition Mogulskii rate

For $Y_n^\xi=\operatorname{normalizedStepCadlagPathIcc}(s,n,\xi)$ and
$A_n(c)=\{\xi:Y_n^\xi\in c.\operatorname{toSet}\}$, the endpoint-core
product lower bound and selected-cell range upper bound give the exact stable
logarithmic rate for every admissible `M₂` step corridor.

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.tendsto_scaledLog_normalizedStepCorridor_eq_energyRate`:
  for $A_n(c)$, its probability is eventually positive and
  $\mathrm{stableSmallDeviationRate}(\alpha,\nu,\mathrm{scale},n)
  \log\mathbb P_\nu(A_n(c))\to C2^\alpha\mathcal E_\alpha(c)$.

This is the finite-partition random-walk input to Theorem 1 of A. A.
Mogul'skii, “Small deviations in the sample function space,” *Teoriya
Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765; English translation,
“Small Deviations in a Space of Trajectories,” *Theory of Probability and Its
Applications* 19(4) (1975), 726--736, DOI 10.1137/1119081. Its exponent-two,
unit-variance specialization feeds Theorem 3, Section 4, p. 764.
-/

open _root_.Filter _root_.MeasureTheory
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

@[expose] public section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory

open _root_.BranchProc.Skorokhod.PathClass.StepCorridor

/-- Exact stable small-deviation asymptotics for a finite-partition `M₂`
corridor. The returned positivity statement justifies the real logarithm for
all sufficiently large horizons. This is the discrete random-walk input to
Theorem 1 of A. A. Mogul'skii, “Small deviations in the sample function
space,” *Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765;
English translation, “Small Deviations in a Space of Trajectories,” *Theory
of Probability and Its Applications* 19(4) (1975), 726--736, DOI
10.1137/1119081. Its exponent-two, unit-variance specialization feeds
Theorem 3, Section 4, p. 764. -/
theorem tendsto_scaledLog_normalizedStepCorridor_eq_energyRate
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α C : ℝ} {normalization scale : ℕ → ℝ}
    (hscale : IsStableMogulskiiScale α ν normalization scale)
    (hα : 0 < α) (hα₂ : α ≤ 2)
    (hslow : Asymptotics.IsSlowlyVaryingAtTop
      (stableSlowVariation α ν))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hEscape : HasStableProcessEscapeRate α μ P C)
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (htightBase : IsTightMeasureSet
      (Set.range fun n => RandomWalk.normalizedStepPathLaw ν normalization n))
    (c : ContinuousAdmissibleStepCorridor) :
    (∀ᶠ n : ℕ in atTop,
      0 < iidSequenceLaw ν {increment : ℕ → ℝ |
        RandomWalk.normalizedStepCadlagPathIcc scale n increment ∈
          Skorokhod.PathClass.StepCorridor.corridorSet
            c.upper c.lower}) ∧
    Tendsto (fun n => stableSmallDeviationRate α ν scale n * Real.log
      (iidSequenceLaw ν {increment : ℕ → ℝ |
        RandomWalk.normalizedStepCadlagPathIcc scale n increment ∈
          Skorokhod.PathClass.StepCorridor.corridorSet
            c.upper c.lower}).toReal)
      atTop (𝓝 (C * 2 ^ α * (c.energy α).toReal)) := by
  classical
  let corridorProbability (n : ℕ) : ENNReal :=
    iidSequenceLaw ν {increment : ℕ → ℝ |
      RandomWalk.normalizedStepCadlagPathIcc scale n increment ∈
        Skorokhod.PathClass.StepCorridor.corridorSet
          c.upper c.lower}
  let corridorRate (n : ℕ) : ℝ :=
    stableSmallDeviationRate α ν scale n * Real.log (corridorProbability n).toReal
  let target : ℝ := C * 2 ^ α * (c.energy α).toReal
  have hpositiveBound :=
    eventually_stableSmallDeviationRate_mul_log_normalizedStepCorridor_ge_energy
      hscale hα hα₂ hslow hEscape hX hcdf hDOA htightBase c (error := 1) (by norm_num)
  have hpositive : ∀ᶠ n : ℕ in atTop, 0 < corridorProbability n := by
    filter_upwards [hpositiveBound] with n hn
    simpa [corridorProbability] using hn.1
  have hrateNonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ stableSmallDeviationRate α ν scale n := by
    have hscaleTop := hscale.scale_tendsto_atTop
    have hslowPos : ∀ᶠ n : ℕ in atTop,
        0 < stableSlowVariation α ν (scale n) :=
      hscaleTop.eventually hslow.eventually_pos
    filter_upwards [eventually_gt_atTop (0 : ℕ), hscale.eventually_scale_pos,
      hslowPos] with n hn hs hL
    rw [stableSmallDeviationRate]
    have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hprobabilityLeOne (n : ℕ) : corridorProbability n ≤ 1 := by
    calc
      corridorProbability n ≤ iidSequenceLaw ν Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hrateLeZero : ∀ᶠ n : ℕ in atTop, corridorRate n ≤ 0 := by
    filter_upwards [hrateNonneg] with n hrate
    have hprobabilityTop : corridorProbability n ≠ ⊤ :=
      ne_of_lt ((hprobabilityLeOne n).trans_lt ENNReal.one_lt_top)
    have hprobabilityRealLe : (corridorProbability n).toReal ≤ 1 :=
      (ENNReal.toReal_le_toReal hprobabilityTop ENNReal.one_ne_top).2
        (hprobabilityLeOne n)
    have hlogNonpos : Real.log (corridorProbability n).toReal ≤ 0 :=
      Real.log_nonpos ENNReal.toReal_nonneg hprobabilityRealLe
    simpa [corridorRate] using
      mul_nonpos_of_nonneg_of_nonpos hrate hlogNonpos
  have hrateBounded : Filter.IsBoundedUnder (· ≤ ·) atTop corridorRate :=
    Filter.isBoundedUnder_of_eventually_le (a := 0) hrateLeZero
  have hupper : atTop.limsup corridorRate ≤ target := by
    simpa [corridorRate, corridorProbability, target] using
      limsup_scaledLog_normalizedStepCorridor_le_energyRate
        hscale hα hα₂ hslow hEscape hX hcdf hDOA htightBase c
  have hlower (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, target - ε ≤ corridorRate n := by
    have hrate := eventually_stableSmallDeviationRate_mul_log_normalizedStepCorridor_ge_energy
      hscale hα hα₂ hslow hEscape hX hcdf hDOA htightBase c (error := ε) hε
    filter_upwards [hrate] with n hn
    simpa [target, corridorRate, corridorProbability] using hn.2
  have hrateBoundedBelow : Filter.IsBoundedUnder (· ≥ ·) atTop corridorRate :=
    Filter.isBoundedUnder_of_eventually_ge (hlower 1 one_pos)
  have hinf : target ≤ atTop.liminf corridorRate := by
    have hnear (ε : ℝ) (hε : 0 < ε) :
        target - ε ≤ atTop.liminf corridorRate :=
      Filter.le_liminf_of_le hrateBounded.isCoboundedUnder_ge (hlower ε hε)
    by_contra hnot
    have hlt : atTop.liminf corridorRate < target := lt_of_not_ge hnot
    have hε : 0 < (target - atTop.liminf corridorRate) / 2 := by linarith
    have hbound := hnear ((target - atTop.liminf corridorRate) / 2) hε
    linarith
  have hlimit : Tendsto corridorRate atTop (𝓝 target) :=
    tendsto_of_le_liminf_of_limsup_le hinf hupper hrateBounded hrateBoundedBelow
  exact ⟨hpositive, by simpa [corridorRate, corridorProbability, target] using hlimit⟩

end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete

end
