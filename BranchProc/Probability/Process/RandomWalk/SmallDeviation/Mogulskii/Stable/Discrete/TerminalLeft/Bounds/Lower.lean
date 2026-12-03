/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Centering
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
public import BranchProc.Probability.Distributions.Stable.Attraction.NormingRatios.Tauberian
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLimit.Block
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Tightness.Result
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Scale.BlockLength
public import BranchProc.Probability.Process.Stable.Levy
public import Mathlib.Probability.CDF
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.Endpoint.PathLaw

namespace BranchProc
/-! # Stable-domain input for the discrete endpoint-return bound

This adapter connects a zero-centered stable domain-of-attraction limit and
its tightness input to the open endpoint-return estimate. It fixes the block
parameter to one, so the rounded block length is `⌊κν (aₙ)⌋₊` and its stable
spatial normalization is asymptotic to `aₙ`. The endpoint corridor masses are
then obtained from the stable-process entrance estimate; they are not extra
hypotheses on the random walk.

## Public declarations

- `eventually_horizontalTubeProbability_ge_pow_of_stableDomain`:
  there are $0<r<1/2$ and $p>0$ such that eventually
  $p^{\lfloor N_n/\ell_n\rfloor+1}\leq
  P_\nu(\text{centered open tube of width }2(r+4(r/16))a_n\text{ through }N_n)$,
  where $N_n=\operatorname{horizon}(n)$, $a_n=\operatorname{scale}(n)$, and
  $\ell_n=\operatorname{stableBlockLength}(\alpha,\nu,1,\operatorname{scale},n)$.
- `eventually_horizontalTubeProbability_ge_pow_of_index_lt_one`:
  the same bound for $0<\alpha<1$, with tightness supplied by tail estimates.
- `eventually_horizontalTubeProbability_ge_pow_of_index_one`:
  the same bound for $\alpha=1$, using the sine-centering assumption.
- `eventually_horizontalTubeProbability_ge_pow_of_index_gt_one`:
  the same bound for $1<\alpha<2$, using the resulting zero mean and
  finite first moment.

This is the endpoint-return lower-bound step in the proof of Theorem 1,
equation (15), of A. A. Mogul'skii, “Small deviations in the sample function
space,” *Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765; English translation,
“Small Deviations in a Space of Trajectories,” *Theory of Probability and Its
Applications* 19(4) (1975), 726--736, DOI 10.1137/1119081.
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

@[expose] public section

namespace ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory

/-- The stable-process entrance estimate and a zero-centered stable FCLT
imply the discrete horizontal-tube lower bound at block length
`⌊κν (scale n)⌋₊`. The FCLT is supplied by the already proved finite-grid and
J₁-tightness interface. No endpoint-boundary nullity is needed: the transfer
uses open corridor events and the open-set Portmanteau inequality. This is
the endpoint-return step in the proof of Theorem 1, equation (15), for
$0<\alpha<2$, of A. A. Mogul'skii, “Small deviations in the sample function
space,” *Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765;
English translation, “Small Deviations in a Space of Trajectories,” *Theory
of Probability and Its Applications* 19(4) (1975), 726--736, DOI
10.1137/1119081. -/
theorem eventually_horizontalTubeProbability_ge_pow_of_stableDomain
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {normalization scale : ℕ → ℝ} {horizon : ℕ → ℕ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hP : IsStableClockProcessLaw α μ unitInterval.clock P)
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (htight : IsTightMeasureSet (Set.range
      (fun n => RandomWalk.normalizedStepPathLaw ν normalization n)))
    (hnorm : IsStableNorming α ν normalization)
    (hα : 0 < α) (hα₂ : α < 2)
    (hscale : Tendsto scale atTop atTop) :
    ∃ radius : ℝ, ∃ lowerBound : ℝ≥0∞,
      0 < radius ∧ radius < 1 / 2 ∧ 0 < lowerBound ∧
      ∀ᶠ n in atTop,
        lowerBound ^ (horizon n /
            (stableBlockLength α ν 1 scale n) + 1) ≤
          horizontalTubeProbability (iidSequenceLaw ν) (1 / 2)
            (2 * (radius + 4 * (radius / 16)) * scale n)
            (horizon n) := by
  have hstrict := hP.strictlyStable
  have hstable : IsAlphaStable α μ := hstrict.isAlphaStable
  have hαle : α ≤ 2 := hstrict.2.1
  have hslow : Asymptotics.IsSlowlyVaryingAtTop
      (stableSlowVariation α ν) :=
    hDOA.isSlowlyVarying_stableSlowVariation hstable hα hα₂
  let blockLength : ℕ → ℕ := fun n => stableBlockLength α ν 1 scale n
  have hblockEq : blockLength = Asymptotics.floorBlockLength
      (fun n => (1 : ℝ) * stableScaleTime α ν (scale n)) := by
    funext n
    simp [blockLength, stableBlockLength, stableBlockArgument,
      stableScaleTime, Asymptotics.floorBlockLength]
  have hκtop := stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hα hαle hslow
  have hκscale : Tendsto
      (fun n => stableScaleTime α ν (scale n)) atTop atTop := by
    exact hκtop.comp hscale
  have hargumentTop : Tendsto
      (fun n => (1 : ℝ) * stableScaleTime α ν (scale n)) atTop atTop := by
    exact hκscale.const_mul_atTop (by norm_num : (0 : ℝ) < 1)
  have hblockTop : Tendsto blockLength atTop atTop := by
    rw [hblockEq]
    exact Asymptotics.tendsto_floorBlockLength_atTop hargumentTop
  have hblockPos : ∀ᶠ n in atTop, 0 < blockLength n :=
    hblockTop.eventually (eventually_gt_atTop 0)
  have hscalePos : ∀ᶠ n in atTop, 0 < scale n :=
    hscale.eventually (eventually_gt_atTop 0)
  have hnormAtBlock : ∀ᶠ n in atTop,
      0 < normalization (blockLength n) :=
    (hnorm.2.1.comp hblockTop).eventually (eventually_gt_atTop 0)
  have hratio : Tendsto
      (fun n => normalization (blockLength n) / scale n)
      atTop (nhds 1) := by
    have hratio' := tendsto_floorBlock_normalization_div_scale hnorm.2.1 hnorm.2.2
      hα hαle hslow hscale (by norm_num : (0 : ℝ) < 1)
    simpa [blockLength, stableBlockLength, stableBlockArgument,
      stableScaleTime, Asymptotics.floorBlockLength] using hratio'
  have hblockLimit :=
    FunctionalLimit.Stable.tendstoInDistribution_normalizedStepBlockPathLaw_of_baseTightness
      hDOA hP htight hblockTop hscalePos hnormAtBlock hratio
  have hscaleOne : Skorokhod.scalePath 1 = id := by
    funext f
    ext t
    simp [Skorokhod.scalePath_apply]
  have hmap : P.map (Skorokhod.scalePath 1) = P := by
    rw [hscaleOne]
    simp
  have htargetLaw : (P.map (Skorokhod.scalePath 1)).map id = P.map id := by
    rw [hmap]
  have hblockLimitP := BranchProc.MeasureTheory.TendstoInDistribution.congr_limit (h := hblockLimit) aemeasurable_id htargetLaw
  have hPid : IsStableClockProcessLaw α μ unitInterval.clock (P.map id) := by
    simpa using hP
  exact eventually_horizontalTubeProbability_ge_pow_of_stablePathLawLimit
    ν scale blockLength horizon (Z := id) hPid hX hcdf
    hblockLimitP hscalePos hblockPos


/-- Source regime `0 < α < 1`: domain-of-attraction tail estimates and stable
norming provide the J₁ tightness input, so the stable-domain return lower
bound needs no separately supplied tightness proof. -/
theorem eventually_horizontalTubeProbability_ge_pow_of_index_lt_one
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {normalization scale : ℕ → ℝ} {horizon : ℕ → ℕ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hP : IsStableClockProcessLaw α μ unitInterval.clock P)
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hnorm : IsStableNorming α ν normalization)
    (hα : 0 < α) (hαone : α < 1) (hα₂ : α < 2)
    (hscale : Tendsto scale atTop atTop) :
    ∃ radius : ℝ, ∃ lowerBound : ℝ≥0∞,
      0 < radius ∧ radius < 1 / 2 ∧ 0 < lowerBound ∧
      ∀ᶠ n in atTop,
        lowerBound ^ (horizon n /
            (stableBlockLength α ν 1 scale n) + 1) ≤
          horizontalTubeProbability (iidSequenceLaw ν) (1 / 2)
            (2 * (radius + 4 * (radius / 16)) * scale n)
            (horizon n) := by
  have htail := hDOA.isRegularlyVarying_twoSidedTail
    hP.strictlyStable.isAlphaStable hα hα₂
  have htight := isTightMeasureSet_range_normalizedStepPathLaw_of_index_lt_one
      hnorm hα hαone htail
  exact eventually_horizontalTubeProbability_ge_pow_of_stableDomain
    hDOA hP hX hcdf htight hnorm hα hα₂ hscale

/-- Source regime `α = 1`: the sine-centering hypothesis gives J₁ tightness,
and the stable-domain return lower bound follows with the same open-event
endpoint transfer. -/
theorem eventually_horizontalTubeProbability_ge_pow_of_index_one
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {normalization scale : ℕ → ℝ} {horizon : ℕ → ℕ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hP : IsStableClockProcessLaw 1 μ unitInterval.clock P)
    (hX : IsStableLevyProcess 1 μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hnorm : IsStableNorming 1 ν normalization)
    (hcenter : IsMogulskiiIndexOneCentered ν normalization)
    (hscale : Tendsto scale atTop atTop) :
    ∃ radius : ℝ, ∃ lowerBound : ℝ≥0∞,
      0 < radius ∧ radius < 1 / 2 ∧ 0 < lowerBound ∧
      ∀ᶠ n in atTop,
        lowerBound ^ (horizon n /
            (stableBlockLength 1 ν 1 scale n) + 1) ≤
          horizontalTubeProbability (iidSequenceLaw ν) (1 / 2)
            (2 * (radius + 4 * (radius / 16)) * scale n)
            (horizon n) := by
  have htail := hDOA.isRegularlyVarying_twoSidedTail
    hP.strictlyStable.isAlphaStable (by norm_num) (by norm_num)
  have htight := isTightMeasureSet_range_normalizedStepPathLaw_of_index_one
      hnorm htail hcenter
  exact eventually_horizontalTubeProbability_ge_pow_of_stableDomain
    hDOA hP hX hcdf htight hnorm (by norm_num) (by norm_num) hscale

/-- Source regime `1 < α < 2`: uncentered scalar stable attraction forces
zero mean and supplies the finite first moment, giving the J₁ tightness input
to the endpoint-return lower bound. -/
theorem eventually_horizontalTubeProbability_ge_pow_of_index_gt_one
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {normalization scale : ℕ → ℝ} {horizon : ℕ → ℕ}
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hP : IsStableClockProcessLaw α μ unitInterval.clock P)
    (hX : IsStableLevyProcess α μ X Q)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hnorm : IsStableNorming α ν normalization)
    (hα : 0 < α) (hαone : 1 < α) (hα₂ : α < 2)
    (hscale : Tendsto scale atTop atTop) :
    ∃ radius : ℝ, ∃ lowerBound : ℝ≥0∞,
      0 < radius ∧ radius < 1 / 2 ∧ 0 < lowerBound ∧
      ∀ᶠ n in atTop,
        lowerBound ^ (horizon n /
            (stableBlockLength α ν 1 scale n) + 1) ≤
          horizontalTubeProbability (iidSequenceLaw ν) (1 / 2)
            (2 * (radius + 4 * (radius / 16)) * scale n)
            (horizon n) := by
  have htail := hDOA.isRegularlyVarying_twoSidedTail
    hP.strictlyStable.isAlphaStable hα hα₂
  have hint : Integrable (fun x : ℝ => x) ν :=
    integrable_id_of_twoSidedTail_regularlyVarying hαone htail
  have hmean := hDOA.integral_eq_zero_of_index_gt_one
    hP.strictlyStable.isAlphaStable hnorm hαone hα₂
  have htight := isTightMeasureSet_range_normalizedStepPathLaw_of_index_gt_one
      hnorm hα hαone hα₂ htail hint hmean
  exact eventually_horizontalTubeProbability_ge_pow_of_stableDomain
    hDOA hP hX hcdf htight hnorm hα hα₂ hscale

end ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete

end
