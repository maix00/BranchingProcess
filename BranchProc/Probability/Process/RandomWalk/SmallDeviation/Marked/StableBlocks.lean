/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.PathLawLower
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.FromIncrementLaw
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Basic
public import Mathlib.Probability.CDF
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Basic
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.NormalizedStep.BlockLimit
import BranchProc.Probability.Process.Stable.PathLaw.FullProcess
import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.Endpoint.BandTransfer.Rate

namespace BranchProc

/-!
# Marked stable blocks from the original scalar attraction

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_transitionBlockLowerBound_of_stableDomain`:
  derives uniform marked transitions from the core centered at `s` to the
  core centered at `t` inside `(l,u)`. The lower bound is
  `exp((C/((u-l-8ε)/2)^α-δ)r^α)/2`, where `B_(bₙ)/aₙ→r`.
  The stable path law and endpoint-window masses are derived, not assumed.

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_corridorClockBlockLowerBound_of_stableDomain`:
  derives the original source clock constant `d>0` and return products for
  `⌊Aκν(aₙ)⌋` blocks, with exponent `(C/R^α−δ)dA`; neither the norming
  ratio nor local rare-mark loss is supplied.

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_corridorBlockLowerBound_of_stableDomain`:
  scalar attraction of the displacement marginal to stable μ,
  `α<2`, the explicit index-one centering and two-sided stable mass produce
  the original stable path law P and its negative escape constant C.
  For every δ>0 and sufficiently large fixed amplitude r, blocks with
  `B_(bₙ)/aₙ→r` and vanishing mark loss have full-horizon marked survival
  at least `(exp((C/R^α−δ)r^α)/2)^(⌊H/bₙ⌋+1)`, uniformly on the central
  core, where `R=(upper−lower−8ε)/2`.

Neither the functional limit, base tightness, a reference process nor the
limiting window masses are assumptions. They are obtained from the scalar
attraction and existing stable-process theorems. Displacement and mark keep
their original joint law. The arbitrary-block entry keeps its block-normalization ratio and rare-mark
loss explicit. The source-clock entry derives both from scalar attraction
and the tail condition at the original global cutoff. The amplitude is fixed before n tends to
infinity, not replaced by a varying diagonal without proof.

This implements the horizontal return-block lower-bound chain in Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 2.6, pp. 6–7, after (2.8). C is the library's negative half-width-one
range escape constant, not silently identified with the positive width-one
constant in source (1.8). The sharp full-horizon limit and the unrestricted
index-one/Gaussian cases are not asserted here.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Filter
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open scoped _root_.Topology _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

/-- Uniform marked transitions between different cores, obtained directly
from scalar stable attraction. The terminal core may be anywhere strictly
inside the inset corridor. This is the local transition needed for the
initial and terminal blocks of Mallein v2 Lemma 2.6, (2.8). -/
theorem exists_transitionBlockLowerBound_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hα₂ : α < 2)
    (hcenter : α ≠ 1 ∨ IsMogulskiiIndexOneCentered (ν.map Prod.fst) B)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
      ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
        ∀ (lower upper sourceCenter targetCenter ε : ℝ), 0 < ε →
          lower - sourceCenter + 4 * ε < 0 →
          0 < upper - sourceCenter - 4 * ε →
          (∀ i ∈ Finset.Icc (-3 : ℤ) 3,
            lower - sourceCenter + 4 * ε <
                targetCenter - sourceCenter + ((i : ℝ) - 1) * ε ∧
              targetCenter - sourceCenter + ((i : ℝ) + 1) * ε <
                upper - sourceCenter - 4 * ε) →
          ∀ δ > 0, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r > r₀,
            ∀ (scale : ℕ → ℝ) (blockLength : ℕ → ℕ),
            (∀ᶠ n in atTop, 0 < scale n) → Tendsto blockLength atTop atTop →
            Tendsto (fun n => B (blockLength n) / scale n) atTop (𝓝 r) →
            ∀ (threshold : ℕ → ℝ),
            Tendsto (fun n => (blockLength n : ℝ) * ν.real {z | threshold n < z.2})
              atTop (𝓝 0) →
            ∀ᶠ n in atTop, ∀ x ∈ Set.Icc ((sourceCenter - 3 * ε) * scale n)
                ((sourceCenter + 3 * ε) * scale n),
              ENNReal.ofReal (Real.exp
                ((C / (((upper - lower - 8 * ε) / 2) ^ α) - δ) * r ^ α) / 2) ≤
                iidSequenceLaw ν
                  (corridorEndpointEvent (lower * scale n) (upper * scale n) 0
                    (threshold n) (blockLength n) x
                    (Set.Icc ((targetCenter - 3 * ε) * scale n)
                      ((targetCenter + 3 * ε) * scale n))) := by
  obtain ⟨P, hP, hconv⟩ := exists_stableClockProcessLaw_of_stableDomain
    hDOA hStable hα₂ hcenter
  let hX := iidUnitPathBlockProcess_isStableLevyProcess hP
  obtain ⟨C, hEscape⟩ := hP.hasStableProcessEscapeRate_of_isStableLevyProcess hX hcdf
  refine ⟨P, hP, C, hEscape, ?_⟩
  intro lower upper sourceCenter targetCenter ε hε hlower hupper hwindows δ hδ
  have hmasses := eventually_scaledStableIntervalEndpointWindowsProbability_ge_exp
    hEscape hX hcdf hlower hupper hε hδ hwindows
  have hwidth : (upper - sourceCenter - 4 * ε -
      (lower - sourceCenter + 4 * ε)) / 2 = (upper - lower - 8 * ε) / 2 := by ring
  rw [hwidth] at hmasses
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hmasses
  refine ⟨max r₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro r hr scale blockLength hscale hblock hratio threshold herror
  have hbelow := hr₀ r (le_trans (le_max_left _ _) hr.le)
  have hlimit := FunctionalLimit.tendstoInDistribution_normalizedStepBlockPathLaw_of_baseLimit
    (normalization := B) (spatialScale := scale) (blockLength := blockLength)
    hconv.tendsto hblock hscale (hblock.eventually hDOA.eventually_scale_pos) hratio
  exact eventually_transitionBlockProbability_ge_of_pathLawLimit ν scale blockLength
    id hlimit hscale (hblock.eventually_gt_atTop 0) hε (Real.exp_pos _)
    hlower hupper (by simpa only [Measure.map_id] using hbelow) threshold herror

/-- Mallein v2 Lemma 2.6's horizontal block mechanism, from actual scalar
attraction rather than assumed tightness or assumed functional convergence.
All blocks retain the same global mark threshold. -/
theorem exists_corridorBlockLowerBound_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hα₂ : α < 2)
    (hcenter : α ≠ 1 ∨ IsMogulskiiIndexOneCentered (ν.map Prod.fst) B)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    {lower upper ε : ℝ} (hε : 0 < ε)
    (hlower : lower + 4 * ε < 0) (hupper : 0 < upper - 4 * ε)
    (hwindows : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      lower + 4 * ε < (((i : ℝ) - 1) * ε) ∧
        ((i : ℝ) + 1) * ε < upper - 4 * ε) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
      ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
        ∀ δ > 0, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r > r₀,
          ∀ (scale : ℕ → ℝ) (blockLength : ℕ → ℕ),
          (∀ᶠ n in atTop, 0 < scale n) → Tendsto blockLength atTop atTop →
          Tendsto (fun n => B (blockLength n) / scale n) atTop (𝓝 r) →
          ∀ (threshold : ℕ → ℝ),
          Tendsto (fun n => (blockLength n : ℝ) * ν.real {z | threshold n < z.2})
            atTop (𝓝 0) →
          ∀ᶠ n in atTop, ∀ total : ℕ,
            ∀ x : Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)),
            ENNReal.ofReal (Real.exp
              ((C / (((upper - lower - 8 * ε) / 2) ^ α) - δ) * r ^ α) / 2) ^
                (total / blockLength n + 1) ≤ iidSequenceLaw ν
              (corridorEvent (lower * scale n) (upper * scale n) 0
                (threshold n) total x) := by
  obtain ⟨P, hP, hconv⟩ := exists_stableClockProcessLaw_of_stableDomain
    hDOA hStable hα₂ hcenter
  let hX := iidUnitPathBlockProcess_isStableLevyProcess hP
  obtain ⟨C, hEscape⟩ := hP.hasStableProcessEscapeRate_of_isStableLevyProcess hX hcdf
  refine ⟨P, hP, C, hEscape, ?_⟩
  intro δ hδ
  have hmasses := eventually_scaledStableIntervalEndpointBandsProbability_ge_exp
    hEscape hX hcdf hlower hupper hε hδ hwindows
  have hwidth : (upper - 4 * ε - (lower + 4 * ε)) / 2 =
      (upper - lower - 8 * ε) / 2 := by ring
  rw [hwidth] at hmasses
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hmasses
  refine ⟨max r₀ 1, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _), ?_⟩
  intro r hr scale blockLength hscale hblock hratio threshold herror
  have hbelow := hr₀ r (le_trans (le_max_left _ _) hr.le)
  have hlimit := FunctionalLimit.tendstoInDistribution_normalizedStepBlockPathLaw_of_baseLimit
    (normalization := B) (spatialScale := scale) (blockLength := blockLength)
    hconv.tendsto
    hblock hscale (hblock.eventually hDOA.eventually_scale_pos) hratio
  exact eventually_corridorProbability_ge_pow_of_pathLawLimit ν scale blockLength
    id hlimit hscale (hblock.eventually_gt_atTop 0) hε (Real.exp_pos _)
    hlower hupper (by simpa only [Measure.map_id] using hbelow) threshold herror

/-- The source clock is derived from scalar attraction, rather than supplied
as a block-normalization hypothesis. For `κ(u)=u^α/L*ν(u)` the actual raw
constant is `d=lim κ(Bₙ)/n>0`; hence a block of length `⌊Aκ(aₙ)⌋` has limiting
amplitude `(dA)^(1/α)`. The original stable law and its escape constant remain
unchanged. The mark cutoff is common to all blocks of a given horizon. -/
theorem exists_corridorClockBlockLowerBound_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hα₂ : α < 2)
    (hcenter : α ≠ 1 ∨ IsMogulskiiIndexOneCentered (ν.map Prod.fst) B)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    {lower upper ε : ℝ} (hε : 0 < ε)
    (hlower : lower + 4 * ε < 0) (hupper : 0 < upper - 4 * ε)
    (hwindows : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      lower + 4 * ε < (((i : ℝ) - 1) * ε) ∧
        ((i : ℝ) + 1) * ε < upper - 4 * ε) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ))
        atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ δ > 0, ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A > A₀,
            ∀ (scale threshold : ℕ → ℝ), Tendsto scale atTop atTop →
            Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
              ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
            ∀ᶠ n in atTop, ∀ total : ℕ,
              ∀ x : Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)),
              ENNReal.ofReal (Real.exp
                ((C / (((upper - lower - 8 * ε) / 2) ^ α) - δ) * (d * A)) / 2) ^
                  (total / ⌊A * stableScaleTime α (ν.map Prod.fst) (scale n)⌋₊ + 1) ≤
                iidSequenceLaw ν
                  (corridorEvent (lower * scale n) (upper * scale n) 0
                    (threshold n) total x) := by
  obtain ⟨c, hc, htime⟩ := hDOA.exists_pos_tendsto_stableScaleTime_div hStable hα₂
  let d := stableNormingTimeConstant α c
  have hd : 0 < d := by
    exact div_pos (mul_pos (sub_pos.mpr hα₂)
      (Analysis.Fourier.CosineTauberian.cosineTauberianCosineMoment_pos
        hStable.alpha_pos hα₂)) hc
  have htime' : Tendsto
      (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ)) atTop (𝓝 d) := htime
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation
    hStable hStable.alpha_pos hα₂
  obtain ⟨P, hP, C, hEscape, hblocks⟩ := exists_corridorBlockLowerBound_of_stableDomain
    ν hDOA hStable hα₂ hcenter hcdf hε hlower hupper hwindows
  refine ⟨d, hd, htime', P, hP, C, hEscape, ?_⟩
  intro δ hδ
  obtain ⟨r₀, hr₀, hreturn⟩ := hblocks δ hδ
  refine ⟨max 1 (r₀ ^ α / d), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro A hA scale threshold hscale htail
  have hApos : 0 < A := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hA)
  let r := (d * A) ^ (1 / α)
  have hrpos : 0 < r := Real.rpow_pos_of_pos (mul_pos hd hApos) _
  have hrpow : r ^ α = d * A := by
    dsimp [r]
    rw [← Real.rpow_mul (mul_pos hd hApos).le,
      one_div_mul_cancel hStable.alpha_pos.ne', Real.rpow_one]
  have hr : r₀ < r := by
    apply (Real.rpow_lt_rpow_iff hr₀.le hrpos.le hStable.alpha_pos).mp
    rw [hrpow]
    have h := (div_lt_iff₀ hd).1 (lt_of_le_of_lt (le_max_right _ _) hA)
    nlinarith
  let κ := fun n => stableScaleTime α (ν.map Prod.fst) (scale n)
  let block := fun n => ⌊A * κ n⌋₊
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation
      hStable.alpha_pos hStable.alpha_le_two hslow).comp hscale
  have hblock : Tendsto block atTop atTop :=
    tendsto_nat_floor_atTop.comp (hκ.const_mul_atTop hApos)
  have hratio : Tendsto (fun n => B (block n) / scale n) atTop (𝓝 r) :=
    tendsto_floorBlock_normalization_div_scale_of_timeConstant
      (hDOA.tendsto_scale_atTop hStable) htime' hd hStable.alpha_pos
      hStable.alpha_le_two hslow hscale hApos
  have herror : Tendsto (fun n => (block n : ℝ) * ν.real {z | threshold n < z.2})
      atTop (𝓝 0) := by
    have h := htail.const_mul A
    simp only [mul_zero] at h
    apply squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg
      (Nat.cast_nonneg _) measureReal_nonneg) _ h
    filter_upwards [hκ.eventually_ge_atTop 0] with n hn
    have hfloor : (block n : ℝ) ≤ A * κ n := Nat.floor_le (mul_nonneg hApos.le hn)
    calc
      _ ≤ (A * κ n) * ν.real {z | threshold n < z.2} :=
        mul_le_mul_of_nonneg_right hfloor measureReal_nonneg
      _ = A * (κ n * ν.real {z | threshold n < z.2}) := by ring
  simpa only [hrpow] using hreturn r hr scale block (hscale.eventually_gt_atTop 0)
    hblock hratio threshold herror

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
