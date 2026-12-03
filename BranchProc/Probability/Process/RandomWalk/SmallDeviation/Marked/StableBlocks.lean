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
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.NormalizedStep.BlockLimit
import BranchProc.Probability.Process.Stable.PathLaw.FullProcess
import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.Endpoint.BandTransfer.Rate

namespace BranchProc

/-!
# Marked stable blocks from the original scalar attraction

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_corridorBlockLowerBound_of_stableDomain`:
  scalar attraction of the displacement marginal to strictly stable μ,
  `α<2`, the explicit index-one centering and two-sided stable mass produce
  the original stable path law P and its negative escape constant C.
  For every δ>0 and sufficiently large fixed amplitude r, blocks with
  `B_(bₙ)/aₙ→r` and vanishing mark loss have full-horizon marked survival
  at least `(exp((C/R^α−δ)r^α)/2)^(⌊H/bₙ⌋+1)`, uniformly on the central
  core, where `R=(upper−lower−8ε)/2`.

Neither the functional limit, base tightness, a reference process nor the
limiting window masses are assumptions. They are obtained from the scalar
attraction and existing stable-process theorems. Displacement and mark keep
their original joint law. The deterministic block-normalization ratio and
rare-mark loss remain explicit inputs; deriving them for a source clock is
a separate scale calculation. The amplitude is fixed before n tends to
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

/-- Mallein v2 Lemma 2.6's horizontal block mechanism, from actual scalar
attraction rather than assumed tightness or assumed functional convergence.
All blocks retain the same global mark threshold. -/
theorem exists_corridorBlockLowerBound_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsStrictlyAlphaStable α μ) (hα₂ : α < 2)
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

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
