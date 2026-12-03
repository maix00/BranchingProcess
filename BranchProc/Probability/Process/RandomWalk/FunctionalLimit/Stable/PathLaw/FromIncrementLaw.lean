/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Basic

public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.Process
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Centering.Attraction
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.NormalizedStep.BlockLimit
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.Convergence
public import BranchProc.Probability.Process.Stable.PathLaw.UnitInterval
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Tightness.Result
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Mogulskii
import BranchProc.Probability.Distributions.Stable.Operations.Scaling
import BranchProc.Probability.Distributions.Stable.Attraction.Strictness

namespace BranchProc

/-!
# Functional stable limits from the actual increment law

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.isTightMeasureSet_range_normalizedStepPathLaw_of_stableDomain`:
  stable scalar attraction with a canonical stable norming implies J₁
  tightness for every `0<α<2`, including arbitrary index-one drift.
  Regularly varying tails and finite truncation-bias bounds are derived
  from the same scalar convergence; no untruncated increment moment is used.
- `BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_stableClockProcessLaw_of_stableDomain`:
  raw uncentered attraction to a stable law and `α<2` construct a stable unit-interval path law P with the
  **original** limiting law μ and convergence of the actual normalized
  paths to P. No tightness, process witness, canonical time constant or
  extra increment moment is input.

Strict stability is derived from uncentered attraction, not supplied as an
extra hypothesis. The raw norming is first reindexed to the canonical time constant; the
resulting spatial factor is explicitly inverted in the path law. The
original normalization and μ are therefore preserved, not identified with
a different stable scale. The variable-block transfer uses the general
normalized-path theorem, with no second Slutsky implementation.

This supplies the `0<α<2` functional-limit bridge used after (2.8) in
Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 2.6, through its Theorem 2.4. The index-one truncation mean is controlled directly from scalar convergence.
The Gaussian endpoint remains a separate source-coverage obligation.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal

set_option backward.isDefEq.respectTransparency false

/-- The norming and scalar attraction discharge the actual tail and bounded
truncation-bias inputs of the common tightness criterion. -/
theorem isTightMeasureSet_range_normalizedStepPathLaw_of_stableDomain
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {normalization : ℕ → ℝ}
    (hnorm : IsStableNorming α ν normalization)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hα₂ : α < 2) :
    IsTightMeasureSet (Set.range fun n =>
      RandomWalk.normalizedStepPathLaw ν normalization n) := by
  have hα₀ := hStable.alpha_pos
  have htail := hDOA.isRegularlyVarying_twoSidedTail hStable hα₀ hα₂
  exact isTightMeasureSet_range_normalizedStepPathLaw_of_boundedTruncationBias
    hnorm hα₀ hα₂ htail
    (exists_eventually_truncationBias_bound_of_stable_attraction hnorm hα₀ hα₂ htail hDOA)

/-- Scalar stable attraction, with strict stability derived, constructs the full functional limit at the
original normalization. In particular, tightness is a conclusion of the
proof, not a supplied target premise. -/
theorem exists_stableClockProcessLaw_of_stableDomain
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hα₂ : α < 2) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
      TendstoInDistribution (RandomWalk.normalizedStepCadlagPathIcc normalization)
        atTop (id : CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ)
        (fun _ => iidSequenceLaw ν) (P : Measure _) := by
  have hStrict := hDOA.isStrictlyAlphaStable_of_zeroCenter hStable
  obtain ⟨d, hd, m, hm, hmratio, B, hnorm, heq, hratio, hmap, hStableB, hDOAB⟩ :=
    hDOA.exists_source_stable_norming hStable hα₂
  let q : ℝ := d ^ (1 / α)
  have hq : 0 < q := Real.rpow_pos_of_pos hd _
  let : IsProbabilityMeasure (μ.map fun x => q * x) := hmap
  have htight := isTightMeasureSet_range_normalizedStepPathLaw_of_stableDomain
    hnorm hDOAB hStableB hα₂
  have hStrictB : IsStrictlyAlphaStable α (μ.map fun x => q * x) :=
    hStrict.map_mul q hq.ne'
  obtain ⟨PB, hPB, _⟩ := exists_stableClockProcessLaw_of_tightSource hDOAB hStrictB htight
  let P := PB.map (Skorokhod.scalePath q⁻¹)
  have hμ : (μ.map fun x => q * x).map (fun x => q⁻¹ * x) = μ := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have he : (fun x : ℝ => q⁻¹ * (q * x)) = id := by
      funext x
      simp [hq.ne']
    simpa only [Function.comp_def, he] using (Measure.map_id (μ := μ))
  have hP : IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) := by
    have h := hPB.spatialScale q⁻¹ (inv_pos.mpr hq)
    change IsStableClockProcessLaw α
      ((μ.map fun x => q * x).map fun x => q⁻¹ * x) unitInterval.clock
      ((PB : Measure _).map (Skorokhod.scalePath q⁻¹)) at h
    rw [hμ] at h
    simpa only [P, ProbabilityMeasure.toMeasure_map] using h
  have hnormPos : ∀ᶠ n in atTop, 0 < B n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact hnorm.1 n hn
  have hr : Tendsto (fun n => B n / normalization n) atTop (𝓝 q⁻¹) := by
    simpa only [inv_div] using hratio.inv₀ hq.ne'
  have hbase := tendsto_normalizedStepPathLaw_of_zeroCenter_stableDomain_of_tight
    hDOAB hPB htight
  have hblock := FunctionalLimit.tendstoInDistribution_normalizedStepBlockPathLaw_of_baseLimit
    hbase (blockLength := fun n => n) tendsto_id hDOA.eventually_scale_pos hnormPos hr
  refine ⟨P, hP, ?_⟩
  have he : RandomWalk.normalizedStepBlockCadlagPathIcc normalization (fun n => n) =
      RandomWalk.normalizedStepCadlagPathIcc normalization := by
    funext n ω
    apply CadlagPath.ext
    intro t
    rfl
  rw [he] at hblock
  simpa only [P, ProbabilityMeasure.toMeasure_map] using hblock

end ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
end
