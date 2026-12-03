module

public import BranchProc.Analysis.Asymptotics.Sequence.Exponential.LogRate
public import BranchProc.Probability.Kernel.Survival.Return.VariableBlocks

public import BranchProc.Probability.Distributions.Stable.Attraction.Strictness

public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.FromIncrementLaw
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLimit.Block
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.StableBlocks
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.StableLower
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.StableRate
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.HorizontalTube.StableUpper

open BranchProc BranchProc.ProbabilityTheory
open BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

@[expose] public section

-- No tightness, reference process, canonical time constant or moment is input.
-- Strict stability is derived; the stable law and normalization are unchanged.
example {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hα₂ : α < 2) (hne : α ≠ 1) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
      TendstoInDistribution (RandomWalk.normalizedStepCadlagPathIcc B)
        atTop (id : CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ)
        (fun _ => iidSequenceLaw ν) (P : Measure _) :=
  exists_stableClockProcessLaw_of_stableDomain hDOA hStable hα₂ (Or.inl hne)

-- Index one needs no sine-centering condition for this algebraic law bridge.
example {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {B : ℕ → ℝ} (h : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hstable : IsAlphaStable 1 μ) : IsStrictlyAlphaStable 1 μ :=
  h.isStrictlyAlphaStable_of_zeroCenter hstable

-- The full-horizon rate keeps the raw clock and has no block parameter input.
example (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hα₂ : α < 2)
    (hcenter : α ≠ 1 ∨ IsMogulskiiIndexOneCentered (ν.map Prod.fst) B)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧ ∃ C : ℝ, C < 0 ∧
      ∀ D < d * C, ∀ (scale threshold : ℕ → ℝ) (horizon : ℕ → ℕ),
        Tendsto scale atTop atTop → (∀ᶠ n in atTop, 0 < horizon n) →
        Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
          (horizon n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
          ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
        ∀ᶠ n in atTop,
          ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) /
            stableScaleTime α (ν.map Prod.fst) (scale n))) ≤
          iidSequenceLaw ν (RandomWalk.SmallDeviation.Marked.corridorEvent
            (-scale n) (scale n) 0 (threshold n) (horizon n) 0) := by
  obtain ⟨d, hd, _, P, _, C, hEscape, hbound⟩ :=
    RandomWalk.SmallDeviation.Marked.exists_corridorLowerRate_of_stableDomain
      ν hDOA hStable hα₂ hcenter hcdf
  refine ⟨d, hd, C, hEscape.negative, ?_⟩
  intro D hD scale threshold horizon hscale hH hsmall htail
  have h := hbound (-1) 1 D (by norm_num) (by norm_num)
    (by simpa using hD) scale threshold horizon hscale hH hsmall htail
  simpa using h

-- Matching bounds give an actual logarithmic limit, not merely a lower rate.
example (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hα₂ : α < 2)
    (hcenter : α ≠ 1 ∨ IsMogulskiiIndexOneCentered (ν.map Prod.fst) B)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧ ∃ C : ℝ, C < 0 ∧
      ∀ (scale threshold : ℕ → ℝ) (horizon : ℕ → ℕ),
        Tendsto scale atTop atTop → (∀ᶠ n in atTop, 0 < horizon n) →
        Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
          (horizon n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
          ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
        Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
          (horizon n : ℝ) * Real.log ((iidSequenceLaw ν
            (RandomWalk.SmallDeviation.Marked.corridorEvent
              (-scale n) (scale n) 0 (threshold n) (horizon n) 0)).toReal))
          atTop (𝓝 (d * C)) := by
  obtain ⟨d, hd, _, P, _, C, hEscape, hrate⟩ :=
    RandomWalk.SmallDeviation.Marked.exists_corridorLogRate_of_stableDomain
      ν hDOA hStable hα₂ hcenter hcdf
  refine ⟨d, hd, C, hEscape.negative, ?_⟩
  intro scale threshold horizon hscale hH hsmall htail
  have h := hrate (-1) 1 (by norm_num) (by norm_num)
    scale threshold horizon hscale hH hsmall htail
  norm_num at h
  exact h.2

#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.tendstoInDistribution_normalizedStepBlockPathLaw_of_baseLimit
#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.isTightMeasureSet_range_normalizedStepPathLaw_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_stableClockProcessLaw_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.tendstoInDistribution_normalizedStepBlockPathLaw_of_baseTightness

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_corridorBlockLowerBound_of_stableDomain

#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.isStrictlyAlphaStable_of_zeroCenter

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_corridorClockBlockLowerBound_of_stableDomain

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_corridorLowerRate_of_stableDomain

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.HorizontalTube.eventually_closedIntervalProbability_le_exp_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_corridorLogRate_of_stableDomain

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.eventually_transitionBlockProbability_ge_of_pathLawLimit
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_transitionBlockLowerBound_of_stableDomain

#print axioms BranchProc.Asymptotics.tendsto_mul_log_of_eventually_exp_bounds
#print axioms BranchProc.ProbabilityTheory.Kernel.mul_mul_le_pow_add_add_apply_of_mem
#print axioms BranchProc.ProbabilityTheory.Kernel.mul_pow_mul_le_pow_of_returnKernelSequence
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_endpointLowerRate_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_endpointLogRate_of_stableDomain
