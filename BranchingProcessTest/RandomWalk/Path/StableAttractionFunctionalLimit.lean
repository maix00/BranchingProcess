module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.Prefix

public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Critical

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.StableRangeUpper
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.StablePartitionUpper
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.VariableUpper

public import BranchProc.Probability.Process.RandomWalk.Path.Window.ContinuousBoundary
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.ClosedGrid
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.Uniform

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Stable.Normalization

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.StableRate

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.Partition

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.TerminalStep

public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility

public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Centering.Attraction
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.Tightness.Result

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
    (hStable : IsAlphaStable α μ) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
      TendstoInDistribution (RandomWalk.normalizedStepCadlagPathIcc B)
        atTop (id : CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ)
        (fun _ => iidSequenceLaw ν) (P : Measure _) :=
  exists_stableClockProcessLaw_of_stableDomain hDOA hStable

-- The raw clock uses the variance of the limiting Gaussian, without a
-- second moment of ν or positivity of every normalization in its prefix.
example {ν : Measure ℝ} [IsProbabilityMeasure ν] {v : NNReal}
    {B : ℕ → ℝ}
    (h : IsInDomainOfAttractionAlong ν (gaussianReal 0 v) B (fun _ => 0))
    (hv : v ≠ 0) :
    Tendsto (fun n : ℕ => stableScaleTime 2 ν (B n) / (n : ℝ))
      atTop (𝓝 (v : ℝ)⁻¹) :=
  h.tendsto_stableScaleTime_div_of_gaussian hv

-- The actual index-one path limit accepts the original stable law and no
-- sine-centering or zero-drift input.
example {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {B : ℕ → ℝ} (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hStable : IsAlphaStable 1 μ) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw 1 μ unitInterval.clock (P : Measure _) ∧
      TendstoInDistribution (RandomWalk.normalizedStepCadlagPathIcc B)
        atTop (id : CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ)
        (fun _ => iidSequenceLaw ν) (P : Measure _) :=
  exists_stableClockProcessLaw_of_stableDomain hDOA hStable

-- Index two uses normal attraction, not finite variance of the increment law.
example {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {B : ℕ → ℝ} (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hStable : IsAlphaStable 2 μ) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw 2 μ unitInterval.clock (P : Measure _) ∧
      TendstoInDistribution (RandomWalk.normalizedStepCadlagPathIcc B)
        atTop (id : CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ)
        (fun _ => iidSequenceLaw ν) (P : Measure _) :=
  exists_stableClockProcessLaw_of_stableDomain hDOA hStable

-- Index one needs no sine-centering condition for this algebraic law bridge.
example {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {B : ℕ → ℝ} (h : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hstable : IsAlphaStable 1 μ) : IsStrictlyAlphaStable 1 μ :=
  h.isStrictlyAlphaStable_of_zeroCenter hstable

-- The full-horizon rate keeps the raw clock and has no block parameter input.
example (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ)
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
      ν hDOA hStable hcdf
  refine ⟨d, hd, C, hEscape.negative, ?_⟩
  intro D hD scale threshold horizon hscale hH hsmall htail
  have h := hbound (-1) 1 D (by norm_num) (by norm_num)
    (by simpa using hD) scale threshold horizon hscale hH hsmall htail
  simpa using h

-- Matching bounds give an actual logarithmic limit, not merely a lower rate.
example (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ)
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
      ν hDOA hStable hcdf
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

#print axioms BranchProc.ProbabilityTheory.RandomWalk.abs_truncatedIncrementMean_sub_le
#print axioms BranchProc.ProbabilityTheory.RandomWalk.measure_abs_sum_le_of_large_truncated_mean
#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_eventually_truncationBias_bound_of_stable_attraction
#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.isTightMeasureSet_range_normalizedStepPathLaw_of_boundedTruncationBias

#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.exists_pos_tendsto_stableScaleTime_div_of_zeroCenter

#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.tendsto_stableScaleTime_div_of_gaussian

-- At n=1, the terminal-left path uses no increment, including when its
-- first actual step is arbitrary. This guards the endpoint offset.
example (scale : ℕ → ℝ) (ξ η : ℕ → ℝ) :
    RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale 1 ξ =
      RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale 1 η :=
  RandomWalk.terminalLeftNormalizedStepCadlagPathIcc_congr_prefix scale (by omega)
    (fun j hj => by omega)

#print axioms BranchProc.ProbabilityTheory.measurableSet_sequencePrefixFiltration_of_invariant
#print axioms BranchProc.ProbabilityTheory.RandomWalk.terminalLeftNormalizedStepCadlagPathIcc_congr_prefix
#print axioms BranchProc.ProbabilityTheory.RandomWalk.measurableSet_terminalLeftNormalizedStepCadlagPathIcc_preimage_prefix
#print axioms BranchProc.ProbabilityTheory.RandomWalk.measure_terminalLeftNormalizedStepCadlagPathIcc_preimage_inter_last
#print axioms BranchProc.ProbabilityTheory.RandomWalk.InClosedCorridorOnGrid.of_terminalLeft_and_last
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.measure_closedGrid_ge_terminalLeft_mul_last
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.tendsto_measure_abs_fst_le_and_snd_le

#print axioms BranchProc.ProbabilityTheory.Kernel.mul_apply_le_comp_apply_of_mem
#print axioms BranchProc.ProbabilityTheory.Kernel.prod_le_list_prod_apply_of_mem

#print axioms BranchProc.ProbabilityTheory.Kernel.prod_le_pow_sum_apply_of_mem
#print axioms BranchProc.ProbabilityTheory.RandomWalk.timeStep_measurable
#print axioms BranchProc.ProbabilityTheory.RandomWalk.endsInPrefix_timeStep_iff
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.movingMarkedStep_measurable
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.endsInPrefix_movingMarkedStep_iff
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.measurableSet_movingCorridorEndpointEvent
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.pow_movingMarkedStep_apply
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.measure_corridorEndpointEvent_le_movingMarkedStep
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.prod_le_measure_movingCorridorEndpointEvent

#print axioms BranchProc.MeasureTheory.tendsto_uniformGrid_average
#print axioms BranchProc.ContinuousMap.exists_uniformCorridor_partition_margin
#print axioms BranchProc.Skorokhod.PathClass.StepCorridor.continuousAt_continuousBoundaryRealEnergy_shift
#print axioms BranchProc.ProbabilityTheory.RandomWalk.terminalLeftNormalizedStepCadlagPathIcc_exists_nearby_grid
#print axioms BranchProc.ProbabilityTheory.RandomWalk.eventually_terminalLeft_between_of_closedGrid
#print axioms BranchProc.Asymptotics.FloorPartition.cut_zero
#print axioms BranchProc.Asymptotics.FloorPartition.monotone_cut
#print axioms BranchProc.Asymptotics.FloorPartition.cut_last
#print axioms BranchProc.Asymptotics.FloorPartition.blockStart_eq_cut
#print axioms BranchProc.Asymptotics.FloorPartition.tendsto_length_div_nat
#print axioms BranchProc.Asymptotics.FloorPartition.dist_grid_le_of_mem_cell
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.measurableSet_continuousCorridorEvent
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.movingCorridorEndpointEvent_subset_continuousCorridorEvent
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.eventually_measure_continuousCorridorEvent_le_enlargedPath
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_partitionLowerBound_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.eventually_continuousCorridor_probability_le_exp
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_continuousCorridorLowerRate_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_continuousCorridorEndpointLowerRate_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_continuousCorridorLogRate_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.source_finiteCorridorUnion_rates_of_rawSource
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.continuousBoundary_logRate_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.tendsto_stableScaleTime_div_of_smallDeviationScale

#print axioms BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.exists_source_stable_norming

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.exists_source_reindexed_mogulskii_data

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.exists_source_finiteCorridorUnion_rates_of_rawSource

#print axioms BranchProc.ProbabilityTheory.RandomWalk.measurableSet_closedGridCorridorEvent

#print axioms BranchProc.ProbabilityTheory.RandomWalk.initial_mem_of_mem_closedGridCorridorEvent

#print axioms BranchProc.ProbabilityTheory.RandomWalk.eventually_closedGrid_subset_enlargedPath

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.exists_closedGridCorridorLowerRate_of_stableDomain

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.eventually_closedGridProbability_le_exp_of_stableDomain

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.exists_sup_closedGridLogRate_of_stableDomain

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.measure_continuousCorridorEvent_le_closedGrid

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Range.eventually_rangeProbability_le_exp_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Partition.eventually_closedCellsProbability_le_exp_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.eventually_variableClosedGridProbability_le_exp_of_stableDomain
#print axioms BranchProc.ContinuousMap.eventually_uniformCorridor_outer_sections
#print axioms BranchProc.Asymptotics.FloorPartition.dist_grid_le_of_cut

-- Original critical balance supplies the lower bound; no regular variation,
-- original variance, probability normalization or stable-domain input is used.
example {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {α : ℝ} {scale : ℕ → ℝ}
    (hscale : Tendsto scale atTop atTop)
    (hbalance : Tendsto (fun n => scale n * stableScaleTime α ν (scale n) / n)
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / scale n) atTop (𝓝 0) := by
  exact StableScaleTime.tendsto_log_nat_div (by norm_num : (0 : ℝ) < 1 / 2) hscale
    (hbalance.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))

#print axioms BranchProc.ProbabilityTheory.StableScaleTime.exists_eventually_nat_le_cube
#print axioms BranchProc.ProbabilityTheory.StableScaleTime.tendsto_log_nat_div

#print axioms BranchProc.Asymptotics.FloorPartition.exists_prefix_cut

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.eventually_prefixProbability_le_exp_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.prependHistory_history_mem_div_corridor_iff
