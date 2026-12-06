module

public import BranchProc.Analysis.Asymptotics.Scale.Block.Count

public import BranchProc.Probability.Kernel.Survival.Return.NoiseRestriction
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.FiniteVarianceLower
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tube.Corridor.SecondMoment.FamilySelection
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tube.Corridor.SecondMoment.FiniteVariance

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.BranchProc.Combinatorics.Branching _root_.Filter
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open scoped _root_.ENNReal _root_.Topology _root_.Classical

-- The long-horizon theorem consumes a joint law, not the product of its
-- marginals. No within-step independence or reproductive log-moment is used.
example (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {σ c α d : ℝ} (hν : IsCenteredSecondMoment (ν.map Prod.fst) (σ ^ 2))
    (hσ : 0 < σ) (hB : HasVanishingQuadraticTail ν Prod.snd)
    (hc : 0 ≤ c) (hα : 0 < α) (hd : (Real.pi ^ 2 / 2) * σ ^ 2 < d)
    {L : ℕ → ℝ} {H : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hH : ∀ᶠ n in atTop, 0 < H n)
    (hscale : Tendsto (fun n => L n ^ 2 / (H n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.exp (-d * H n / L n ^ 2)) ≤
      iidSequenceLaw ν (corridorEvent (-(L n / 2)) (L n / 2)
        (c / L n ^ 2) (α * L n) (H n) 0) :=
  eventually_affineCorridorProbability_ge_exp_of_finiteVariance
    ν hν hσ hB hc hα hd hL hH hscale

-- Internal starting fractions and prescribed terminal windows retain the
-- same sharp exponent, for arbitrary real widths and horizon sequences.
example (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {σ c α d a b ρ : ℝ} (hν : IsCenteredSecondMoment (ν.map Prod.fst) (σ ^ 2))
    (hσ : 0 < σ) (hB : HasVanishingQuadraticTail ν Prod.snd)
    (hc : 0 ≤ c) (hα : 0 < α) (hd : (Real.pi ^ 2 / 2) * σ ^ 2 < d)
    (ha : -(1 / 2 : ℝ) < a) (ha' : a < 1 / 2)
    (hb : -(1 / 2 : ℝ) < b) (hb' : b < 1 / 2) (hρ : 0 < ρ)
    {L : ℕ → ℝ} {H : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hH : ∀ᶠ n in atTop, 0 < H n)
    (hscale : Tendsto (fun n => L n ^ 2 / (H n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-d * H n / L n ^ 2)) ≤
      iidSequenceLaw ν (corridorEndpointEvent (-(L n / 2)) (L n / 2)
        (c / L n ^ 2) (α * L n) (H n) (a * L n)
        (Set.Icc ((b - ρ) * L n) ((b + ρ) * L n))) :=
  eventually_affineCorridorEndpointProbability_ge_exp_of_finiteVariance
    ν hν hσ hB hc hα hd ha ha' hb hb' hρ hL hH hscale

-- The endpoint formulation remains correct at time zero: the mark condition
-- is vacuous, but membership of the initial position in the target is tested.
example (ω : ℕ → ℝ × ℝ) (lower upper drift threshold initial : ℝ)
    (target : Set ℝ) :
    ω ∈ corridorEndpointEvent lower upper drift threshold 0 initial target ↔ initial ∈ target := by
  simp [corridorEndpointEvent, corridorEvent, ProbabilityTheory.RandomWalk.StaysIn,
    AdditivePath.displacement]

-- The first child is counted even when its own family is rejected: the
-- endpoint does not reproduce yet. At generation two that rejected family
-- is a strict ancestor, and both of its children are removed. A root-only
-- cutoff would incorrectly retain them.
example :
    let field : StepField ℕ ℝ := fun u i =>
      if u = [] then (if i = 0 then some 0 else none)
      else if i ≤ 1 then some 0 else none
    let A : Set (Step ℕ ℝ) := {ξ | ξ 1 = none}
    surviveAlong field [] [0, 0] ∧
      surviveAlong (fun u => Step.selectFamily A (field u)) [] [0] ∧
      ¬surviveAlong (fun u => Step.selectFamily A (field u)) [] [0, 0] := by
  simp [surviveAlong, Step.selectFamily, survive]

-- Even rejecting every family retains the empty path at generation zero.
example (field : StepField ℕ ℝ) :
    pathGeneration realPotential 0 (fun _ => 1) 0
      (fun u => Step.selectFamily ∅ (field u)) = 1 := by
  simp

-- The selected-law second moment only assumes centering and normalization
-- of the *original* law. There is no finite-cross-weight assumption.
example {X : Type*} [MeasurableSpace X] (φ : Potential X)
    (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) {variance v c d : ℝ}
    (hν : IsCenteredSecondMoment (tiltedPotentialLaw φ (-1) μ) variance)
    (hvar : 0 < variance) (hv : 0 < v) (hc : 0 ≤ c)
    (hd : 0 < d) (hcrit : d < (Real.pi ^ 2 / 2) * variance) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D ≥ D₀, ∀ K : ℝ≥0∞, ∀ lower : ℝ,
      -D ≤ lower → lower ≤ 0 → ∀ N : ℕ, 1 ≤ N → ∀ U : ℝ,
      (∫⁻ field, (pathGeneration φ N
        ((ProbabilityTheory.RandomWalk.affineCorridorThrough N lower (c / D ^ 2) D U).indicator
          (fun _ => (1 : ℝ≥0∞))) 0 field) ^ 2
        ∂BranchingProcess.offspringFieldLaw
          (μ.map (Step.selectFamily {ξ | totalPotentialWeight φ (-1) ξ ≤ K}))) ≤
      K * ENNReal.ofReal (Real.exp (3 * D ^ v + 2 * U - 2 * d * (N - 1) / D ^ 2)) *
        (∑ m : Fin N, ENNReal.ofReal (Real.exp
          (d * (m.val : ℝ) / D ^ 2 - (lower + c / D ^ 2 * (m.val : ℝ))))) +
        ENNReal.ofReal (Real.exp (U + D ^ v - d * N / D ^ 2)) :=
  exists_lintegral_pathGeneration_affineCorridor_sq_le_cutoff_mul_exp_sum_of_finiteVariance
    φ μ hb hν hvar hv hc hd hcrit

#print axioms BranchProc.ProbabilityTheory.Kernel.runPartialSteps_comp_noise
#print axioms BranchProc.ProbabilityTheory.Kernel.ofPartialStep_map_noise
#print axioms BranchProc.ProbabilityTheory.Kernel.measurable_restrictNoise
#print axioms BranchProc.ProbabilityTheory.Kernel.runPartialSteps_restrictNoise
#print axioms BranchProc.ProbabilityTheory.Kernel.endsInPrefix_restrictNoise_iff
#print axioms BranchProc.ProbabilityTheory.Kernel.survivesPrefix_restrictNoise_iff
#print axioms BranchProc.ProbabilityTheory.Kernel.eventually_pow_le_survival_restrictNoise
#print axioms BranchProc.ProbabilityTheory.RandomWalk.endsInPrefix_killedStep_iff
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.killedMarkedStep_measurable
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.survivesPrefix_killedMarkedStep_iff
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.survivesPrefix_restrictNoise_killedMarkedStep_iff
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.endsInPrefix_killedMarkedStep_iff
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.measurableSet_corridorEvent
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.eventually_affineCorridorProbability_ge_exp_of_finiteVariance
#print axioms BranchProc.Combinatorics.Branching.Step.selectFamily_measurable
#print axioms BranchProc.Combinatorics.Branching.surviveAlong_selectFamily_iff
#print axioms BranchProc.Combinatorics.Branching.displaceWith_selectFamily_eq_of_survive
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathGeneration_selectFamily_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathHistory_selectFamily_eq_of_survive
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathGenerationTerm_selectFamily_eq
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathGeneration_selectFamily_eq
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.offspringFieldLaw_map_selectFamily
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_pathGeneration_selectFamily_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_crossPotentialWeight_selectFamily_eq_restrict
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.affineTubeMRCAPairContribution_selectFamily_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_pathGeneration_affineCorridor_sq_eq_firstMoment_add_mrcaContributions
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.exists_lintegral_pathGeneration_affineCorridor_selectFamily_sq_le_crossWeight_mul_exp_sum_of_finiteVariance
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.exists_lintegral_pathGeneration_affineCorridor_sq_le_cutoff_mul_exp_sum_of_finiteVariance
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.exists_lintegral_pathGeneration_affineCorridor_sq_le_crossWeight_mul_exp_sum_of_finiteVariance
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.exists_lintegral_pathGeneration_affineCorridor_sq_le_exp_sum_of_finiteVariance

#print axioms BranchProc.Asymptotics.tendsto_succ_quotientBlockCount_mul_scale_div

#print axioms BranchProc.ProbabilityTheory.Kernel.mul_pow_mul_le_pow_of_returnKernel
#print axioms BranchProc.ProbabilityTheory.Kernel.eventually_pow_restrictNoise_ge
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.endsInPrefix_restrictNoise_killedMarkedStep_iff
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.measurableSet_corridorEndpointEvent
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.eventually_affineCorridorEndpointProbability_ge_exp_of_finiteVariance
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.eventually_lintegral_exp_affineCorridorEndpoint_ge_of_finiteVariance
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.movingCorridorThrough
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.prependHistory_mem_movingCorridorThrough_iff
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathGenerationPrefixTest_movingCorridorThrough
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.measurableSet_movingCorridorThrough
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.lintegral_pathGenerationMRCAContribution_movingCorridor_eq
