module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.StableLower

-- Arbitrary offspring alphabets specialize to Boolean slots without a sorting
-- or finite-second-moment interface. The complete source-rate assumptions
-- stay visible in these fresh public constant checks.
#check BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier.eventually_measure_survival_ge_exp_of_critical_scale (ι := Bool)
#check BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.markedCount_probability_ratio_of_exponentialTubeBounds (ι := Bool)

#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SpinalCorridor.spinalCorridorCondition_sibling_iff
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SpinalCorridor.measurableSet_spinalCorridorEvent
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SpinalCorridor.spinalCorridorEvent_iff_on_ray
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SpinalCorridor.immigration_count_on_spinalCorridor_condLExp
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SpinalCorridor.immigration_count_on_spinalCorridor_condLExp_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.SpinalCorridor.spinal_count_decomposition
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ImmigrationIntegral.normalRoot_expWeightIntegral_le
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.ImmigrationIntegral.normalRoot_expWeightIntegral_ne_top
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.ae_mrcaSum_eq_normalRootSum
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.descendantIntegral_le_originalTubeMean
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.descendantIntegral_le_uniformTubeProbability
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.normalDescendantIntegral_le_uniformTubeBounds
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.markedCount_secondMoment_le_uniformTubeBounds
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedCorridor.markedCount_probability_ratio_of_exponentialTubeBounds
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance.markedCount_firstMoment_lower
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance.corridor_endpoint_firstMoment_lower
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedEntrance.floor_entrance_firstMoment_lower
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.Moving.Affine.exists_remaining_endpoint_lower
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedRate.eventually_secondMoment_le_exp
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive.MarkedRate.exists_eventually_firstMoment_lower
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.MarkedTail.sibling_tail_of_weighted_family_tail
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.MarkedTail.marked_cutoff_of_weighted_family_tail
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier.eventually_measure_survival_ge_exp_of_critical_scale
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.AffineStable.eventually_uniform_suffix_upper
#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.Moving.Entrance.entrance_endpoint_lower
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.markedPathCount_eq_tsum_address
#print axioms BranchProc.ProbabilityTheory.BranchingProcess.State.markedPathPayoff_measurable
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.HasBoundaryNormalization.nonempty
#print axioms BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.pathGeneration_ne_zero_iff_hasPathHistoryIn

open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.ENNReal _root_.Classical

-- No supplied second moment, finite denominator, or suffix estimate: the
-- probability-one envelope is derived directly from the existing spinal law.
example {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step Bool E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (L V : ℕ → ℝ) (R : ℝ)
    {F : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hunit : ∀ p, F p ≤ 1)
    (hpath : ∀ p, F p ≠ 0 → ∀ j : Fin 3, L j ≤ p.1 j ∧ p.1 j ≤ V j)
    (hmark : ∀ p, F p ≠ 0 → ∀ j : Fin 2, p.2 j ≤ Real.log (1+Real.exp R)) :
    let P := State.treeKernel (offspringKernel φ μ) (some 0)
    let C := State.markedPathCount 0 (relativeSpinalWeight (ι := Bool) realPotential) 2 F
    ∃ S : ℝ≥0∞, 0 < S ∧ S ≠ ∞ ∧ (∫⁻ t, C t^2 ∂P) ≤ S ∧
      (∫⁻ t, C t ∂P)^2 / S ≤ P {t | C t ≠ 0} := by
  let := tiltedIncrementFieldLaw_isProbability φ μ hb
  have h := MarkedCorridor.markedCount_probability_ratio_of_exponentialTubeBounds
    φ μ hb 2 L V R hF hunit hpath hmark (fun _ => 0) (fun k hk y => by
      simp only [Real.exp_zero, ENNReal.ofReal_one]
      exact prob_le_one)
  dsimp only at h ⊢
  exact ⟨_, h⟩
