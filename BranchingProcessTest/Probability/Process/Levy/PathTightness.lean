/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.PathLaw

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

/-!
The index-one call has only the original scalar attraction and sine-centering
inputs, not a tightness, moment, inverse-norming or common-cutoff premise.
The generic test gives every level its own cutoff explicitly, yet obtains
one sequence whose simultaneous failure bound holds even at horizon zero.
-/

example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν μ : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {Y : ℝ≥0 → Ω' → ℝ} (hY : IsStableLevyProcess 1 (μ : Measure ℝ) Y P')
    {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ) B (fun _ => 0))
    (hcenter : RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered (ν : Measure ℝ) B) :
    Tendsto (fun n : ℕ => (h.unitIntervalPathLaw (n : ℝ≥0)).map
      (Skorokhod.scalePath (B n)⁻¹)) atTop
        (𝓝 (hY.toIsLevyProcess.unitIntervalPathLaw 1)) := by
  exact h.tendsto_normalizedPathLaw_of_stable_attraction ν μ hν hY hDOA
    (fun _ => hcenter)

example (μ : ℕ → ProbabilityMeasure (CadlagPath unitInterval ℝ))
    (hlevel : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η →
      ∃ N : ℕ, ∃ g : ℝ, 0 < g ∧ ∀ n ≥ N,
        (μ n : Measure (CadlagPath unitInterval ℝ))
          (Skorokhod.admitsOscillationPartition (E := ℝ) g ε)ᶜ ≤ η)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ gap tolerance : ℕ → ℝ, (∀ m, 0 < gap m) ∧ (∀ m, 0 < tolerance m) ∧
      Tendsto tolerance atTop (𝓝 0) ∧ ∀ n,
        (μ n : Measure (CadlagPath unitInterval ℝ))
          (Skorokhod.admitsOscillationPartitionSequence (E := ℝ) gap tolerance)ᶜ ≤ η := by
  apply exists_uniform_oscillationPartitions_of_eventual_levelBounds
    (fun n => (μ n : Measure (CadlagPath unitInterval ℝ)))
    (fun _ => isTightMeasureSet_singleton) _ hη
  intro ε hε η hη
  obtain ⟨N, g, hg, hN⟩ := hlevel ε hε η hη
  exact ⟨g, hg, eventually_atTop.2 ⟨N, hN⟩⟩

#print axioms BranchProc.Skorokhod.OscillationBoundedOnPartition.norm_le_of_uniformGrid
#print axioms BranchProc.MeasureTheory.exists_uniform_oscillationPartitions_of_eventual_levelBounds
#print axioms BranchProc.MeasureTheory.isTightMeasureSet_range_of_evalTight_of_eventual_partitionBounds
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.measure_partitionFailure_le_of_shortMaximum
#print axioms BranchProc.ProbabilityTheory.HasIndepIncrements.pathLaw_partitionFailure_le_of_shortMaximum
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.exists_eventually_partitionBound_of_attraction
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.exists_uniform_partitionSequence_of_attraction
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.isTightMeasureSet_normalizedPathLaws_of_attraction
#print axioms BranchProc.ProbabilityTheory.IsLevyProcess.tendsto_normalizedPathLaw_of_stable_attraction
