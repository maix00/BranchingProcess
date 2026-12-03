module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Path.Realization

open BranchProc

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability
open _root_.BranchProc.ProbabilityTheory.RandomWalk
open _root_.BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.ENNReal _root_.Topology

example {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {α κ : ℝ} {g : ℕ → ℝ}
    (hg : Tendsto g atTop atBot) (hκ : 0 < κ)
    {coordinate : ℕ → Ω → ℝ}
    (hindep : iIndepFun coordinate P)
    (hmeasurable : ∀ k, Measurable (coordinate k))
    (hlaw : ∀ k, HasLaw (coordinate k) ν P)
    (scale : ℕ → ℝ)
    (hcanonicalFiniteUnionRate : ∀ C : FiniteCorridorUnion α,
      (∀ᶠ n : ℕ in atTop, 0 < (iidSequenceLaw ν
        {increment : ℕ → ℝ |
          terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ C.toSet}).toReal) ∧
      Tendsto (fun n : ℕ => Real.log (iidSequenceLaw ν
        {increment : ℕ → ℝ |
          terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ C.toSet}).toReal /
          g n) atTop (𝓝 (κ * C.realEnergy)))
    {G : Set (CadlagPath unitInterval ℝ)} (hG : HasVanishingEnergyGapApproximation α G) :=
  existsUnique_inner_outer_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_iid
    P hg hκ hindep hmeasurable hlaw scale hcanonicalFiniteUnionRate hG

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.existsUnique_inner_outer_log_probability_ratio_of_hasVanishingEnergyGapApproximation_of_iid
