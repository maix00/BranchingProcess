module

public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.FromIncrementLaw
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLimit.Block
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.StableBlocks

open BranchProc BranchProc.ProbabilityTheory
open BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

@[expose] public section

-- No tightness, reference process, canonical time constant or moment is input.
-- In particular, the stable law and normalization in the output are unchanged.
example {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hStable : IsStrictlyAlphaStable α μ) (hα₂ : α < 2) (hne : α ≠ 1) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
      TendstoInDistribution (RandomWalk.normalizedStepCadlagPathIcc B)
        atTop (id : CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ)
        (fun _ => iidSequenceLaw ν) (P : Measure _) :=
  exists_stableClockProcessLaw_of_stableDomain hDOA hStable hα₂ (Or.inl hne)

#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.tendstoInDistribution_normalizedStepBlockPathLaw_of_baseLimit
#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.isTightMeasureSet_range_normalizedStepPathLaw_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.exists_stableClockProcessLaw_of_stableDomain
#print axioms BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable.tendstoInDistribution_normalizedStepBlockPathLaw_of_baseTightness

#print axioms BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_corridorBlockLowerBound_of_stableDomain
