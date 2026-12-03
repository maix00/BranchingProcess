module

public import BranchProc.Probability.Distributions.Stable.Gaussian.Basic

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.NNReal

/-- The reverse characterization returns a genuinely nondegenerate Gaussian. -/
example {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : IsStrictlyAlphaStable 2 μ) :
    ∃ v : ℝ≥0, v ≠ 0 ∧ μ = gaussianReal 0 v :=
  h.exists_gaussianReal_zero

#print axioms BranchProc.ProbabilityTheory.IsStrictlyAlphaStable.exists_gaussianReal_zero
