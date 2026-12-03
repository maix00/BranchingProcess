module

public import BranchProc.Analysis.Fourier.Bochner.Theorem

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

example (φ : ℝ → ℂ) (hφc : Continuous φ) (hpd : IsPositiveDefinite φ)
    (h0 : φ 0 = 1) :
    ∃ μ : ProbabilityMeasure ℝ, ∀ ξ, charFun (μ : Measure ℝ) ξ = φ ξ :=
  bochner φ hφc hpd h0

#print axioms BranchProc.ProbabilityTheory.bochner
