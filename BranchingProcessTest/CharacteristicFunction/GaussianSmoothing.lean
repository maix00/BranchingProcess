module

public import BranchProc.Probability.Distributions.CharacteristicFunction.GaussianSmoothing

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

example (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    (∫ s : ℝ, Real.exp (-Real.pi * s ^ 2) *
      (1 - ‖charFun μ (2 * Real.pi * u * s)‖ ^ 2)) =
      ∫ x : ℝ, 1 - Real.exp (-Real.pi * u ^ 2 * x ^ 2)
        ∂symmetrizedMeasure μ :=
  integral_gaussian_normCharFunDefect_eq_laplaceDefect μ u

#print axioms BranchProc.ProbabilityTheory.charFun_symmetrizedMeasure
#print axioms BranchProc.ProbabilityTheory.charFun_symmetrizedMeasure_re
#print axioms BranchProc.ProbabilityTheory.integral_gaussian_charFunDefect_eq_laplaceDefect
#print axioms BranchProc.ProbabilityTheory.integral_gaussian_normCharFunDefect_eq_laplaceDefect
