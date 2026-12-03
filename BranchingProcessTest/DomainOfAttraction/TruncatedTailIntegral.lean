module

public import BranchProc.Probability.Distributions.Moments.Truncated.TailIntegral

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.Topology

example (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (hTail : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => μ.real {x : ℝ | u < |x|}) (-α)) :
    Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ∫ t in (0:ℝ)..u, truncatedSquareTailIntegral μ t)
      (3 - α) :=
  (ProbabilityTheory.IsRegularlyVaryingAtTop.twoSidedTail_iff_integratedTruncatedSquareTail
    μ hα₀ hα₂).mp hTail

example (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (hIntegral : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ∫ t in (0:ℝ)..u, truncatedSquareTailIntegral μ t)
      (3 - α)) :
    Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => μ.real {x : ℝ | u < |x|}) (-α) :=
  (ProbabilityTheory.IsRegularlyVaryingAtTop.twoSidedTail_iff_integratedTruncatedSquareTail
    μ hα₀ hα₂).mpr hIntegral

example (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (hIntegral : Asymptotics.IsRegularlyVaryingAtTop
      (fun u : ℝ => ∫ t in (0:ℝ)..u, truncatedSquareTailIntegral μ t)
      (3 - α)) :
    Asymptotics.IsSlowlyVaryingAtTop
      (fun u : ℝ => u ^ (α - 2) * truncatedSecondMoment μ u) :=
  truncatedSecondMomentFactor_isSlowlyVarying_of_integratedTruncatedSquareTail
    μ hα₀ hα₂ hIntegral

#print axioms BranchProc.ProbabilityTheory.firstTailIntegral_twoSidedTail_eq_half_truncatedSquareTailIntegral
#print axioms BranchProc.ProbabilityTheory.secondTailIntegral_twoSidedTail_eq_half_intervalIntegral_truncatedSquareTailIntegral
#print axioms BranchProc.ProbabilityTheory.IsRegularlyVaryingAtTop.twoSidedTail_iff_integratedTruncatedSquareTail
#print axioms BranchProc.ProbabilityTheory.truncatedSecondMomentFactor_isSlowlyVarying_of_integratedTruncatedSquareTail
