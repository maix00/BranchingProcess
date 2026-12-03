module

public import BranchProc.MeasureTheory.Measure.CharacteristicFunction.PositiveDefinite
public import Mathlib.Analysis.InnerProductSpace.PiL2

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.Complex _root_.ComplexConjugate
open scoped _root_.InnerProductSpace

example (μ : ProbabilityMeasure ℝ) {n : ℕ} (ξ : Fin n → ℝ) (c : Fin n → ℂ) :
    ∑ i : Fin n, ∑ j : Fin n,
      starRingEnd ℂ (c i) * c j * charFun (μ : Measure ℝ) (ξ i - ξ j) =
      ∫ a : ℝ,
        (Complex.normSq (∑ j : Fin n, c j * exp (-(↑(⟪a, ξ j⟫_ℝ) * I))) : ℂ)
        ∂(μ : Measure ℝ) :=
  MeasureTheory.ProbabilityMeasure.charFun_sum_eq_integral_normSq μ ξ c

example (μ : ProbabilityMeasure ℝ) :
    IsPositiveDefinite (fun ξ => charFun (μ : Measure ℝ) ξ) :=
  MeasureTheory.ProbabilityMeasure.isPositiveDefinite_charFun μ

example (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
    IsPositiveDefinite
      (fun ξ => charFun (μ : Measure (EuclideanSpace ℝ (Fin 2))) ξ) :=
  MeasureTheory.ProbabilityMeasure.isPositiveDefinite_charFun μ

example (x : ℝ) :
    IsPositiveDefinite (fun ξ => charFun (Measure.dirac x) ξ) := by
  exact MeasureTheory.ProbabilityMeasure.isPositiveDefinite_charFun
    ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

example (x ξ : ℝ) :
    charFun (Measure.dirac x) ξ = Complex.exp ((ξ : ℂ) * (x : ℂ) * I) := by
  simp

#print axioms BranchProc.MeasureTheory.ProbabilityMeasure.charFun_sum_eq_integral_normSq
#print axioms BranchProc.MeasureTheory.ProbabilityMeasure.isPositiveDefinite_charFun
