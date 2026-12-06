module

public import BranchProc.MeasureTheory.Integral.Moments.FiniteSum

open BranchProc

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.ENNReal _root_.BigOperators

/-- The finite-bin aggregation is non-vacuous on a one-point family: the single
summand integral is bounded by its bin bound times the factor's integral. -/
example (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] :
    ∫⁻ ω : Fin 2, (1 : ℝ≥0∞) * (1 : ℝ≥0∞) ∂μ ≤
      (1 : ℝ≥0∞) * ∫⁻ ω : Fin 2, (1 : ℝ≥0∞) ∂μ := by
  simpa using lintegral_mul_sum_le_sum_mul_lintegral μ
    (fun _ : Fin 2 => (1 : ℝ≥0∞)) measurable_const
    (fun _ _ => (1 : ℝ≥0∞)) (fun _ => 1) 1
    (by intro k hk ω h; simp)

/-- The uniform-bound form, again for one summand. -/
example (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] :
    ∫⁻ ω : Fin 2, (1 : ℝ≥0∞) * (1 : ℝ≥0∞) ∂μ ≤
      ((1 : ℝ≥0∞) * 1) * ∫⁻ ω : Fin 2, (1 : ℝ≥0∞) ∂μ := by
  simpa using lintegral_mul_sum_le_card_mul_lintegral μ
    (fun _ : Fin 2 => (1 : ℝ≥0∞)) measurable_const
    (fun _ _ => (1 : ℝ≥0∞)) (1 : ℝ≥0∞) 1
    (by intro k hk ω h; simp)

#print axioms BranchProc.MeasureTheory.lintegral_mul_sum_le_sum_mul_lintegral
#print axioms BranchProc.MeasureTheory.lintegral_mul_sum_le_card_mul_lintegral
#print axioms BranchProc.MeasureTheory.integral_pow_sum_le_of_uniform_moment_bound
