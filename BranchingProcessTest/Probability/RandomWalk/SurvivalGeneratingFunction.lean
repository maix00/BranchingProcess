module

public import BranchProc.Probability.Process.RandomWalk.Fluctuation.SparreAndersen.Survival.GeneratingFunction

open BranchProc

@[expose] public section

open _root_.MeasureTheory

-- The probability theorem accepts the degenerate all-zero increment law
-- without a nondegeneracy, moment, or no-atom premise.
example := ProbabilityTheory.RandomWalk.nonnegativeSurvival_generatingFunction (Measure.dirac 0)

-- Constant survival/endpoint coefficients give the geometric-series identity.
example :
    PowerSeries.mk (fun _ : ℕ ↦ (1 : ℝ)) =
      (PowerSeries.exp ℝ).subst
        (PowerSeries.mk fun n ↦ if n = 0 then 0 else 1 / (n : ℝ)) := by
  apply PowerSeries.mk_eq_exp_subst_of_convolution _ _ rfl
  intro n
  simp [Finset.Nat.card_antidiagonal]

-- Differential uniqueness itself needs neither subtraction nor rational coefficients.
example {f g h : PowerSeries ℕ}
    (hf : PowerSeries.derivative f = f * h)
    (hg : PowerSeries.derivative g = g * h)
    (hc : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g :=
  PowerSeries.eq_of_derivative_eq_mul hf hg hc

-- The algebraic bridge also accepts negative coefficients over any characteristic-zero field.
example :
    PowerSeries.mk (fun n ↦ (-1 : ℚ) ^ n) =
      (PowerSeries.exp ℚ).subst
        (PowerSeries.mk fun n ↦ if n = 0 then 0 else (-1 : ℚ) ^ n / (n : ℚ)) := by
  apply PowerSeries.mk_eq_exp_subst_of_convolution _ _ (by simp)
  intro n
  simp only [← pow_add]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hs : (∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (k + (n - k + 1))) =
      ∑ _k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n + 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    have := Finset.mem_range.mp hk
    omega
  rw [hs]
  simp [mul_comm]

#print axioms BranchProc.PowerSeries.eq_of_derivative_eq_mul
#print axioms BranchProc.PowerSeries.eq_exp_subst_of_derivative_eq_mul
#print axioms BranchProc.PowerSeries.mk_eq_exp_subst_of_convolution
#print axioms BranchProc.ProbabilityTheory.RandomWalk.nonnegativeSurvival_generatingFunction
