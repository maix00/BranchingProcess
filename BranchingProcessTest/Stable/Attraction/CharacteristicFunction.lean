module

public import BranchProc.MeasureTheory.Measure.CharacteristicFunction.Nondegenerate

public import BranchProc.Probability.Distributions.Stable.CharacteristicFunction.Modulus

open BranchProc

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

example {α : ℝ} {μ : Measure ℝ} (h : IsAlphaStable α μ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ t : ℝ, ‖charFun μ t‖ = Real.exp (-c * |t| ^ α) :=
  h.exists_pos_norm_charFun_eq_exp

example {μ : Measure ℝ} (h : IsAlphaStable 1 μ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ t : ℝ, ‖charFun μ t‖ = Real.exp (-c * |t|) := by
  obtain ⟨c, hc, hchar⟩ := h.exists_pos_norm_charFun_eq_exp
  refine ⟨c, hc, ?_⟩
  intro t
  simpa using hchar t

#print axioms BranchProc.MeasureTheory.exists_dirac_of_norm_charFun_eq_one
#print axioms BranchProc.ProbabilityTheory.IsAlphaStable.norm_charFun_weightedSum
#print axioms BranchProc.ProbabilityTheory.IsAlphaStable.exists_pos_norm_charFun_eq_exp
