module

public import BranchProc.Probability.Distributions.CharacteristicFunction.Tauberian.SecondTail
public import BranchProc.Probability.Distributions.CharacteristicFunction.Tauberian.FrequencyAverage
public import BranchProc.Probability.Distributions.CharacteristicFunction.Tauberian.FrequencyAverageLimit

open BranchProc

@[expose] public section

/-! Check exact tail inversion on general probability laws, including point
masses. No density, symmetry, or nondegeneracy is part of this API. -/

open _root_.MeasureTheory

example (y x : ℝ) (hx : 0 ≤ x) :
    Asymptotics.secondTailIntegral
      (fun t : ℝ => (Measure.dirac y).real {z : ℝ | t < |z|}) x =
      x * (min |y| x) ^ 2 / 2 - (min |y| x) ^ 3 / 3 := by
  rw [ProbabilityTheory.secondTailIntegral_twoSidedTail_eq_cappedCubic
    (Measure.dirac y) hx]
  simp

example (x : ℝ) (hx : 0 ≤ x) :
    Asymptotics.secondTailIntegral
      (fun t : ℝ => (Measure.dirac (0 : ℝ)).real {z : ℝ | t < |z|}) x = 0 := by
  rw [ProbabilityTheory.secondTailIntegral_twoSidedTail_eq_cappedCubic
    (Measure.dirac (0 : ℝ)) hx]
  simp [min_eq_left hx]

#print axioms BranchProc.ProbabilityTheory.secondTailIntegral_eq_cosineDefect_kernel
#print axioms BranchProc.ProbabilityTheory.secondTailIntegral_twoSidedTail_eq_cappedCubic
#print axioms BranchProc.ProbabilityTheory.intervalIntegral_four_cosineDefect_sub_double
#print axioms BranchProc.ProbabilityTheory.exists_pos_closedAbsTail_le_cosineDefectFrequencyAverage
#print axioms BranchProc.ProbabilityTheory.exists_pos_symmetrizedClosedAbsTail_le_normDefectFrequencyAverage
#print axioms BranchProc.ProbabilityTheory.exists_pos_closedAbsTail_le_cosineDefectFrequencyAverage_all
#print axioms BranchProc.ProbabilityTheory.tendsto_closedAbsTail_div_cosineDefect_atTop
#print axioms BranchProc.ProbabilityTheory.tendsto_symmetrizedClosedAbsTail_div_normDefect_atTop
