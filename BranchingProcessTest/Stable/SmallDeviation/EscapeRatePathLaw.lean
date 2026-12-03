module

public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer

open BranchProc

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.NNReal

section

variable {Ω : Type*} [MeasurableSpace Ω]
variable {α : ℝ} {μ : Measure ℝ}
variable {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
variable {X : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]

example (hP : ProbabilityTheory.IsStableClockProcessLaw α μ
      unitInterval.clock P)
    (hX : ProbabilityTheory.IsStableLevyProcess α μ X Q)
    (hcdf : 0 < ProbabilityTheory.cdf μ 0 ∧
      ProbabilityTheory.cdf μ 0 < 1) :
    ∃ C, ProbabilityTheory.HasStableProcessEscapeRate α μ P C :=
  hP.hasStableProcessEscapeRate_of_isStableLevyProcess hX hcdf

end

#check ProbabilityTheory.IsStableClockProcessLaw.hasStableProcessEscapeRate_of_isStableLevyProcess

#print axioms
  BranchProc.ProbabilityTheory.IsStableClockProcessLaw.hasStableProcessEscapeRate_of_isStableLevyProcess
