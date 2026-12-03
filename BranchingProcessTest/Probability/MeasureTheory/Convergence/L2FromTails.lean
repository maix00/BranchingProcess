/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.MeasureTheory.Convergence.SecondMoment.FromTails

open BranchProc

@[expose] public section

/-!
# Axiom audit for second-moment convergence from two-sided tails
-/

#print axioms BranchProc.ProbabilityTheory.integral_sq_le_threshold_add_fourthTail
#print axioms BranchProc.ProbabilityTheory.tendsto_integral_sq_of_tendsto_fourthTailControl
#print axioms BranchProc.ProbabilityTheory.tendsto_integral_sq_zero_of_uniform_fourthMoment_and_tails
