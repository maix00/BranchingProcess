/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.MeasureTheory.Convergence.SecondMoment.FromPolynomialTails

open BranchProc

@[expose] public section

/-!
# Axiom audit for polynomial-tail second-moment convergence
-/

#print axioms BranchProc.ProbabilityTheory.tendsto_integral_sq_of_polynomial_tails_log_fourth_moment
