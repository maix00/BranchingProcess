/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Independence.Integration.Basic

open BranchProc

@[expose] public section

/-!
# Axiom audit for the finite-sum event expectation bound
-/

#print axioms BranchProc.ProbabilityTheory.integral_const_add_finset_abs_mul_indicator_le
