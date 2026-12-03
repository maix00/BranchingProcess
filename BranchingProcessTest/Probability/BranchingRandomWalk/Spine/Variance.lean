/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Variance

open BranchProc

@[expose] public section

#print axioms
  BranchProc.ProbabilityTheory.positive_realSecondMoment_of_positive_lintegral

#print axioms
  BranchProc.ProbabilityTheory.ae_eq_zero_of_lintegral_sq_eq_zero

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.expectedPointMass_eq_one_of_zero_tiltedSecondMoment

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.expectedChildCount_eq_one_of_zero_spineSecondMoment

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.spine_lintegral_secondMoment_pos_of_normalized_supercritical

#print axioms
  BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.spine_secondMoment_pos_of_normalized_supercritical
