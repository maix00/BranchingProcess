/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Probability.BranchingRandomWalk.Spine.Variance

@[expose] public section

#print axioms
  ProbabilityTheory.positive_realSecondMoment_of_positive_lintegral

#print axioms
  ProbabilityTheory.ae_eq_zero_of_lintegral_sq_eq_zero

#print axioms
  ProbabilityTheory.BranchingRandomWalk.Spine.expectedPointMass_eq_one_of_zero_tiltedSecondMoment

#print axioms
  ProbabilityTheory.BranchingRandomWalk.Spine.expectedChildCount_eq_one_of_zero_spineSecondMoment

#print axioms
  ProbabilityTheory.BranchingRandomWalk.Spine.spine_lintegral_secondMoment_pos_of_normalized_supercritical

#print axioms
  ProbabilityTheory.BranchingRandomWalk.Spine.spine_secondMoment_pos_of_normalized_supercritical
