/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.FamilySelection
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.Basic

namespace BranchProc

/-!
# Ordered child-pair moments under whole-family selection

## Public declarations

In `ProbabilityTheory.BranchingRandomWalk.Spine`:

* `pathGenerationChildMeanOffDiagonal_selectFamily_le` compares the actual
  selected descendant means with their original-law means for every measurable
  nonnegative history test. No exponential normalization or moment is used.
The actual comparison is reused by the affine tube estimates; it supplies
no stable-tail implication and does not replace the relative sibling cutoff
in B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.4, pp.10–11.

-/

@[expose] public section
namespace ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.ProbabilityTheory _root_.MeasureTheory
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)
open _root_.BranchProc.ProbabilityTheory.RandomWalk
open scoped _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

theorem pathGenerationChildMeanOffDiagonal_selectFamily_le {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    {A : Set (Step ℕ X)} (hA : MeasurableSet A) (n : ℕ)
    {F : (Fin (n + 2) → ℝ) → ℝ≥0∞} (hF : Measurable F) (x : ℝ) (ξ : Step ℕ X) :
    pathGenerationChildMeanOffDiagonal φ (μ.map (Step.selectFamily A)) n F x ξ ≤
      pathGenerationChildMeanOffDiagonal φ μ n F x ξ := by
  have hchild (i : ℕ) :
      (∫⁻ η, pathGenerationChildObservable φ n F x i ξ η
        ∂offspringFieldLaw (μ.map (Step.selectFamily A))) ≤
      ∫⁻ η, pathGenerationChildObservable φ n F x i ξ η ∂offspringFieldLaw μ := by
    by_cases hi : survive ξ i
    · simp only [pathGenerationChildObservable, survivingPotentialTest, hi, ↓reduceIte]
      exact lintegral_pathGeneration_selectFamily_le φ μ hA n
        (hF.comp ((prependHistory_joint_measurable n).comp (measurable_const.prodMk measurable_id))) _
    · simp [pathGenerationChildObservable, survivingPotentialTest, hi]
  unfold pathGenerationChildMeanOffDiagonal
  apply tsum_le_tsum
  intro i
  apply tsum_le_tsum
  intro j
  dsimp only
  split_ifs with hij
  · exact mul_le_mul' (hchild i) (hchild j)
  · exact le_refl _


end ProbabilityTheory.BranchingRandomWalk.Spine
end
