/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Assumptions.Moments
public import BranchProc.Combinatorics.BranchingWalk.Step.Potential.Affine

namespace BranchProc

/-!
# Affine changes of an ordered offspring potential

## Public declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.affine` reuses the raw
  law, legal domain and complete ordering while replacing `φ` by `a * φ + b`,
  for `a ≥ 0`. It constructs no second offspring process.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.affine_sorted` states
  that the ordered mark law is unchanged.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.affine_sortedPotentialImage`
  identifies the scalar law as the pushforward of the original scalar law under
  `Step.map (fun x => a * x + b)`, including absent slots and multiplicities.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.affine_leftmostPositivePart_le`
  proves `(a * φ(first) + b)⁺ ≤ a * φ(first)⁺ + |b|`, with zero for absence.
- `BranchProc.ProbabilityTheory.BranchingRandomWalk.StepLaw.affine_hasLeftmostFirstMoment`
  transfers the positive-part first moment under a finite raw measure. No
  exponential, negative-part or higher moment assumption is added.

The positive-slope affine normalization of a branching random walk is used in
B. Jaffuel, “The critical barrier for the survival of branching random walk with
absorption,” *Ann. Inst. H. Poincaré Probab. Statist.* 48 (2012), 989–1009,
§1, p. 990, DOI 10.1214/11-AIHP453. The elementary observation and moment
identities here do not require that work's critical or offspring assumptions.
The map acts on each present child, so a shift is accumulated once per generation;
it is not an affine map of the absolute position at every time.
-/

@[expose] public section

open _root_.MeasureTheory

namespace ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.Combinatorics.Branching

/-- Reuse an ordering under a nonnegative affine scalar observation. -/
def StepLaw.affine {ι κ X : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X) (a b : ℝ) (ha : 0 ≤ a) : StepLaw ι κ X where
  potential := L.potential.affine a b
  raw := L.raw
  ordering := {
    ordered := L.ordering
    measurable_ordered := L.ordering.measurable_ordered
    domain := L.ordering.domain
    measurableSet_domain := L.ordering.measurableSet_domain
    isOrderedBy := fun ξ hξ => (L.ordering.isOrderedBy ξ hξ).affine a b ha
    covers := L.ordering.covers
    pointMeasure_ordered := L.ordering.pointMeasure_ordered }
  ae_domain := L.ae_domain

@[simp] theorem StepLaw.affine_sorted {ι κ X : Type*} [MeasurableSpace X] [LT κ]
    (L : StepLaw ι κ X) (a b : ℝ) (ha : 0 ≤ a) :
    (L.affine a b ha).sorted = L.sorted := rfl

/-- Projecting after affine re-observation equals mapping the original scalar law. -/
theorem StepLaw.affine_sortedPotentialImage {ι κ X : Type*}
    [MeasurableSpace X] [LT κ] (L : StepLaw ι κ X) (a b : ℝ) (ha : 0 ≤ a) :
    (L.affine a b ha).sortedPotentialImage =
      L.sortedPotentialImage.map (Step.map (fun x => a * x + b)) := by
  rw [StepLaw.sortedPotentialImage, StepLaw.affine_sorted, StepLaw.sortedPotentialImage,
    Measure.map_map (Step.map_measurable (by fun_prop))
      (Step.map_measurable L.potential.measurable_toFun)]
  congr 1
  funext ξ
  exact (Step.map_map (fun x => a * x + b) L.potential ξ).symm

/-- The same positive-part bound holds on absent slots, whose value stays zero. -/
theorem StepLaw.affine_leftmostPositivePart_le {ι κ X : Type*}
    [MeasurableSpace X] [PartialOrder κ] [OrderBot κ]
    (L : StepLaw ι κ X) (a b : ℝ) (ha : 0 ≤ a) (ξ : Step ι X) :
    (L.affine a b ha).leftmostPositivePart ξ ≤ a * L.leftmostPositivePart ξ + |b| := by
  unfold StepLaw.leftmostPositivePart StepLaw.displacement
  change max ((L.ordering ξ).potentialValue' (L.potential.affine a b) ⊥) 0 ≤
    a * max ((L.ordering ξ).potentialValue' L.potential ⊥) 0 + |b|
  cases h : L.ordering ξ ⊥ with
  | none => simp [Step.potentialValue', Step.potentialAt?, h, abs_nonneg]
  | some x =>
    simp only [Step.potentialValue', Step.potentialAt?, h, Option.map_some,
      Option.getD_some, Potential.affine_apply]
    apply max_le
    · have hm := mul_le_mul_of_nonneg_left (le_max_left (L.potential x) 0) ha
      have hb := le_abs_self b
      linarith
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (abs_nonneg b)

/-- Affine re-observation preserves the only explicitly required one-sided moment. -/
theorem StepLaw.affine_hasLeftmostFirstMoment {ι κ X : Type*}
    [MeasurableSpace X] [PartialOrder κ] [OrderBot κ]
    (L : StepLaw ι κ X) [IsFiniteMeasure L.raw]
    (hfirst : HasLeftmostFirstMoment L) (a b : ℝ) (ha : 0 ≤ a) :
    HasLeftmostFirstMoment (L.affine a b ha) := by
  have hg : Integrable (fun ξ => a * L.leftmostPositivePart ξ + |b|) L.raw :=
    (hfirst.const_mul a).add (integrable_const _)
  exact hg.mono' (L.affine a b ha).leftmostPositivePart_measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact L.affine_leftmostPositivePart_le a b ha ξ)

end ProbabilityTheory.BranchingRandomWalk

end
