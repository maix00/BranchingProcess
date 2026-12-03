/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Cadlag.Skorokhod.PathClass.StepCorridor.Basic
public import BranchProc.Topology.Cadlag.Skorokhod.Corridor.Basic

namespace BranchProc

/-!
# Constant step corridors and uniform-clearance comparisons

## Public declarations

- `BranchProc.Skorokhod.PathClass.StepCorridor.constantCorridorEvent`: pointwise strict
  constant bounds with zero initial value; `corridorSet_constant_eq` identifies
  this with the existing step-corridor event.
- `ContinuousAdmissibleStepCorridor.constantBounds` and `constantBounds_toSet`:
  a corridor containing zero has a continuous admissible constant path.
- `scaledConstantCorridorEvent` and `scaledConstantCorridorEvent_eq_toSet`:
  multiplication of both boundaries by a positive scale preserves that form.
- `rangeInOpenInterval_subset_pointwiseCorridor`: a uniformly interior range
  lies pointwise inside any wider interval.
- `constantCorridorEvent_subset_rangeInOpenInterval`: a pointwise strict
  corridor lies uniformly inside every strictly wider corridor.

These deterministic statements are independent of stable laws and probability.
They are moved unchanged from the stable-probability module, whose proof now
imports this owner. A càdlàg path can have an unattained left limit on a boundary;
pointwise strict and positive uniform clearance are therefore kept distinct.
-/

@[expose] public section

open _root_.Set
open scoped _root_.Topology

namespace Skorokhod.PathClass.StepCorridor

/-- The exact pointwise-strict corridor between finite constant boundaries,
with the pinned-zero starting condition. -/
def constantCorridorEvent (lower upper : ℝ) : Set (CadlagPath unitInterval ℝ) :=
  {f | f ⊥ = 0 ∧ ∀ t, lower < f t ∧ f t < upper}

theorem corridorSet_constant_eq (lower upper : ℝ) :
    corridorSet (StepBoundary.constant (upper : EReal))
      (StepBoundary.constant (lower : EReal)) = constantCorridorEvent lower upper := by
  ext f
  simp [corridorSet, constantCorridorEvent, StepBoundary.eval_constant]

/-- The constant corridor is an `M₂` corridor whenever it contains the
origin.  The constant zero path witnesses continuous admissibility. -/
def ContinuousAdmissibleStepCorridor.constantBounds {lower upper : ℝ}
    (hlower : lower < 0) (hupper : 0 < upper) : ContinuousAdmissibleStepCorridor where
  upper := StepBoundary.constant (upper : EReal)
  lower := StepBoundary.constant (lower : EReal)
  hasContinuousAdmissiblePath := by
    let f : C(unitInterval, ℝ) := ContinuousMap.const unitInterval 0
    refine ⟨f, rfl, ?_⟩
    rw [corridorSet_constant_eq]
    constructor
    · rfl
    · intro t
      simp only [f, ContinuousMap.const_apply, Skorokhod.ofContinuousMap_apply]
      exact ⟨hlower, hupper⟩

@[simp]
theorem ContinuousAdmissibleStepCorridor.constantBounds_toSet {lower upper : ℝ}
    (hlower : lower < 0) (hupper : 0 < upper) :
    (ContinuousAdmissibleStepCorridor.constantBounds hlower hupper).toSet =
      constantCorridorEvent lower upper := by
  simp [ContinuousAdmissibleStepCorridor.toSet, FiniteStepCorridor.toSet,
    ContinuousAdmissibleStepCorridor.constantBounds, corridorSet_constant_eq]

/-- The exact event obtained by shrinking a fixed constant corridor by the
positive factor `a`. -/
def scaledConstantCorridorEvent (a lower upper : ℝ) :
    Set (CadlagPath unitInterval ℝ) :=
  constantCorridorEvent (a * lower) (a * upper)

theorem scaledConstantCorridorEvent_eq_toSet
    {a lower upper : ℝ} (ha : 0 < a) (hlower : lower < 0) (hupper : 0 < upper) :
    scaledConstantCorridorEvent a lower upper =
      (ContinuousAdmissibleStepCorridor.constantBounds (mul_neg_of_pos_of_neg ha hlower)
        (mul_pos ha hupper)).toSet := by
  simp [scaledConstantCorridorEvent, ContinuousAdmissibleStepCorridor.constantBounds_toSet]

theorem rangeInOpenInterval_subset_pointwiseCorridor
    {lo hi lower upper : ℝ}
    (hlo : lo < lower) (hhi : upper < hi) :
    Skorokhod.rangeInOpenInterval lower upper ⊆
      {f : CadlagPath unitInterval ℝ | ∀ t, lo < f t ∧ f t < hi} := by
  intro f hf
  obtain ⟨margin, hmargin, hpath⟩ := hf
  intro t
  refine ⟨?_, ?_⟩
  · obtain ⟨hlo', _⟩ := hpath t
    linarith
  · obtain ⟨_, hhi'⟩ := hpath t
    linarith

theorem constantCorridorEvent_subset_rangeInOpenInterval
    {lower upper lo hi : ℝ}
    (hlo : lo < lower) (hhi : upper < hi) :
    constantCorridorEvent lower upper ⊆
      Skorokhod.rangeInOpenInterval lo hi := by
  intro f hf
  rcases hf with ⟨_, hpath⟩
  let margin : ℝ := min (lower - lo) (hi - upper) / 2
  have hmargin : 0 < margin := by
    dsimp [margin]
    exact half_pos (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi))
  refine ⟨margin, hmargin, fun t => ?_⟩
  obtain ⟨hl, hu⟩ := hpath t
  constructor <;> dsimp [margin] <;> have hm := min_le_left (lower - lo) (hi - upper) <;>
    have hm' := min_le_right (lower - lo) (hi - upper) <;> linarith

end Skorokhod.PathClass.StepCorridor

end
