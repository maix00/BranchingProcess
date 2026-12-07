/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Step.Potential
public import BranchProc.Combinatorics.BranchingWalk.Step.Map
public import BranchProc.Combinatorics.BranchingWalk.Step.Ordering.Monotone

namespace BranchProc

/-!
# Ordering child slots through a real-valued potential

An arbitrary mark space can be ordered through a measurable real-valued
potential. This module connects the mark-level `Potential` interface to the
slot-order condition and its measurable event.

## Public declarations

Ordering through a potential is the usual increasing-step condition after
mapping each present mark through that potential:

\[
\operatorname{IsOrderedBy}(\phi,\xi)
\Longleftrightarrow
\xi.\operatorname{map}(\phi)\in\operatorname{orderedSteps}.
\]

- `Step.IsOrderedBy φ ξ` means `ξ.map φ ∈ orderedSteps`.
- `orderedBySteps φ = {ξ | ξ.IsOrderedBy φ}`; `mem_orderedBySteps_iff`
  gives this membership equivalence.
- `Step.IsOrderedBy.isSiblingClosed` proves that potential ordering implies
  the original surviving slots are sibling-closed, since mapping preserves support.
- `orderedBySteps_measurable` proves measurability of
  `orderedBySteps φ` when the slot type is countable.
-/

@[expose] public section

open _root_.MeasureTheory

namespace Combinatorics.Branching

/-- A step is ordered by `φ` when its marks, observed through `φ`, form an
increasing step. -/
def Step.IsOrderedBy {ι X : Type*} [LT ι] [MeasurableSpace X]
    (φ : Potential X) (ξ : Step ι X) : Prop :=
  (ξ.map φ) ∈ orderedSteps

/-- The set of steps ordered by a real-valued potential. -/
def orderedBySteps {ι X : Type*} [LT ι] [MeasurableSpace X]
    (φ : Potential X) : Set (Step ι X) :=
  {ξ | ξ.IsOrderedBy φ}

/-- Ordering by a potential does not change which child slots survive. -/
theorem Step.IsOrderedBy.isSiblingClosed {ι X : Type*} [LT ι] [MeasurableSpace X]
    {φ : Potential X} {ξ : Step ι X} (h : ξ.IsOrderedBy φ) : Step.IsSiblingClosed ξ := by
  intro i j hij hj
  have hclosed : Step.IsSiblingClosed (ξ.map φ) := h.1
  have hnone : (ξ.map φ) i = none := by simp [Step.map,hj]
  simpa [Step.map] using hclosed i j hij hnone

@[simp] theorem mem_orderedBySteps_iff {ι X : Type*} [LT ι]
    [MeasurableSpace X] (φ : Potential X) (ξ : Step ι X) :
    ξ ∈ orderedBySteps φ ↔ ξ.IsOrderedBy φ := Iff.rfl

theorem orderedBySteps_measurable {ι X : Type*} [Countable ι] [LT ι]
    [MeasurableSpace X] (φ : Potential X) :
    MeasurableSet (orderedBySteps (ι := ι) φ) := by
  change MeasurableSet ((Step.map φ) ⁻¹'
    (orderedSteps : Set (Step ι ℝ)))
  exact (Step.map_measurable φ.measurable_toFun) orderedSteps_measurable

end Combinatorics.Branching

end
