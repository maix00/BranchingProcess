/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Cloud.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

namespace BranchProc

/-!
# Measurability of time-indexed clouds

## Public declarations

The measurable structure is induced by the time-indexed point-set coordinate;
in particular, membership of a fixed point at a fixed time is measurable:

\[
\mathcal{M}_{\operatorname{CloudSet}}
=\operatorname{comap}(C\mapsto C.\operatorname{points},\,\mathcal{M}_{\operatorname{Time}\to\operatorname{Set}(X)}),
\qquad
\{C:x\in C.\operatorname{points}(t)\}\in\mathcal{M}_{\operatorname{CloudSet}}.
\]

The measurable space on `CloudSet Time X` is induced by the coordinate map
`C ↦ C.points`.  Thus membership of every fixed time-space point in a cloud is
a measurable event.

The public API includes `CloudSet.instMeasurableSpace`, the coordinate
σ-algebra on `CloudSet Time X`, and the measurability results
`CloudSet.measurable_points` and `CloudSet.measurable_vertexSet` for the
point-set coordinate and space-time vertex-set maps.

`CloudSet.measurableSet_points_mem t x` gives the coordinate event
`{C | x ∈ C.points t}` as a measurable set.
-/

@[expose] public section

namespace Combinatorics

namespace Branching

namespace CloudSet

variable {Time X : Type*}

/-- The coordinate σ-algebra on time-indexed clouds. -/
instance instMeasurableSpace : MeasurableSpace (CloudSet Time X) :=
  MeasurableSpace.comap (fun C : CloudSet Time X => C.points) inferInstance

theorem measurable_points :
    Measurable (fun C : CloudSet Time X => C.points) :=
  Measurable.of_comap_le le_rfl

@[simp] theorem measurableSet_points_mem (t : Time) (x : X) :
    MeasurableSet {C : CloudSet Time X | x ∈ C.points t} :=
  MeasurableSet.preimage (measurableSet_mem x)
    ((measurable_pi_apply t).comp measurable_points)

theorem measurable_vertexSet :
    Measurable (fun C : CloudSet Time X => C.vertexSet) := by
  rw [measurable_set_iff]
  intro p
  rcases p with ⟨t, x⟩
  change Measurable (fun C : CloudSet Time X => x ∈ C.points t)
  exact measurableSet_setOfPred.mp (measurableSet_points_mem (t := t) (x := x))

end CloudSet

end Branching

end Combinatorics

end
