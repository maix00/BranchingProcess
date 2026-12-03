/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Algebra.BigOperators.PartialSum
public import Mathlib.MeasureTheory.Group.Arithmetic

namespace BranchProc

/-!
# Measurability of finite partial-sum maps

For a measurable additive monoid, each coordinate of the map sending a finite
increment vector to its partial-sum path is measurable. This is the measurable
counterpart of `BranchProc.Fin.continuous_partialSum` and requires no topology on the
state space.

## Public declarations

At a fixed `t : Fin (n + 1)`, the partial sum is the sum of the first `t.val`
increments, and its dependence on the finite increment vector is measurable:

\[
\operatorname{partialSum}(x,t)=\sum_{j<t.\operatorname{val}}x(j),
\qquad
x\mapsto\operatorname{partialSum}(x,t)\text{ is measurable}.
\]

* `BranchProc.Fin.measurable_partialSum`: for `time : Fin (length + 1)`, the map
  `increments ↦ Fin.partialSum increments time` from `Fin length → E` to `E`
  is measurable.
-/

@[expose] public section

namespace Fin
open _root_.Fin

variable {E : Type*} [MeasurableSpace E] [AddMonoid E] [MeasurableAdd₂ E]

/-- The partial sum at a fixed time is measurable as a function of the finite
increment vector. -/
theorem measurable_partialSum {length : ℕ} (time : Fin (length + 1)) :
    Measurable (fun increments : Fin length → E => partialSum increments time) := by
  induction time using Fin.induction with
  | zero => exact measurable_const
  | succ time ih =>
    have hm := ih.add (measurable_pi_apply time)
    have heq : (fun increments : Fin length → E =>
        partialSum increments time.succ) =
      (fun increments : Fin length → E => partialSum increments time.castSucc) +
        (fun increments : Fin length → E => increments time) := by
      funext increments
      simp only [partialSum_succ, Pi.add_apply]
    exact heq ▸ hm

end Fin
