/-
Copyright (c) 2026 WANG Yiyang.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Combinatorics.Branching.Basic
public import BranchProc.Combinatorics.BranchingWalk.Basic.Map

namespace BranchProc

/-!
# Mapping a branching walk to its genealogy

Forgetting marks applies the optional-map induced by the constant map to the
singleton mark, so child presence and survival along every finite address are
preserved:

\[
\operatorname{toBranching}(\beta).\operatorname{step}(r)
=\operatorname{forgetMarks}(\beta.\operatorname{step}(r)),
\qquad
\operatorname{surviveAlong}(\operatorname{toBranching}(\beta).\operatorname{step}(r),v,p)
\Longleftrightarrow
\operatorname{surviveAlong}(\beta.\operatorname{step}(r),v,p).
\]

## Public declarations

* `Combinatorics.Branching.RootIndexed.BranchingWalk.toBranching β` forgets
  the spatial marks while retaining the offspring slots and root indexing.
  Its step satisfies
  `β.toBranching.step r = (β.step r).forgetMarks`.
  `BranchProc.Combinatorics.Branching.RootIndexed.BranchingWalk.surviveAlong_toBranching_iff`
  states
  `surviveAlong (β.toBranching.step r) v p ↔ surviveAlong (β.step r) v p`.

Forgetting spatial marks turns a branching walk into the corresponding
unit-marked branching process. This is a projection from the spatial model to
its genealogy.
-/

@[expose] public section

namespace Combinatorics.Branching

/-- Forget the marks of a root-indexed branching walk. The result retains the
same genealogy and initial roots, represented by unit marks. -/
def RootIndexed.BranchingWalk.toBranching
    {Root α Mark Position : Type*}
    (β : RootIndexed.BranchingWalk Root α Mark Position) :
    RootIndexed.Process Root α where
  step r := (β.step r).forgetMarks
  initial _ := PUnit.unit

@[simp] theorem RootIndexed.BranchingWalk.surviveAlong_toBranching_iff
    {Root α Mark Position : Type*}
    (β : RootIndexed.BranchingWalk Root α Mark Position)
    (r : Root) (v p : Combinatorics.UlamHarris.TreeNode α) :
    surviveAlong (β.toBranching.step r) v p ↔
      surviveAlong (β.step r) v p :=
  surviveAlong_map_iff _ _ _ _

end Combinatorics.Branching

end
