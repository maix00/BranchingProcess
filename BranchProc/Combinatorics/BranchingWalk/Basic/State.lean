/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Basic.State.Recursion
public import BranchProc.Combinatorics.BranchingWalk.Basic.Position.DisplacementMap

namespace BranchProc

/-!
# State updates along a branching tree

## Public declarations

* `Combinatorics.Branching.stateAlong F β s v p` follows the child marks on
  the path `p` starting at address `v` and state `s`, using the update
  $F:S\times E\to S$. No algebraic structure on either space is required.
* `BranchProc.Combinatorics.Branching.stateAlong_nil` and
  `BranchProc.Combinatorics.Branching.stateAlong_cons` give the recursion equations.
* `BranchProc.Combinatorics.Branching.stateAlong_append` states that following $p++q$
  equals following $q$ from the state and address reached after $p$.
* `BranchProc.Combinatorics.Branching.stateAlong_append_singleton` gives the child
  update, retaining the current state when that child is absent.
* `BranchProc.Combinatorics.Branching.stateAlong_rebase` identifies state recursion in a
  rebased field with recursion at the original address.
* `BranchProc.Combinatorics.Branching.stateTree` records realized states as optional node
  values, with `none` exactly at absent addresses; `stateTree_root` gives the
  root state, and `stateTree_subtree` states $V_u(v)=V(uv)$ for surviving $u$.
* `BranchProc.Combinatorics.Branching.stateTree_add` gives $V_s(u)=s+V_0(u)$
  on realized nodes in the additive specialization.
* `BranchProc.Combinatorics.Branching.stateAlong_add` specializes to
  $F(s,e)=s+d(e)$: the result is $s+\operatorname{displaceWith}(d,β,v,p)$
  in any additive monoid.
* `BranchProc.Combinatorics.Branching.RootIndexed.BranchingWalk.state` assigns states
  to a walk from its initial states and an update map.
* `BranchProc.Combinatorics.Branching.RootIndexed.BranchingWalk.state_nil` and
  `BranchProc.Combinatorics.Branching.RootIndexed.BranchingWalk.state_append_singleton`
  identify the root state and the child update.
* `BranchProc.Combinatorics.Branching.RootIndexed.BranchingWalk.state_append_singleton_of_eq_some`
  gives $V(uj)=F(V(u),e)$ when the child slot contains `some e`.

Absent child slots leave the state unchanged in this total extension. On a
realized path every slot is present, so each edge applies exactly one update.
The underlying tree and presence predicates are independent of state updates.
-/

@[expose] public section

namespace Combinatorics.Branching

open _root_.BranchProc.Combinatorics.UlamHarris

/-- Additive displacement is a specialization of general state evolution. -/
theorem stateAlong_add {α Mark State : Type*} [AddMonoid State]
    (d : Mark → State) (β : StepField α Mark) (s : State) (v p : TreeNode α) :
    stateAlong (fun x e => x + d e) β s v p = s + displaceWith d β v p := by
  induction p generalizing s v with
  | nil => simp
  | cons j p ih =>
      simp only [stateAlong_cons, displaceWith, StepField.map_apply, displace_cons]
      rw [ih]
      cases h : β v j <;> simp [Step.map, value', h, add_assoc, displaceWith]

/-- In the additive case, all realized states are translations of the states
started at zero; absent nodes remain absent. -/
theorem stateTree_add {α Mark State : Type*} [AddMonoid State]
    (d : Mark → State) (s : State) (β : StepField α Mark) :
    stateTree (fun x e ↦ x + d e) s β =
      fun u ↦ (stateTree (fun x e ↦ x + d e) 0 β u).map (fun x ↦ s + x) := by
  funext u
  by_cases hu : surviveAlong β [] u <;> simp [stateTree, stateAlong?, hu, stateAlong_add]

namespace RootIndexed.BranchingWalk

/-- Interpret a branching field in an arbitrary state space. -/
def state {Root α Mark State : Type*} (β : RootIndexed.BranchingWalk Root α Mark State)
    (F : State → Mark → State) (r : Root) (u : TreeNode α) : State :=
  stateAlong F (β.step r) (β.initial r) [] u

@[simp] theorem state_nil {Root α Mark State : Type*}
    (β : RootIndexed.BranchingWalk Root α Mark State) (F : State → Mark → State)
    (r : Root) : β.state F r [] = β.initial r := rfl

theorem state_append_singleton {Root α Mark State : Type*}
    (β : RootIndexed.BranchingWalk Root α Mark State) (F : State → Mark → State)
    (r : Root) (u : TreeNode α) (j : α) :
    β.state F r (u ++ [j]) = (β.step r u j).elim (β.state F r u) (F (β.state F r u)) := by
  simpa [state] using stateAlong_append_singleton F (β.step r) (β.initial r) [] u j

/-- A present child applies the update to its parent's state. -/
theorem state_append_singleton_of_eq_some {Root α Mark State : Type*}
    (β : RootIndexed.BranchingWalk Root α Mark State) (F : State → Mark → State)
    (r : Root) (u : TreeNode α) (j : α) (e : Mark) (h : β.step r u j = some e) :
    β.state F r (u ++ [j]) = F (β.state F r u) e := by
  rw [state_append_singleton, h]
  rfl

end RootIndexed.BranchingWalk

end Combinatorics.Branching
