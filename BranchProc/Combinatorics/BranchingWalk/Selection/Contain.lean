/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Basic.BranchingWalk

namespace BranchProc

/-!
# Selection containment on branching walks

`RootIndexed.SelectContain β β'` says that `β` is a selection of `β'`: its initial
population is contained in that of `β'`, and every survive child of `β` has
the same displacement in `β'`. It is the partial order that a
selection mechanism preserves: selecting can only remove particles or
children, never change or add one.

Every branching walk is parent-closed because survival is defined by all
successive edge-presence conditions along an address. Selecting a sub-walk
preserves only the marks and positions of its surviving particles; sibling
order is handled separately by the ordered-step API after any reindexing.

## Public declarations

* `Combinatorics.Branching.RootIndexed.SelectContain β β'` means that the
  initial positions agree and every surviving selected child has the same
  optional step as in the containing walk:
  \[
    (\forall r,\; \beta_0(r)=\beta'_0(r))
      \land
    (\forall r,u,i,\; \operatorname{survive}(\beta_r(u),i)
      \implies \beta_r(u)(i)=\beta'_r(u)(i)).
  \]
* `BranchProc.Combinatorics.Branching.RootIndexed.SelectContain.refl` and
  `BranchProc.Combinatorics.Branching.RootIndexed.SelectContain.trans` give reflexivity
  and transitivity; `BranchProc.Combinatorics.Branching.RootIndexed.SelectContain.antisymm`
  proves equality from mutual containment.
* `BranchProc.Combinatorics.Branching.RootIndexed.instPartialOrder` equips
  `RootIndexed.BranchingWalk` with the `PartialOrder` whose relation is
  `SelectContain`.
* `BranchProc.Combinatorics.Branching.SelectContain` is the single-root specialization
  obtained by taking the root type to be `PUnit`.
-/

@[expose] public section

namespace Combinatorics

namespace Branching

namespace RootIndexed

/-- `β` is a selection of `β'`: every root keeps its initial position, and every
selected child survives with the same displacement in the containing walk. -/
def SelectContain {Root α Mark Position : Type*}
    (β β' : RootIndexed.BranchingWalk Root α Mark Position) : Prop :=
  (∀ r, β.initial r = β'.initial r) ∧
    ∀ r u i, survive (β.step r u) i → β.step r u i = β'.step r u i

namespace SelectContain

variable {Root α Mark Position : Type*}

@[refl] theorem refl
    (β : RootIndexed.BranchingWalk Root α Mark Position) : SelectContain β β :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩

@[trans] theorem trans
    {β₁ β₂ β₃ : RootIndexed.BranchingWalk Root α Mark Position}
    (h₁ : SelectContain β₁ β₂) (h₂ : SelectContain β₂ β₃) :
    SelectContain β₁ β₃ := by
  obtain ⟨hi₁, hs₁⟩ := h₁
  obtain ⟨hi₂, hs₂⟩ := h₂
  refine ⟨fun r => (hi₁ r).trans (hi₂ r), ?_⟩
  intro r u i hp
  rcases hp with ⟨x, hx⟩
  have hs₁u : β₁.step r u i = β₂.step r u i := hs₁ r u i ⟨x, hx⟩
  have hx₂ : β₂.step r u i = some x := by rw [hs₁u] at hx; exact hx
  have hs₂u : β₂.step r u i = β₃.step r u i := hs₂ r u i ⟨x, hx₂⟩
  exact hs₁u.trans hs₂u

theorem antisymm {β β' : RootIndexed.BranchingWalk Root α Mark Position}
    (h : SelectContain β β') (h' : SelectContain β' β) : β = β' := by
  obtain ⟨hi, hs⟩ := h
  obtain ⟨hi', hs'⟩ := h'
  apply RootIndexed.BranchingWalk.ext
  · funext r
    funext u i
    by_cases hp : survive (β.step r u) i
    · exact hs r u i hp
    · have hωnone : β.step r u i = none := by
        cases hω : β.step r u i with
        | none => rfl
        | some x => exact (hp ⟨x, hω⟩).elim
      have hnp : ¬ survive (β'.step r u) i := by
        intro hq
        rcases hq with ⟨y, hy⟩
        have hrev : β'.step r u i = β.step r u i := hs' r u i ⟨y, hy⟩
        have hsurvive : β.step r u i = some y := by rw [hrev] at hy; exact hy
        exact hp ⟨y, hsurvive⟩
      have hω'none : β'.step r u i = none := by
        cases hω' : β'.step r u i with
        | none => rfl
        | some y => exact (hnp ⟨y, hω'⟩).elim
      rw [hωnone, hω'none]
  · funext r
    exact hi r

end SelectContain

instance instPartialOrder {Root α Mark Position : Type*} :
    PartialOrder (RootIndexed.BranchingWalk Root α Mark Position) where
  le := SelectContain
  le_refl := SelectContain.refl
  le_trans := by
    intro a b c hab hbc
    exact SelectContain.trans hab hbc
  le_antisymm := by
    intro a b hab hba
    exact SelectContain.antisymm hab hba

end RootIndexed

/-- Single-root selection containment, definitionally the `PUnit` instance of
root-indexed containment. -/
abbrev SelectContain {α Mark Position : Type*}
    (β β' : BranchingWalk α Mark Position) : Prop :=
  RootIndexed.SelectContain β β'

end Branching

end Combinatorics
