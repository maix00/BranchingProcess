/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Cloud.Order.Slice

namespace BranchProc

/-!
# Domination order on a cloud

`Cloud.Dominates C D` is the slice order of `Cloud/Order/Slice.lean` at every
time, on the Dirac sums of the two populations: at every time and threshold, `C`
has no more particles weakly below the threshold than `D`, counting multiplicity.
For finite counting measures this is WANG Yiyang, *Asymptotic Speed of the
N-Branching Random Walk with Infinite Offspring* (master's thesis, Fudan
University, 2026), Chapter 3, Section 3.4, relation `\succcurlyeq`.

For positions read in `OrderDual`, `dominates_orderDual_iff` gives the upper-tail
convention `\prec` of Jean Bérard and Jean-Baptiste Gouéré, “Brunet-Derrida
behavior of branching-selection particle systems on the line,” arXiv:0811.2782v3,
Section 2.1, DOI 10.48550/arXiv.0811.2782. The order-dual formula keeps the same
cloud arguments and expresses their upper-tail comparison directly.

## Public declarations

Cloud domination compares the lower tails of the slice measures at every time;
reading positions in the order dual gives the corresponding upper-tail
comparison without exchanging the clouds, whenever the half-lines used in the
order-dual measure evaluation are measurable:

\[
C.\operatorname{Dominates}D
\Longleftrightarrow
\forall t,a,\quad
\operatorname{diracSum}(C,t)(\operatorname{Iic}(a))
\le\operatorname{diracSum}(D,t)(\operatorname{Iic}(a)),
\]
\[
(C.\operatorname{mapOrderDual}).\operatorname{Dominates}
(D.\operatorname{mapOrderDual})
\Longleftrightarrow
\forall t,a,\quad
\operatorname{diracSum}(C,t)(\operatorname{Ici}(a))
\le\operatorname{diracSum}(D,t)(\operatorname{Ici}(a)).
\]

- `Cloud.Dominates C D` means that at every time `t` and threshold `a`, the
  Dirac sum of `C`'s particle positions on `Iic a` is at most that of `D`.
  `Cloud.DominatesBy φ C D` applies this order after observing positions
  through `φ`.
- Both relations are reflexive and transitive (`dominates_refl`,
  `dominates_trans`, `dominatesBy_refl`, and `dominatesBy_trans`).
- `dominates_orderDual_iff` expresses the same domination as the upper-tail
  inequalities on `Ici a` without exchanging the two clouds.
- `dominates_of_rankwiseDominates_of_countable` and
  `dominatesBy_of_rankwiseDominatesBy_of_countable` transfer rankwise particle
  comparisons to measure domination on countable particle slices.

`Cloud.dominates_iff` unfolds the slice-wise definition, while
`Cloud.dominates_of_particles_eq_empty` states
`(∀ t, C.particles t = ∅) → C.Dominates D`. The rankwise transfer laws conclude
`C.Dominates D` from `∀ t, C.RankwiseDominates D t` when the object-cloud rank map
is injective on its slice, and conclude `C.DominatesBy φ D` from the analogous
observed-position comparison. Their exact declarations are
`Cloud.dominates_of_rankwiseDominates_of_countable` and
`Cloud.dominatesBy_of_rankwiseDominatesBy_of_countable`.
-/

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory

open _root_.BranchProc.Combinatorics.UlamHarris

@[expose] public section

namespace Combinatorics

namespace Branching

variable {Time Root α X : Type*}

/-- `C` dominates `D` when it dominates `D` in every time slice, on the counting
measures of the two populations. -/
def Cloud.Dominates [MeasurableSpace X] [Preorder X]
    (C D : Cloud Time Root α X) : Prop :=
  ∀ t : Time, Measure.LowerTailDominates (C.diracSum t) (D.diracSum t)

/-- Domination through an ordered measurable observation of the position
space. The underlying positions need no order and need not be real-valued.
In the one-dimensional model this is `φ = id`; for a directional or potential
frontier it is the chosen scalar observation. -/
def Cloud.DominatesBy {Position Value : Type*}
    [MeasurableSpace Value] [Preorder Value]
    (φ : Position → Value) (C D : Cloud Time Root α Position) : Prop :=
  (C.mapPosition φ).Dominates (D.mapPosition φ)

theorem Cloud.dominates_iff [MeasurableSpace X] [Preorder X]
    (C D : Cloud Time Root α X) :
    C.Dominates D ↔
      ∀ t : Time, Measure.LowerTailDominates (C.diracSum t) (D.diracSum t) :=
  Iff.rfl

theorem Cloud.dominates_refl [MeasurableSpace X] [Preorder X]
    (C : Cloud Time Root α X) :
    C.Dominates C :=
  fun _ => Measure.lowerTailDominates_refl _

theorem Cloud.dominates_trans [MeasurableSpace X] [Preorder X]
    {C D E : Cloud Time Root α X} (hCD : C.Dominates D) (hDE : D.Dominates E) :
    C.Dominates E :=
  fun t => Measure.lowerTailDominates_trans (hCD t) (hDE t)

theorem Cloud.dominatesBy_refl {Position Value : Type*}
    [MeasurableSpace Value] [Preorder Value]
    (φ : Position → Value) (C : Cloud Time Root α Position) :
    C.DominatesBy φ C :=
  Cloud.dominates_refl _

theorem Cloud.dominatesBy_trans {Position Value : Type*}
    [MeasurableSpace Value] [Preorder Value]
    (φ : Position → Value) {C D E : Cloud Time Root α Position}
    (hCD : C.DominatesBy φ D) (hDE : D.DominatesBy φ E) :
    C.DominatesBy φ E :=
  Cloud.dominates_trans hCD hDE

/-- The same order read in the reversed order on the positions, time slice by time
slice. This is the upper-tail form of B\'erard and Gou\'er\'e. -/
theorem Cloud.dominates_orderDual_iff [MeasurableSpace X] [Preorder X]
    (C D : Cloud Time Root α X)
    (hIic : ∀ a : X, MeasurableSet (Set.Iic (OrderDual.toDual a))) :
    (C.mapOrderDual).Dominates (D.mapOrderDual) ↔
      ∀ t (a : X), C.diracSum t (Set.Ici a) ≤ D.diracSum t (Set.Ici a) := by
  constructor
  · intro h t a
    have h' := h t (OrderDual.toDual a)
    rwa [Cloud.mapOrderDual_diracSum_Iic (C := C) t a (hIic a),
      Cloud.mapOrderDual_diracSum_Iic (C := D) t a (hIic a)] at h'
  · intro h t a
    have h' := h t (OrderDual.ofDual a)
    rw [show (Set.Iic a : Set (OrderDual X)) =
      Set.Iic (OrderDual.toDual (OrderDual.ofDual a)) from rfl,
      Cloud.mapOrderDual_diracSum_Iic (C := C) t (OrderDual.ofDual a) (hIic _),
      Cloud.mapOrderDual_diracSum_Iic (C := D) t (OrderDual.ofDual a) (hIic _)]
    exact h'

/-- A slice with no particles carries no mass, so a cloud whose slices are all empty is a
least element of the domination order. -/
theorem Cloud.dominates_of_particles_eq_empty [MeasurableSpace X] [MeasurableSingletonClass X]
    [Preorder X] [Countable (RootIndexed.TreeNode Root α)] {C D : Cloud Time Root α X} (h : ∀ t, C.particles t = ∅) :
    C.Dominates D := by
  rw [Cloud.Dominates]
  intro t
  rw [Measure.LowerTailDominates]
  intro a
  have hC : C.diracSum t (Set.Iic a) = 0 := by
    rw [Cloud.diracSum_apply_of_countable C t (Set.Iic a), h t]
    exact tsum_empty
  rw [hC]
  exact zero_le

/-- On countable slices whose ranks separate their particles, the rankwise form of the order at
every time implies domination, which is the order stated on the cloud's Dirac sums. -/
theorem Cloud.dominates_of_rankwiseDominates_of_countable [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable (RootIndexed.TreeNode Root α)] [LT (RootIndexed.TreeNode Root α)]
    [Preorder X] {C D : Cloud Time Root α X}
    (hinj : ∀ t, Set.InjOn (C.sliceRank t) (C.particles t))
    (h : ∀ t, C.RankwiseDominates D t) : C.Dominates D :=
  fun t => Cloud.rankwiseDominates_diracSum_of_countable t (hinj t) (h t)

/-- Rankwise comparison of the observed positions implies domination through
that observation. -/
theorem Cloud.dominatesBy_of_rankwiseDominatesBy_of_countable
    {Position Value : Type*} [MeasurableSpace Value]
    [MeasurableSingletonClass Value]
    [Countable (RootIndexed.TreeNode Root α)]
    [LT (RootIndexed.TreeNode Root α)] [Preorder Value]
    (φ : Position → Value) {C D : Cloud Time Root α Position}
    (hinj : ∀ t, Set.InjOn ((C.mapPosition φ).sliceRank t) (C.particles t))
    (h : ∀ t, C.RankwiseDominatesBy φ D t) : C.DominatesBy φ D :=
  Cloud.dominates_of_rankwiseDominates_of_countable hinj h

end Branching

end Combinatorics

end
