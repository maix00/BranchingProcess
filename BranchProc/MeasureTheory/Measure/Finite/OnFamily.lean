/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Bornology

namespace BranchProc

public section

/-!
# Finiteness of a measure on a family of sets

The single condition behind both the abstract point-process axiom and the
left-half-line finiteness means that a measure is finite on every member of a
family `𝒜` of sets. There is one definition, `IsFiniteOnFamily`, and three
instances of the family:

* `compactFamily` recovers mathlib's `IsFiniteMeasureOnCompacts`, the standard
  locally-finite counting-measure axiom;
* `leftRayFamily` gives "locally finite on the left";
* `rightRayFamily` is its mirror image, obtained by the same definition.

Nothing in the definition is specific to an order, a topology, or the real
line. In particular the left and right versions are the *same* statement for
mirrored families, so no theorem has to be reproved for the right side. What
is genuinely asymmetric is only the direction of the enumeration chosen later,
not this finiteness condition.

## Public declarations

Finiteness on a family means finite mass on each of its members; the compact
family specialization is Mathlib's locally finite-on-compacts property:

\[
\operatorname{IsFiniteOnFamily}(\nu,\mathcal A)
\iff \forall A\in\mathcal A,\quad \nu(A)<\infty,
\qquad
\operatorname{IsFiniteOnFamily}(\nu,\operatorname{compactFamily}(E))
\iff \operatorname{IsFiniteMeasureOnCompacts}(\nu).
\]

* `MeasureTheory.IsFiniteOnFamily ν 𝒜` means
  `∀ s ∈ 𝒜, ν s ≠ ∞`; `IsFiniteOnFamily.mono` restricts this property along
  `𝒜 ⊆ ℬ`, and `IsFiniteOnFamily.of_finiteMeasure` proves it for a finite
  measure.
* `MeasureTheory.compactFamily E`, `leftRayFamily E`, and `rightRayFamily E`
  are respectively `{s | IsCompact s}`, `range Set.Iic`, and `range Set.Ici`.
  `IsLeftLocallyFinite ν` and `IsRightLocallyFinite ν` abbreviate
  `IsFiniteOnFamily` for the left- and right-ray families.
* `IsLeftLocallyFinite.apply` and `IsRightLocallyFinite.apply` give
  `ν (Iic a) ≠ ∞` and `ν (Ici a) ≠ ∞`; `mem_rightRayFamily_iff_orderDual`
  identifies right rays with left rays in `OrderDual E`.
* `isFiniteOnFamily_compactFamily_iff` states that finiteness on compact sets
  is equivalent to `IsFiniteMeasureOnCompacts`.
* `isLeftLocallyFinite_of_finiteMeasure` derives left-ray finiteness from a
  finite measure, and `IsLeftLocallyFinite.isFiniteMeasureOnCompacts` proves
  that left-ray finiteness on `ℝ` implies compact finiteness.
-/

open _root_.MeasureTheory
open scoped _root_.ENNReal

namespace MeasureTheory
open _root_.MeasureTheory

/-- A measure is finite on every member of a family of sets. -/
def IsFiniteOnFamily {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (𝒜 : Set (Set E)) : Prop :=
  ∀ s ∈ 𝒜, ν s ≠ ∞

theorem IsFiniteOnFamily.mono {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {𝒜 ℬ : Set (Set E)}
    (h : IsFiniteOnFamily ν ℬ) (hsub : 𝒜 ⊆ ℬ) : IsFiniteOnFamily ν 𝒜 :=
  fun s hs => h s (hsub hs)

/-- A finite measure is finite on every family of sets. This is the measure
level form of the derivation: a finite total mass forces finiteness on
each left ray. -/
theorem IsFiniteOnFamily.of_finiteMeasure {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [IsFiniteMeasure ν] {𝒜 : Set (Set E)} :
    IsFiniteOnFamily ν 𝒜 :=
  fun s _ => ne_top_of_le_ne_top (measure_ne_top ν Set.univ) (measure_mono (Set.subset_univ s))

/-- The family of compact subsets. -/
def compactFamily (E : Type*) [TopologicalSpace E] : Set (Set E) :=
  {s | IsCompact s}

/-- The family of left rays `(-∞, a]`, written in mathlib's canonical spelling
`Set.range Set.Iic` (the spelling used by `isPiSystem_Iic` and
`borel_eq_generateFrom_Iic`). -/
def leftRayFamily (E : Type*) [Preorder E] : Set (Set E) :=
  Set.range (Set.Iic : E → Set E)

/-- The family of right rays `[a, ∞)`, the mirror family `Set.range Set.Ici`. -/
def rightRayFamily (E : Type*) [Preorder E] : Set (Set E) :=
  Set.range (Set.Ici : E → Set E)

/-- Finiteness on every left ray: "locally finite on the left". -/
abbrev IsLeftLocallyFinite {E : Type*} [MeasurableSpace E] [Preorder E]
    (ν : Measure E) : Prop :=
  IsFiniteOnFamily ν (leftRayFamily E)

/-- Finiteness on every right ray. It is the same condition with the order
reversed, which is why a dedicated left-only theory is not needed. -/
abbrev IsRightLocallyFinite {E : Type*} [MeasurableSpace E] [Preorder E]
    (ν : Measure E) : Prop :=
  IsFiniteOnFamily ν (rightRayFamily E)

/-- The unfolded form of left-ray finiteness: each ray alone is finite. -/
theorem IsLeftLocallyFinite.apply {E : Type*} [MeasurableSpace E] [Preorder E]
    {ν : Measure E} (h : IsLeftLocallyFinite ν) (a : E) : ν (Set.Iic a) ≠ ∞ :=
  h (Set.Iic a) ⟨a, rfl⟩

/-- The unfolded form of right-ray finiteness. -/
theorem IsRightLocallyFinite.apply {E : Type*} [MeasurableSpace E] [Preorder E]
    {ν : Measure E} (h : IsRightLocallyFinite ν) (a : E) : ν (Set.Ici a) ≠ ∞ :=
  h (Set.Ici a) ⟨a, rfl⟩

/-- Right rays are exactly left rays in the dual order, so the left/right
difference is purely the choice of orientation. -/
theorem mem_rightRayFamily_iff_orderDual (E : Type*) [Preorder E] (s : Set E) :
    s ∈ rightRayFamily E ↔ s ∈ leftRayFamily (OrderDual E) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨OrderDual.toDual a, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨OrderDual.ofDual b, rfl⟩

/-- Finiteness on the compact family is exactly mathlib's
`IsFiniteMeasureOnCompacts`. -/
theorem isFiniteOnFamily_compactFamily_iff {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] (ν : Measure E) :
    IsFiniteOnFamily ν (compactFamily E) ↔ IsFiniteMeasureOnCompacts ν := by
  constructor
  · intro h
    exact ⟨fun K hK => lt_top_iff_ne_top.mpr (h K hK)⟩
  · intro h
    have h' := h
    exact fun K hK => hK.measure_ne_top

/-- A finite total mass gives finiteness on the left rays, mirroring the
corresponding sufficient condition. -/
theorem isLeftLocallyFinite_of_finiteMeasure {ν : Measure ℝ} [IsFiniteMeasure ν] :
    IsLeftLocallyFinite ν :=
  IsFiniteOnFamily.of_finiteMeasure

/-- Left-ray finiteness implies compact finiteness on `ℝ`, because every
compact subset is bounded above: the left-ray condition is strictly stronger
than the point-process axiom. -/
theorem IsLeftLocallyFinite.isFiniteMeasureOnCompacts {ν : Measure ℝ}
    (hν : IsLeftLocallyFinite ν) : IsFiniteMeasureOnCompacts ν where
  lt_top_of_isCompact := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.bddAbove
    exact lt_of_le_of_lt (measure_mono fun _x hx => hR hx)
      (lt_top_iff_ne_top.mpr (hν (Set.Iic R) ⟨R, rfl⟩))

end MeasureTheory
