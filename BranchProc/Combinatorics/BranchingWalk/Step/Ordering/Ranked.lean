/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Combinatorics.BranchingWalk.Step.Ordering.ByPotential
public import BranchProc.Combinatorics.BranchingWalk.Step.Measure.PointMeasure
public import BranchProc.Combinatorics.Selection.NSelection.Enumeration
import BranchProc.MeasureTheory.Selection.NSelection.Enumeration
import BranchProc.MeasureTheory.Selection.NSelection.ByValue

namespace BranchProc

/-!
# Measurable ranked ordering on the lower-finite domain

## Public declarations

- `Step.ranked`: optional marks read at the complete ranked enumeration of
  potential/old-slot keys; no probability law or moment hypothesis is involved.
- `Step.ranked_eq_some_iff`: an output mark comes from a present old slot with
  precisely that many strict predecessors, on the lower-finite domain.
- `Step.ranked_eq_none_of_not_lowerFinite`: every output is absent off the domain.
- `Step.ranked_covers`: every old slot appears exactly once with its mark unchanged
  on the domain; equal marks retain their separate original slots.
- `Step.ranked_siblingClosed` and `Step.ranked_isOrderedBy`: the sorted output
  always has a present initial segment and nondecreasing potential, including
  the empty fallback.
- `Step.ranked_measurable`: the entire map on raw steps is measurable for an
  arbitrary measurable mark space, without measurable-selection assumptions.
- `Step.ranked_eq_none_iff`: present output ranks equal the present ranks of
  the underlying label enumeration; `Step.ranked_eq_none_iff_of_finite` gives
  absence exactly at ranks at least the finite raw support cardinality.
- `Step.ranked_pointMeasure`: on the valid domain,
  $\operatorname{stepPointMeasure}(\xi.\operatorname{ranked}(\phi))
  =\operatorname{stepPointMeasure}(\xi)$, including coincident-mark multiplicities.

This construction reuses finite totalized first-N selection and measurable
optional rank lookup. It does not choose a samplewise infinite enumeration,
assert coverage on inadmissible configurations, or define a second offspring law.
-/

@[expose] public section

open scoped _root_.ENNReal

open _root_.MeasureTheory
open _root_.BranchProc.Combinatorics.Selection.NSelection

namespace Combinatorics.Branching

variable {X : Type*} [MeasurableSpace X]

/-- A measurable ordering candidate defined on every raw step. Its complete
coverage is asserted only on the lower-finite potential/old-slot domain. -/
noncomputable def Step.ranked (φ : Potential X) (ξ : Step ℕ X) : Step ℕ X :=
  fun n => (enumerateBy (ξ.potentialValue' φ) (support ξ) n).bind ξ

/-- Exact raw-slot and rank characterization of a sorted mark. -/
theorem Step.ranked_eq_some_iff (φ : Potential X) (ξ : Step ℕ X) (n : ℕ) (x : X) :
    ξ.ranked φ n = some x ↔
      ∃ p, IsLowerFiniteBy (ξ.potentialValue' φ) (support ξ) ∧ ξ p = some x ∧
        {q | q ∈ support ξ ∧
          valueKey (ξ.potentialValue' φ) q < valueKey (ξ.potentialValue' φ) p}.ncard = n := by
  rw [Step.ranked, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨p, hp, hx⟩
    exact ⟨p, ((enumerateBy_eq_some_iff _ _ _ _).1 hp).1, hx,
      ((enumerateBy_eq_some_iff _ _ _ _).1 hp).2.2⟩
  · rintro ⟨p, hg, hx, hr⟩
    exact ⟨p, (enumerateBy_eq_some_iff _ _ _ _).2 ⟨hg, ⟨x, hx⟩, hr⟩, hx⟩

/-- A raw step outside the domain receives the completely absent fallback. -/
theorem Step.ranked_eq_none_of_not_lowerFinite (φ : Potential X) (ξ : Step ℕ X)
    (hbad : ¬ IsLowerFiniteBy (ξ.potentialValue' φ) (support ξ)) (n : ℕ) :
    ξ.ranked φ n = none := by
  simp [Step.ranked, enumerateBy_eq_none_of_not_lowerFinite _ _ hbad]

private theorem ranked_survive_iff (φ : Potential X) (ξ : Step ℕ X) (n : ℕ) :
    survive (ξ.ranked φ) n ↔ enumerateBy (ξ.potentialValue' φ) (support ξ) n ≠ none := by
  constructor
  · rintro ⟨x, hx⟩ hnone
    simp [Step.ranked, hnone] at hx
  · intro h
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨x, hx⟩ := ((enumerateBy_eq_some_iff _ _ _ _).1 hp).2.1
    exact ⟨x, by simp [Step.ranked, hp, hx]⟩

/-- Every present old slot has one and only one new rank, with its mark unchanged. -/
theorem Step.ranked_covers (φ : Potential X) (ξ : Step ℕ X)
    (hg : IsLowerFiniteBy (ξ.potentialValue' φ) (support ξ))
    {p : ℕ} {x : X} (hx : ξ p = some x) :
    ∃! n, enumerateBy (ξ.potentialValue' φ) (support ξ) n = some p ∧
      ξ.ranked φ n = some x := by
  obtain ⟨n, hn, hu⟩ := enumerateBy_covers _ hg (show p ∈ support ξ from ⟨x, hx⟩)
  refine ⟨n, ⟨hn, by simp [Step.ranked, hn, hx]⟩, ?_⟩
  intro m hm
  exact hu m hm.1

/-- Sorted output always has a present initial segment, including the empty fallback. -/
theorem Step.ranked_siblingClosed (φ : Potential X) (ξ : Step ℕ X) :
    (ξ.ranked φ).IsSiblingClosed := by
  intro i j hij hi
  by_contra hj
  have hs : survive (ξ.ranked φ) j := Option.ne_none_iff_exists'.mp hj
  have hh := enumerateBy_ne_none_of_le (ξ.potentialValue' φ) (support ξ) hij.le
    ((ranked_survive_iff φ ξ j).1 hs)
  obtain ⟨x, hx⟩ := (ranked_survive_iff φ ξ i).2 hh
  rw [hi] at hx
  cases hx

/-- Sorted marks increase by potential; the output is ordered even off the domain. -/
theorem Step.ranked_isOrderedBy (φ : Potential X) (ξ : Step ℕ X) :
    (ξ.ranked φ).IsOrderedBy φ := by
  refine ⟨?_, ?_⟩
  · intro i j hij hi
    have hnone : ξ.ranked φ i = none := Option.map_eq_none_iff.mp hi
    exact Option.map_eq_none_iff.mpr (ξ.ranked_siblingClosed φ i j hij hnone)
  · apply (siblingRel_optionMap_iff (fun x y => φ x ≤ φ y) (· ≤ ·) φ
      (fun _ _ => Iff.rfl) (ξ.ranked φ)).2
    intro i j x y hij hx hy
    obtain ⟨p, hp, hpx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨q, hq, hqy⟩ := Option.bind_eq_some_iff.mp hy
    have hkey := enumerateBy_key_lt (ξ.potentialValue' φ) (support ξ) hij hp hq
    have hle := Prod.Lex.monotone_fst_ofLex hkey.le
    simpa [Step.potentialValue', Step.potentialAt?, hpx, hqy] using hle

/-- All optional rank coordinates are measurable on the full raw space. -/
theorem Step.ranked_measurable (φ : Potential X) :
    Measurable (Step.ranked φ : Step ℕ X → Step ℕ X) := by
  apply measurable_pi_iff.mpr
  intro n
  have hA : Measurable (support : Step ℕ X → Set ℕ) := by
    rw [measurable_set_iff]
    intro p
    exact measurableSet_setOfPred.mp (survive_measurableSet p)
  have he := measurable_enumerateBy (fun ξ : Step ℕ X => ξ.potentialValue' φ)
    support hA (measurable_valueKey_lt _ (Step.potentialValue'_measurable φ)) n
  have hf : Measurable (fun ξ : Step ℕ X =>
      (enumerateBy (ξ.potentialValue' φ) (support ξ) n).elim none (fun p => ξ p)) := by
    apply BranchProc.Measurable.option_elim (ho := he) measurable_const
    exact measurable_from_prod_countable_left (fun p => measurable_pi_apply p)
  convert hf using 1
  funext ξ
  unfold Step.ranked
  cases enumerateBy (ξ.potentialValue' φ) (support ξ) n <;> rfl

/-- The optional raw-slot enumeration and the sorted mark have the same present ranks. -/
theorem Step.ranked_eq_none_iff (φ : Potential X) (ξ : Step ℕ X) (n : ℕ) :
    ξ.ranked φ n = none ↔ enumerateBy (ξ.potentialValue' φ) (support ξ) n = none := by
  classical
  simpa only [survive_iff_ne_none, not_iff_not] using ranked_survive_iff φ ξ n

/-- A finite raw support gives exactly its cardinality present sorted marks. -/
theorem Step.ranked_eq_none_iff_of_finite (φ : Potential X) (ξ : Step ℕ X)
    (hfinite : (support ξ).Finite) (n : ℕ) :
    ξ.ranked φ n = none ↔ (support ξ).ncard ≤ n := by
  rw [Step.ranked_eq_none_iff, enumerateBy_eq_none_iff_of_finite _ hfinite]

/-- Sorting preserves the complete counting measure with multiplicity on its valid domain. -/
theorem Step.ranked_pointMeasure (φ : Potential X) (ξ : Step ℕ X)
    (hg : IsLowerFiniteBy (ξ.potentialValue' φ) (support ξ)) :
    stepPointMeasure (ξ.ranked φ) = stepPointMeasure ξ := by
  classical
  ext s hs
  rw [stepPointMeasure_apply _ s hs, stepPointMeasure_apply _ s hs]
  let f : ℕ → ℝ≥0∞ := fun p => match ξ p with
    | some x => if x ∈ s then 1 else 0
    | none => 0
  change (∑' n, match ξ.ranked φ n with
    | some x => if x ∈ s then 1 else 0
    | none => 0) = ∑' p, f p
  calc
    _ = ∑' n, (enumerateBy (ξ.potentialValue' φ) (support ξ) n).elim 0 f := by
      apply tsum_congr
      intro n
      unfold Step.ranked
      cases h : enumerateBy (ξ.potentialValue' φ) (support ξ) n with
      | none => rfl
      | some p => cases hx : ξ p <;> simp [f, hx]
    _ = ∑' p : support ξ, f p.1 := enumerateBy_tsum _ hg f
    _ = ∑' p, f p := tsum_subtype_eq_of_support_subset (by
      intro p hp
      cases h : ξ p with
      | none => simp [f, h] at hp
      | some x => exact ⟨x, h⟩)

end Combinatorics.Branching

end
