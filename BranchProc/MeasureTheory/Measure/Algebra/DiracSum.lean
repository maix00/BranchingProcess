/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import BranchProc.MeasureTheory.MeasurableSpace.Option
public import BranchProc.MeasureTheory.Measure.Algebra.IntegerValued

namespace BranchProc

/-!
# Dirac sums

Mathlib already defines the counting measure as
`Measure.count = Measure.sum Measure.dirac` and proves the decomposition
lemmas `Measure.sum_smul_dirac` and `Measure.map_eq_sum`. The one shape used by
this file is an indexed family of optional points: absent slots contribute zero,
while repeated present points retain their multiplicity.

## Public declarations

The option-valued Dirac sum counts present atoms in each measurable set,
retaining repeated values with their multiplicities:

\[
\operatorname{iOptionDiracSum}(f)(A)
=\sum_{i\in\iota}^{\prime}
\mathbf 1_{\{\exists x,\ f(i)=\operatorname{some}(x)\land x\in A\}}.
\]

* `BranchProc.MeasureTheory.Measure.measurable_finsetDiracSum` gives joint measurability
  in a finite index set and its locations, on any measurable mark space.
* `MeasureTheory.Measure.iOptionDiracSum f = ∑ i, (f i).elim 0 dirac` defines
  the measure of an option-valued family; `measurable_option_dirac` states that the
  one-slot map `Option X → Measure X` is measurable.
* `BranchProc.MeasureTheory.Measure.iOptionDiracSum_apply` gives its value on a measurable
  set `s` as
  `∑' i, 1` over the present points lying in `s`.
* `BranchProc.MeasureTheory.Measure.iOptionDiracSum_measurable` proves measurability of
  the full measure-valued map for countable index types.
* `BranchProc.MeasureTheory.Measure.iOptionDiracSum_apply_eq_encard` counts the present
  indices in a measurable set, including infinite multiplicity.
* `BranchProc.MeasureTheory.Measure.iOptionDiracSum_isIntegerValued` states that every
  measurable set receives a natural-number mass or `∞`, with multiplicity
  retained.
-/

@[expose] public section

open _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open scoped _root_.ENNReal

namespace MeasureTheory
open _root_.MeasureTheory

namespace Measure
open _root_.MeasureTheory _root_.MeasureTheory.Measure

variable {ι X : Type*} [MeasurableSpace X]

/-- The Dirac sum of an option-valued family: absent slots contribute zero. -/
noncomputable def iOptionDiracSum (f : ι → Option X) : Measure X :=
  sum fun i => (f i).elim 0 dirac

/-- A finite atomic measure is jointly measurable in its finite index set
and indexed locations. Repeated locations retain multiplicity. -/
theorem measurable_finsetDiracSum [Countable ι] :
    Measurable (fun p : Finset ι × (ι → X) => ∑ q ∈ p.1, dirac (p.2 q)) := by
  apply measurable_from_prod_countable_right
  intro s
  change Measurable (fun v : ι → X => ∑ q ∈ s, dirac (v q))
  exact Finset.measurable_sum s fun q _ => measurable_dirac.comp (measurable_pi_apply q)

/-- The measure contributed by one optional point is measurable in that
optional point. Absence contributes the zero measure, independently of any
algebraic structure on `X`. -/
theorem measurable_option_dirac :
    Measurable (fun x : Option X => x.elim 0 (dirac : X → Measure X)) :=
  measurable_option_elim 0 measurable_dirac

theorem iOptionDiracSum_apply (f : ι → Option X) {s : Set X} (hs : MeasurableSet s) :
    iOptionDiracSum f s =
      ∑' i, match f i with
        | some x => s.indicator (1 : X → ℝ≥0∞) x
        | none => 0 := by
  simp only [iOptionDiracSum, Measure.sum_apply _ hs]
  refine tsum_congr fun i => ?_
  cases f i <;> simp [dirac_apply' _ hs]

/-- The Dirac sum of a countable optional family is measurable as a
measure-valued function. -/
theorem iOptionDiracSum_measurable [Countable ι] :
    Measurable (iOptionDiracSum : (ι → Option X) → Measure X) := by
  refine measurable_of_measurable_coe _ fun s hs => ?_
  change Measurable (fun f : ι → Option X => iOptionDiracSum f s)
  simp_rw [iOptionDiracSum_apply _ hs]
  have hmatch (o : Option X) :
      (match o with
        | some x => s.indicator (1 : X → ENNReal) x
        | none => 0) = o.elim 0 (fun x => s.indicator 1 x) := by
    cases o <;> rfl
  simp_rw [hmatch]
  change Measurable (fun f : ι → Option X =>
    ∑' i, (f i).elim 0 (fun x => s.indicator 1 x))
  exact Measurable.tsum fun i =>
    (measurable_option_elim 0 (measurable_one.indicator hs)).comp
      (measurable_pi_apply i)

/-- Evaluation counts present indices, retaining infinite and repeated atoms. -/
theorem iOptionDiracSum_apply_eq_encard (f : ι → Option X)
    {s : Set X} (hs : MeasurableSet s) :
    iOptionDiracSum f s = ({i | ∃ x, x ∈ s ∧ f i = some x}.encard : ℝ≥0∞) := by
  classical
  let I : Set ι := {i | ∃ x, x ∈ s ∧ f i = some x}
  have hterm (i : ι) :
      (match f i with
        | some x => s.indicator (1 : X → ℝ≥0∞) x
        | none => 0) = I.indicator (fun _ => (1 : ℝ≥0∞)) i := by
    cases hi : f i with
    | none => simp [I, hi]
    | some x => by_cases hx : x ∈ s <;> simp [I, hi, hx]
  rw [iOptionDiracSum_apply f hs]
  calc
    _ = ∑' i, I.indicator (fun _ => (1 : ℝ≥0∞)) i := tsum_congr hterm
    _ = ∑' i : I, (1 : ℝ≥0∞) := (tsum_subtype I fun _ => (1 : ℝ≥0∞)).symm
    _ = I.encard := ENNReal.tsum_set_one I

/-- A Dirac sum of optional points is an integer-valued measure. Each
measurable set receives a natural-number mass or `∞`, with multiplicity. -/
theorem iOptionDiracSum_isIntegerValued (f : ι → Option X) :
    IsIntegerValued (iOptionDiracSum f) := by
  classical
  intro s hs
  let I : Set ι := {i | ∃ x, x ∈ s ∧ f i = some x}
  have hmass : iOptionDiracSum f s = (I.encard : ℝ≥0∞) :=
    iOptionDiracSum_apply_eq_encard f hs
  rcases I.finite_or_infinite with hfin | hinf
  · right
    obtain ⟨n, hn⟩ := hfin.exists_encard_eq_coe
    refine ⟨n, ?_⟩
    rw [hmass]
    exact congrArg (fun k : ENat => (k : ℝ≥0∞)) hn
  · left
    rw [hmass]
    exact congrArg (fun k : ENat => (k : ℝ≥0∞)) hinf.encard_eq

end Measure

end MeasureTheory
