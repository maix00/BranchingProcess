/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Measure.Finite.OnFamily
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.OuterMeasure.AE

namespace BranchProc

public section

/-!
# Almost-everywhere finiteness from a dominating functional

This is the abstract form of the computation used to derive
"locally finite on the left". Nothing here mentions `ℝ`, an order, or the
exponential weight: if a random measure is dominated on every member of a
family by a constant times a random functional `W`, and `W` is integrable,
then the measure is a.e. finite on that family.

One instance takes `𝒜` to be the left rays, `W` to be the total
exponential weight `∑ₓ e^{-λx}` and `C (Iic A) = e^{λA}`; the pointwise
inequality `N(A) ≤ e^{λA} W` is the required integrand estimate.

## Public declarations

An integrable random bound controls finiteness of a random measure on each
set in the family:

\[
\nu_\omega(A)\le C(A)W(\omega),\quad
\int^- W\,dP<\infty,\quad C(A)<\infty
\Longrightarrow \nu_\omega(A)<\infty\quad\text{for }P\text{-almost every }\omega.
\]

* `BranchProc.MeasureTheory.ae_finiteOnFamily_of_dominated` states that if `W` is
  a.e.-measurable with `∫⁻ W dP < ∞`, `C s < ∞` for each `s ∈ 𝒜`, and
  `ν ω s ≤ C s * W ω` a.e. for every `s ∈ 𝒜`, then
  `ν ω s ≠ ∞` a.e. for each such `s`.
* `BranchProc.MeasureTheory.ae_all_finiteOnFamily_of_dominated` gives one common
  probability-one event for all `s ∈ 𝒜` when `𝒜` is countable.
-/

open _root_.MeasureTheory _root_.Filter
open scoped _root_.ENNReal

namespace MeasureTheory
open _root_.MeasureTheory

/-- If every member of a family is dominated by `C s * W`, and `W` is
integrable, then the measure is a.e. finite on the family. -/
theorem ae_finiteOnFamily_of_dominated
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω}
    {ν : Ω → Measure E} {𝒜 : Set (Set E)}
    {W : Ω → ℝ≥0∞} {C : Set E → ℝ≥0∞}
    (hWm : AEMeasurable W P)
    (hC : ∀ s ∈ 𝒜, C s ≠ ∞)
    (hdom : ∀ᵐ ω ∂P, ∀ s ∈ 𝒜, ν ω s ≤ C s * W ω)
    (hW : ∫⁻ ω, W ω ∂P < ∞) :
    ∀ s ∈ 𝒜, ∀ᵐ ω ∂P, ν ω s ≠ ∞ := by
  have hWtop : ∀ᵐ ω ∂P, W ω < ∞ := ae_lt_top' hWm hW.ne
  intro s hs
  filter_upwards [hdom, hWtop] with ω hd hlt
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (hC s hs) hlt.ne) (hd s hs)

/-- For a countable family the a.e. statements can be taken simultaneously.
This is the form needed to build one good event on which the whole comparison
holds. -/
theorem ae_all_finiteOnFamily_of_dominated
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω}
    {ν : Ω → Measure E} {𝒜 : Set (Set E)} (h𝒜 : 𝒜.Countable)
    {W : Ω → ℝ≥0∞} {C : Set E → ℝ≥0∞}
    (hWm : AEMeasurable W P)
    (hC : ∀ s ∈ 𝒜, C s ≠ ∞)
    (hdom : ∀ᵐ ω ∂P, ∀ s ∈ 𝒜, ν ω s ≤ C s * W ω)
    (hW : ∫⁻ ω, W ω ∂P < ∞) :
    ∀ᵐ ω ∂P, ∀ s ∈ 𝒜, ν ω s ≠ ∞ := by
  have h𝒜' := h𝒜.to_subtype
  have key : ∀ᵐ ω ∂P, ∀ s : {s : Set E // s ∈ 𝒜}, ν ω s.1 ≠ ∞ :=
    ae_all_iff.mpr fun s =>
      ae_finiteOnFamily_of_dominated hWm hC hdom hW s.1 s.2
  filter_upwards [key] with ω hω
  intro s hs
  exact hω ⟨s, hs⟩

end MeasureTheory
