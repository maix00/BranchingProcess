/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

namespace BranchProc

/-!
# Null sections of independent random variables

## Public declarations

- `BranchProc.ProbabilityTheory.IndepFun.measure_preimage_eq_zero_of_null_sections`:
  for a finite measure $P$ and measurable independent $X,Y$, if $E$ is
  measurable and every section $\{b:(a,b)\in E\}$ has zero $Y$-law, then
  $P((X,Y)\in E)=0$.

- `BranchProc.ProbabilityTheory.IndepFun.measure_eq_zero_of_null_sections`:
  under the same finite-measure and measurability assumptions, if $F$ is
  jointly measurable and $P(F(a,Y)=0)=0$ for every $a$, then
  $P(F(X,Y)=0)=0$.

- `BranchProc.ProbabilityTheory.IndepFun.measure_eq_zero_of_right_atomless`:
  for a finite measure $P$ and measurable independent real-valued $X,Y$, if
  $P(Y=y)=0$ for every $y\in\mathbb R$, then $P(X=Y)=0$.

The proof identifies the joint law with a product measure and applies
Fubini's theorem to the zero-mass sections. It is a reusable conditional
atomlessness step for Brownian first-passage times. The equality corollary
supplies the diagonal-null step in Lemma 2.3 of Erwin Bolthausen, *On a
Functional Central Limit Theorem for Random Walks Conditioned to Stay
Positive*, Ann. Probab. 4(3) (1976), 480--485,
DOI 10.1214/aop/1176996098.
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory

/-- A measurable event with null sections for the second marginal has
zero probability under the joint law of independent variables. -/
theorem IndepFun.measure_preimage_eq_zero_of_null_sections
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → A} {Y : Ω → B} (hXY : X ⟂ᵢ[P] Y)
    (hX : Measurable X) (hY : Measurable Y)
    {E : Set (A × B)} (hE : MeasurableSet E)
    (hnull : ∀ a : A, (P.map Y) {b : B | (a, b) ∈ E} = 0) :
    P {ω | (X ω, Y ω) ∈ E} = 0 := by
  have hprod : (P.map X).prod (P.map Y) E = 0 := by
    apply (Measure.measure_prod_null hE).2
    filter_upwards [] with a
    exact hnull a
  calc
    P {ω | (X ω, Y ω) ∈ E} =
        P.map (fun ω => (X ω, Y ω)) E := by
      rw [Measure.map_apply (hX.prodMk hY) hE]
      rfl
    _ = (P.map X).prod (P.map Y) E := by
      rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    _ = 0 := hprod

/-- An independent random parameter may be substituted into a family
of null events when the family is jointly measurable. -/
theorem IndepFun.measure_eq_zero_of_null_sections
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → A} {Y : Ω → B} (hXY : X ⟂ᵢ[P] Y)
    (hX : Measurable X) (hY : Measurable Y)
    (F : A → B → ℝ)
    (hF : Measurable (fun p : A × B => F p.1 p.2))
    (hnull : ∀ a : A, (P.map Y) {b : B | F a b = 0} = 0) :
    P {ω | F (X ω) (Y ω) = 0} = 0 := by
  let E : Set (A × B) := {p | F p.1 p.2 = 0}
  have hE : MeasurableSet E := hF (measurableSet_singleton 0)
  change P {ω | (X ω, Y ω) ∈ E} = 0
  exact BranchProc.ProbabilityTheory.IndepFun.measure_preimage_eq_zero_of_null_sections (hXY := hXY) hX hY hE hnull

/-- Independent real-valued variables coincide with probability zero
when the second marginal assigns zero mass to every singleton. This is the
diagonal-null step in Lemma 2.3 of Erwin Bolthausen, *On a Functional Central
Limit Theorem for Random Walks Conditioned to Stay Positive*, Ann. Probab.
4(3) (1976), 480--485, DOI 10.1214/aop/1176996098. -/
theorem IndepFun.measure_eq_zero_of_right_atomless
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y)
    (hX : Measurable X) (hY : Measurable Y)
    (hnull : ∀ y : ℝ, (P.map Y) {y} = 0) :
    P {ω | X ω = Y ω} = 0 := by
  let diagonal : Set (ℝ × ℝ) := {z | z.1 = z.2}
  have hdiag : MeasurableSet diagonal :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hsections : ∀ x : ℝ,
      (P.map Y) {y | (x, y) ∈ diagonal} = 0 := by
    intro x
    have hsection : {y : ℝ | (x, y) ∈ diagonal} = {x} := by
      ext y
      simp [diagonal, eq_comm]
    rw [hsection]
    exact hnull x
  have hzero := BranchProc.ProbabilityTheory.IndepFun.measure_preimage_eq_zero_of_null_sections (hXY := hXY)
    hX hY hdiag hsections
  simpa [diagonal] using hzero

end ProbabilityTheory

end
