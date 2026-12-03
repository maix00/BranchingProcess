/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Probability.Kernel.Composition.Comp

namespace BranchProc

/-!
# Lower bounds for kernel compositions through measurable sets

## Public declarations

- `BranchProc.ProbabilityTheory.Kernel.mul_apply_le_comp_apply_of_mem`:
  a uniform lower bound for a second transition multiplies the first
  transition's mass of its entrance set. All three state spaces may differ.
- `BranchProc.ProbabilityTheory.Kernel.prod_le_list_prod_apply_of_mem`:
  uniform bounds between a finite chain of measurable sets multiply.
  Native `List.prod` is applied to the reversed chronological list because
  kernel multiplication composes the right factor first.

Neither theorem requires probability normalization, s-finiteness, positive
coefficients or a nonempty state space. The intermediate and terminal sets
are measurable, as required by native kernel composition. The finite product
is the conditional transition estimate used for the deterministic partition
in Mallein arXiv:1503.03762v2, Lemma 2.6, pp.6–7; this module contains no
random-walk or source-specific process construction.
-/

@[expose] public section
namespace ProbabilityTheory.Kernel
open _root_.ProbabilityTheory _root_.MeasureTheory
open scoped _root_.ENNReal

/-- Multiply an entrance probability by a uniform subsequent transition bound. -/
theorem mul_apply_le_comp_apply_of_mem
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (K : Kernel A B) (L : Kernel B C) (start : A)
    (entrance : Set B) (target : Set C)
    (he : MeasurableSet entrance) (ht : MeasurableSet target)
    (c : ℝ≥0∞) (hc : ∀ x ∈ entrance, c ≤ L x target) :
    c * K start entrance ≤ (L ∘ₖ K) start target := by
  rw [Kernel.comp_apply' _ _ _ ht, ← setLIntegral_const, ← lintegral_indicator he]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ entrance
  · simpa [hx] using hc x hx
  · simp [hx]

/-- Uniform transitions through finitely many measurable sets have a product
lower bound, using native list composition in chronological order. -/
theorem prod_le_list_prod_apply_of_mem
    {S : Type*} [MeasurableSpace S]
    (K : ℕ → Kernel S S) (core : ℕ → Set S) (c : ℕ → ℝ≥0∞) (m : ℕ)
    (hcore : ∀ j ≤ m, MeasurableSet (core j))
    (hc : ∀ j < m, ∀ x ∈ core j, c j ≤ K j x (core (j + 1))) :
    ∀ x ∈ core 0, (∏ j ∈ Finset.range m, c j) ≤
      ((List.range m).reverse.map K).prod x (core m) := by
  induction m with
  | zero =>
    intro x hx
    simp only [List.range_zero, List.reverse_nil, List.map_nil, List.prod_nil,
      Finset.prod_range_zero]
    change (1 : ℝ≥0∞) ≤ Kernel.id x (core 0)
    rw [Kernel.id_apply, Measure.dirac_apply' _ (hcore 0 le_rfl)]
    simp [hx]
  | succ m ih =>
    intro x hx
    have hprev := ih (fun j hj => hcore j (by omega))
      (fun j hj => hc j (by omega)) x hx
    have htail := mul_apply_le_comp_apply_of_mem
      ((List.range m).reverse.map K).prod (K m) x (core m) (core (m + 1))
      (hcore m (by omega)) (hcore (m + 1) le_rfl) (c m) (hc m (by omega))
    have hprod : ((List.range (m + 1)).reverse.map K).prod =
        K m ∘ₖ ((List.range m).reverse.map K).prod := by
      simp [List.range_succ, List.reverse_append]
      rfl
    rw [Finset.prod_range_succ, hprod]
    calc
      _ = c m * ∏ j ∈ Finset.range m, c j := mul_comm _ _
      _ ≤ c m * ((List.range m).reverse.map K).prod x (core m) :=
        mul_le_mul' le_rfl hprev
      _ ≤ _ := htail

end ProbabilityTheory.Kernel
end
