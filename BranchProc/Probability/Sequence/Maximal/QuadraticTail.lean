/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.MeasureTheory.Measure.Tails.Quadratic
public import BranchProc.Probability.Sequence.Maximal.RareEvents

namespace BranchProc

/-!
# Vanishing exceptional marks on a diffusive horizon

## Public declarations

In `ProbabilityTheory`:

* `measureReal_exists_lt_le_of_hasLaw` gives
  `P(∃ j < m, c < Bⱼ) ≤ m ν((c,∞))` for observations with common law `ν`.
* `tendsto_measureReal_exists_lt_of_vanishingQuadraticTail` proves
  `P(∃ j < mₙ, α Lₙ < Bⱼ) → 0` if `Lₙ → ∞`, `mₙ ≤ C Lₙ²`
  eventually, `α > 0` and `x² ν((x,∞)) → 0`.
* `eventually_measureReal_inter_marks_ge` gives, uniformly over all events
  `A` with `P(A) ≥ p > 0`, the bound
  `P(A ∩ {Bⱼ ≤ α Lₙ, j < mₙ}) ≥ p/2` eventually.

The observations need not be independent, and `A` can depend on every mark.
This is the zero-tail-constant block step of B. Mallein, *Necessary and
sufficient conditions for the convergence of the consistent maximal displacement
of the branching random walk*, Theorem 2.3 and proof of Lemma 2.4,
arXiv:1510.00602v2. Only the union bound and the vanishing quadratic tail are
used. It applies to a diffusion block of length `O(L²)`; it does not replace
the concatenation argument on a full horizon of order `L³`.
-/

@[expose] public section
namespace ProbabilityTheory
open _root_.ProbabilityTheory
open _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Filter
open scoped _root_.Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℕ → Ω → ℝ} {ν : Measure ℝ}

theorem measureReal_exists_lt_le_of_hasLaw (hB : ∀ j, HasLaw (B j) ν P)
    (m : ℕ) (c : ℝ) :
    P.real {ω | ∃ j < m, c < B j ω} ≤ (m : ℝ) * ν.real (Set.Ioi c) := by
  simpa only [Finset.mem_range, Set.mem_Ioi, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] using
    measureReal_exists_mem_finset_le_of_hasLaw (Finset.range m) (fun j _ => hB j)
      (fun _ => Set.Ioi c) (fun _ _ => measurableSet_Ioi)

theorem tendsto_measureReal_exists_lt_of_vanishingQuadraticTail
    (hB : ∀ j, HasLaw (B j) ν P) (htail : HasVanishingQuadraticTail ν id)
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    {length : ℕ → ℕ} {C α : ℝ} (hα : 0 < α)
    (hlength : ∀ᶠ n in atTop, (length n : ℝ) ≤ C * scale n ^ 2) :
    Tendsto (fun n => P.real {ω | ∃ j < length n, α * scale n < B j ω})
      atTop (𝓝 0) := by
  have ht := htail.tendsto_nat_mul_tail hscale hα hlength
  apply squeeze_zero (fun _ => measureReal_nonneg) _ ht
  intro n
  exact measureReal_exists_lt_le_of_hasLaw hB _ _

variable [IsFiniteMeasure P]

/-- A positive unmarked block probability survives the mark restriction,
uniformly over the event, including events correlated with the marks. -/
theorem eventually_measureReal_inter_marks_ge
    (hB : ∀ j, HasLaw (B j) ν P) (htail : HasVanishingQuadraticTail ν id)
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    {length : ℕ → ℕ} {C α p : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hlength : ∀ᶠ n in atTop, (length n : ℝ) ≤ C * scale n ^ 2) :
    ∀ᶠ n in atTop, ∀ A : Set Ω, p ≤ P.real A →
      p / 2 ≤ P.real (A ∩ {ω | ∀ j < length n, B j ω ≤ α * scale n}) := by
  have ht := htail.tendsto_nat_mul_tail hscale hα hlength
  filter_upwards [ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < p / 2))] with n hn
  intro A hA
  change (length n : ℝ) * ν.real (Set.Ioi (α * scale n)) < p / 2 at hn
  have h := measureReal_sub_sum_le_inter_all_of_hasLaw (Finset.range (length n))
    (fun j _ => hB j) (fun _ => Set.Ioi (α * scale n)) (fun _ _ => measurableSet_Ioi) A
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.mem_range, Set.mem_Ioi, not_lt] at h
  linarith

end ProbabilityTheory
