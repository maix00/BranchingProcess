/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.IndepIncrements.TwoExcursions.Finite
public import Mathlib.MeasureTheory.Measure.Continuity

namespace BranchProc

/-!
# Two excursions on countable observation sets

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_countableTwoExcursions_le_mul`:
  for countable `s ⊆ [l,r]`, a bound `p` on the initial maximum and `q` on
  every deterministic future maximum imply
  `P(∃ i≤j≤k≤v in s, 2a<‖Xj−Xi‖ ∧ 2a<‖Xv−Xk‖) ≤ p*q`.

Only independent increments and almost-everywhere measurable coordinates in a
normed additive commutative group with measurable subtraction and open sets are
required. The extension uses directed continuity over finite observation sets;
no stopping-time or sample-path assumption is introduced.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.MeasureTheory _root_.Set
open scoped _root_.ENNReal

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- Directed continuity extends the finite two-excursion product inequality
without any uniform grid or identical-distribution assumption. -/
theorem measure_countableTwoExcursions_le_mul
    {Time Ω E : Type*} [LinearOrder Time] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSub₂ E] {P : Measure Ω} {X : Time → Ω → E}
    (h : HasIndepIncrements X P) (hmeas : ∀ t, AEMeasurable (X t) P)
    (l r : Time) (s : Set Time) (hcountable : s.Countable)
    (hs : ∀ t ∈ s, l ≤ t ∧ t ≤ r)
    {a : ℝ} {p q : ℝ≥0∞}
    (hfirst : P {ω | ∃ t ∈ s, a < ‖X t ω - X l ω‖} ≤ p)
    (hfuture : ∀ t ∈ s,
      P {ω | ∃ u ∈ s, t ≤ u ∧ a < ‖X u ω - X t ω‖} ≤ q) :
    P {ω | ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, ∃ v ∈ s,
      i ≤ j ∧ j ≤ k ∧ k ≤ v ∧
      2 * a < ‖X j ω - X i ω‖ ∧ 2 * a < ‖X v ω - X k ω‖} ≤ p * q := by
  classical
  let : Countable s := hcountable.to_subtype
  let A (f : Finset s) : Set Ω :=
    {ω | ∃ i ∈ f, ∃ j ∈ f, ∃ k ∈ f, ∃ v ∈ f,
      i ≤ j ∧ j ≤ k ∧ k ≤ v ∧
      2 * a < ‖X j ω - X i ω‖ ∧ 2 * a < ‖X v ω - X k ω‖}
  have hmono : Monotone A := by
    intro f g hfg ω hω
    obtain ⟨i, hi, j, hj, k, hk, v, hv, hrest⟩ := hω
    exact ⟨i, hfg hi, j, hfg hj, k, hfg hk, v, hfg hv, hrest⟩
  have hunion : (⋃ f, A f) = {ω | ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, ∃ v ∈ s,
      i ≤ j ∧ j ≤ k ∧ k ≤ v ∧
      2 * a < ‖X j ω - X i ω‖ ∧ 2 * a < ‖X v ω - X k ω‖} := by
    ext ω
    constructor
    · intro hω
      obtain ⟨f, i, hi, j, hj, k, hk, v, hv, hrest⟩ := mem_iUnion.1 hω
      exact ⟨i, i.property, j, j.property, k, k.property, v, v.property, hrest⟩
    · rintro ⟨i, hi, j, hj, k, hk, v, hv, hrest⟩
      let i' : s := ⟨i, hi⟩
      let j' : s := ⟨j, hj⟩
      let k' : s := ⟨k, hk⟩
      let v' : s := ⟨v, hv⟩
      exact mem_iUnion.2 ⟨{i', j', k', v'}, i', by simp, j', by simp,
        k', by simp, v', by simp, hrest⟩
  rw [← hunion, hmono.directed_le.measure_iUnion]
  apply iSup_le
  intro f
  have hmem {t : Time} (ht : t ∈ f.image Subtype.val) : t ∈ s := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 ht
    exact v.property
  have hfinite := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_finiteTwoExcursions_le_mul (h := h) hmeas l r (f.image Subtype.val)
    (fun t ht => hs t (hmem ht)) (a := a) (p := p) (q := q)
    ((measure_mono (by
      rintro ω ⟨t, ht, hb⟩
      exact ⟨t, hmem ht, hb⟩)).trans hfirst)
    (fun t ht => (measure_mono (by
      rintro ω ⟨u, hu, htu, hb⟩
      exact ⟨u, hmem hu, htu, hb⟩)).trans (hfuture t (hmem ht)))
  simpa only [A, Finset.mem_image, exists_exists_and_eq_and, Subtype.coe_le_coe] using hfinite

end ProbabilityTheory.HasIndepIncrements

end
