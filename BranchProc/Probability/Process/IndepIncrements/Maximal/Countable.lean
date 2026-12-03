/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.IndepIncrements.Maximal.Finite
public import Mathlib.MeasureTheory.Measure.Continuity

namespace BranchProc

/-!
# Ottaviani bounds on countable observation sets

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_countableMaximum_mul_le`:
  for countable `s ⊆ [l,r]`, the finite-observation Ottaviani bound extends to
  `q P(∃t∈s, a+b<‖X(t)−X(l)‖) ≤ P(a<‖X(r)−X(l)‖)`.
  The assumptions are independent increments, almost-everywhere measurable
  coordinates, and `q ≤ P(‖X(r)−X(t)‖≤b)` for every `t∈s`.

The state space is a normed additive commutative group with measurable
subtraction and measurable open sets; no vector-space, completeness or
state-space separability assumption is required.

The proof uses Mathlib's directed continuity from below over finite subsets.
No stopping-time or sample-path regularity assumption is used.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.MeasureTheory _root_.Set
open scoped _root_.ENNReal

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- The moment-free finite maximum bound extends to any countable set of
observation times by directed continuity from below. -/
theorem measure_countableMaximum_mul_le
    {Time Ω E : Type*} [LinearOrder Time] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSub₂ E]
    {P : Measure Ω} {X : Time → Ω → E} (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (l r : Time) (s : Set Time) (hcountable : s.Countable)
    (hs : ∀ t ∈ s, l ≤ t ∧ t ≤ r)
    {a b : ℝ} {q : ℝ≥0∞}
    (hgood : ∀ t ∈ s, q ≤ P {ω | ‖X r ω - X t ω‖ ≤ b}) :
    q * P {ω | ∃ t ∈ s, a + b < ‖X t ω - X l ω‖} ≤
      P {ω | a < ‖X r ω - X l ω‖} := by
  classical
  let : Countable s := hcountable.to_subtype
  let A (f : Finset s) : Set Ω :=
    {ω | ∃ t ∈ f, a + b < ‖X t ω - X l ω‖}
  have hmono : Monotone A := by
    intro f g hfg ω hω
    obtain ⟨t, ht, hval⟩ := hω
    exact ⟨t, hfg ht, hval⟩
  have hunion : (⋃ f, A f) = {ω | ∃ t ∈ s, a + b < ‖X t ω - X l ω‖} := by
    ext ω
    constructor
    · intro hω
      obtain ⟨f, t, ht, hv⟩ := mem_iUnion.1 hω
      exact ⟨t, t.property, hv⟩
    · rintro ⟨t, ht, hv⟩
      exact mem_iUnion.2 ⟨{⟨t, ht⟩}, ⟨t, ht⟩, by simp, hv⟩
  rw [← hunion, hmono.directed_le.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro f
  have hfinite := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_finiteMaximum_mul_le (h := h) hmeas l r (f.image Subtype.val)
    (by intro t ht; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht; exact hs v v.property)
    (a := a) (b := b) (q := q)
    (by intro t ht; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
        exact hgood v v.property)
  simpa only [A, Finset.mem_image, exists_exists_and_eq_and] using hfinite

end ProbabilityTheory.HasIndepIncrements

end
