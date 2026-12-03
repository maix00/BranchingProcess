/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Sequence.Maximal.Ottaviani
public import BranchProc.Probability.Process.IndepIncrements.FiniteObservations.DisjointPaths

namespace BranchProc

/-!
# Ottaviani bounds on finite observation sets

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_finiteMaximum_mul_le`:
  for any finite `s ⊆ [l,r]`, if all terminal remainders satisfy
  `q ≤ P(‖X(r)−X(t)‖≤b)` for `t∈s`, then
  `q P(∃t∈s, a+b<‖X(t)−X(l)‖) ≤ P(a<‖X(r)−X(l)‖)`.
  Coordinates need only be almost everywhere measurable. No moments,
  stationarity, regularity of paths or zero starting value are assumed.

The state space is a normed additive commutative group with measurable
subtraction and measurable open sets; no vector-space, completeness or
state-space separability assumption is required.

The proof derives past/remainder independence from the existing adjacent-path
API and invokes the general finite-family Ottaviani inequality. It does not
assume a strong Markov property or a continuous-time stopping theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.MeasureTheory _root_.Set
open scoped _root_.ENNReal

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- A finite set of observations of a normed-group-valued process with independent increments
satisfies Ottaviani's inequality relative to any deterministic anchor. -/
theorem measure_finiteMaximum_mul_le
    {Time Ω E : Type*} [LinearOrder Time] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSub₂ E]
    {P : Measure Ω} {X : Time → Ω → E} (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (l r : Time) (s : Finset Time) (hs : ∀ t ∈ s, l ≤ t ∧ t ≤ r)
    {a b : ℝ} {q : ℝ≥0∞}
    (hgood : ∀ t ∈ s, q ≤ P {ω | ‖X r ω - X t ω‖ ≤ b}) :
    q * P {ω | ∃ t ∈ s, a + b < ‖X t ω - X l ω‖} ≤
      P {ω | a < ‖X r ω - X l ω‖} := by
  classical
  let Y (t : s) (ω : Ω) := X t ω - X l ω
  let Z (ω : Ω) := X r ω - X l ω
  have hdiff (t : s) (ω : Ω) : Z ω - Y t ω = X r ω - X t ω := by
    dsimp [Y, Z]
    abel
  have hindep (t : s) :
      (fun ω (j : Iic t) => Y j ω) ⟂ᵢ[P] (fun ω => Z ω - Y t ω) := by
    have hpaths := BranchProc.ProbabilityTheory.HasIndepIncrements.indepFun_adjacentPaths_finiteDimensional (hX := h) hmeas l t r
      (fun j : Iic t => j.val.val) (fun _ : Unit => r)
      (fun j => ⟨(hs _ j.val.property).1, j.property⟩)
      (fun _ => ⟨(hs _ t.property).2, le_rfl⟩)
    have hcoord := hpaths.comp measurable_id (measurable_pi_apply ())
    simpa only [Y, hdiff, Function.comp_def, id_eq] using hcoord
  have hmax := measure_finiteMaximum_mul_le_of_indep_past (Y := Y) (Z := Z)
    (fun t : s => (hmeas _).sub (hmeas l)) ((hmeas r).sub (hmeas l)) hindep
    (a := a) (b := b) (q := q)
    (fun t => by simpa only [hdiff] using hgood t t.property)
  simpa only [Y, Z, Pi.sub_apply, Subtype.exists, exists_prop] using hmax

end ProbabilityTheory.HasIndepIncrements

end
