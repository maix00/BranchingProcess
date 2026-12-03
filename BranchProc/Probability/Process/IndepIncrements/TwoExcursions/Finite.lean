/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Sequence.Maximal.TwoExcursions
public import BranchProc.Probability.Process.IndepIncrements.FiniteObservations.DisjointPaths

namespace BranchProc

/-!
# Two excursions on finite observation sets

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_finiteTwoExcursions_le_mul`:
  on any finite `s ⊆ [l,r]`, a bound `p` on the maximum displacement from `l`
  and a bound `q` on each future maximum from `t∈s` imply a bound `p*q` on
  two ordered increments both strictly larger than `2a`.

The process takes values in a normed additive commutative group with
measurable subtraction and open sets. Only independent increments and
almost-everywhere measurable coordinates are used. The proof instantiates
`measure_twoExcursions_le_mul_of_indep_paths`, deriving past/future path
independence at deterministic observation times. No random-time increment
identity, stationarity, moment or path regularity is assumed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.MeasureTheory _root_.Set
open scoped _root_.ENNReal

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- Two ordered large increments in an arbitrary finite observation set have
probability bounded by the product of initial and future maximum bounds. -/
theorem measure_finiteTwoExcursions_le_mul
    {Time Ω E : Type*} [LinearOrder Time] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSub₂ E] {P : Measure Ω} {X : Time → Ω → E}
    (h : HasIndepIncrements X P) (hmeas : ∀ t, AEMeasurable (X t) P)
    (l r : Time) (s : Finset Time) (hs : ∀ t ∈ s, l ≤ t ∧ t ≤ r)
    {a : ℝ} {p q : ℝ≥0∞}
    (hfirst : P {ω | ∃ t ∈ s, a < ‖X t ω - X l ω‖} ≤ p)
    (hfuture : ∀ t ∈ s,
      P {ω | ∃ u ∈ s, t ≤ u ∧ a < ‖X u ω - X t ω‖} ≤ q) :
    P {ω | ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, ∃ v ∈ s,
      i ≤ j ∧ j ≤ k ∧ k ≤ v ∧
      2 * a < ‖X j ω - X i ω‖ ∧ 2 * a < ‖X v ω - X k ω‖} ≤ p * q := by
  classical
  let Y (t : s) (ω : Ω) := X t ω - X l ω
  have hdiff (t u : s) (ω : Ω) : Y u ω - Y t ω = X u ω - X t ω := by
    dsimp [Y]
    abel
  have hindep (t : s) : (fun ω (j : Iic t) => Y j ω) ⟂ᵢ[P]
      (fun ω (j : Ici t) => Y j ω - Y t ω) := by
    have hpaths := BranchProc.ProbabilityTheory.HasIndepIncrements.indepFun_adjacentPaths_finiteDimensional (hX := h) hmeas l t r
      (fun j : Iic t => j.val.val) (fun j : Ici t => j.val.val)
      (fun j => ⟨(hs _ j.val.property).1, j.property⟩)
      (fun j => ⟨j.property, (hs _ j.val.property).2⟩)
    simpa only [Y, hdiff] using hpaths
  have hb := measure_twoExcursions_le_mul_of_indep_paths
    (Y := Y) (fun t => (hmeas t).sub (hmeas l)) hindep
    (a := a) (p := p) (q := q)
    (by simpa only [Y, Subtype.exists, exists_prop] using hfirst)
    (fun t => (measure_mono (by
      rintro ω ⟨u, htu, hb⟩
      exact ⟨u, u.property, htu, by simpa only [hdiff] using hb⟩)).trans
        (hfuture t t.property))
  simpa only [hdiff, Subtype.exists, exists_prop, Subtype.mk_le_mk, Subtype.coe_le_coe] using hb

end ProbabilityTheory.HasIndepIncrements

end
