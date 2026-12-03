/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.IndepIncrements.Maximal.RightContinuous

namespace BranchProc

/-!
# Short continuous maxima from uniform increment bounds

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalMaximum_le_of_incrementBound`:
  the fixed-window form, on a normed additive commutative group:
  an increment tail bound `p≤1/2` at half the threshold gives a maximum bound `2p`.

- `BranchProc.ProbabilityTheory.HasIndepIncrements.eventually_shortMaximum_bound_of_incrementBound`:
  for a real independent-increment process with a.e. right-continuous paths and a.e.
  measurable coordinates, a uniform increment bound `Cδ` at threshold `εBₙ/2`,
  with `Cδ≤1/4` and eventual `Bₙ>0`, implies a uniform continuous maximum bound
  `2Cδ` at threshold `εBₙ` on deterministic durations at most `δn`.

No zero initial state, stationarity, attraction or moment hypothesis is needed.
The good-remainder probabilities are derived before invoking the existing
moment-free Ottaviani inequality; R. M. Dudley, *Uniform Central Limit Theorems*
(1999), §1.3, 1.3.15, p. 17, DOI:10.1017/CBO9780511665622.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.Filter _root_.MeasureTheory _root_.Set
open scoped _root_.NNReal _root_.ENNReal _root_.Topology

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- A uniform small-increment probability bound controls the continuous
maximum on every interval no longer than `T`. -/
theorem measure_intervalMaximum_le_of_incrementBound
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → E}
    (h : HasIndepIncrements X P) (hmeas : ∀ t, AEMeasurable (X t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    {T : ℝ≥0} {a : ℝ} {p : ℝ≥0∞} (hp : p ≤ 1 / 2)
    (hinc : ∀ s d : ℝ≥0, d ≤ T → P {ω | a / 2 < ‖X (s + d) ω - X s ω‖} ≤ p)
    (s d : ℝ≥0) (hd : d ≤ T) :
    P {ω | ∃ t ∈ Icc s (s + d), a < ‖X t ω - X s ω‖} ≤ 2 * p := by
  have hgood (t : ℝ≥0) (ht : t ∈ Icc s (s + d)) :
      (1 / 2 : ℝ≥0∞) ≤ P {ω | ‖X (s + d) ω - X t ω‖ ≤ a / 2} := by
    let good : Set Ω := {ω | ‖X (s + d) ω - X t ω‖ ≤ a / 2}
    have hm : NullMeasurableSet good P :=
      ((hmeas _).sub (hmeas _) |>.norm).nullMeasurableSet_preimage
        measurableSet_Iic
    have hrem : s + d - t ≤ d := tsub_le_iff_right.mpr (by
      simpa [add_comm, add_left_comm, add_assoc] using add_le_add ht.1 (le_refl d))
    have htime : t + (s + d - t) = s + d := add_tsub_cancel_of_le ht.2
    have hbad : P goodᶜ ≤ p := by
      simpa only [good, Set.compl_ofPred, not_le, htime] using hinc t (s + d - t) (hrem.trans hd)
    have heq : P good = 1 - P goodᶜ := by
      simpa only [compl_compl] using prob_compl_eq_one_sub₀ hm.compl
    calc
      (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 := by norm_num
      _ ≤ 1 - P goodᶜ := tsub_le_tsub_left (hbad.trans hp) 1
      _ = P good := heq.symm
  have hmax := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalMaximum_mul_le (h := h) hmeas
    hright s d (a := a / 2) (b := a / 2)
    (q := (1 / 2 : ℝ≥0∞)) hgood
  rw [add_halves] at hmax
  have hdoub := mul_le_mul_of_nonneg_left hmax (bot_le : 0 ≤ (2 : ℝ≥0∞))
  have htwo : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rw [← mul_assoc, htwo, one_mul] at hdoub
  exact hdoub.trans (mul_le_mul_of_nonneg_left (hinc s d hd) bot_le)

/-- A uniform small-increment bound supplies good terminal remainders for
Ottaviani's inequality and therefore bounds the entire continuous maximum. -/
theorem eventually_shortMaximum_bound_of_incrementBound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    {normalization : ℕ → ℝ} (hscalePos : ∀ᶠ n : ℕ in atTop, 0 < normalization n)
    {ε δ C : ℝ} (hquarter : C * δ ≤ 1 / 4)
    (hinc : ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0, (d : ℝ) ≤ δ * n →
      P {ω | ε / 2 ≤ ‖(normalization n)⁻¹ * (X (s + d) ω - X s ω)‖} ≤
        ENNReal.ofReal (C * δ)) :
    ∀ᶠ n : ℕ in atTop, ∀ s d : ℝ≥0, (d : ℝ) ≤ δ * n →
      P {ω | ∃ t ∈ Icc s (s + d), ε * normalization n < ‖X t ω - X s ω‖} ≤
        ENNReal.ofReal ((2 * C) * δ) := by
  let ζ : ℝ := C * δ
  have hζquarter : ζ ≤ 1 / 4 := hquarter
  have hζhalf : ENNReal.ofReal ζ ≤ (1 / 2 : ℝ≥0∞) := by
    calc
      ENNReal.ofReal ζ ≤ ENNReal.ofReal (1 / 4) :=
        ENNReal.ofReal_le_ofReal hζquarter
      _ ≤ 1 / 2 := by
        have hh : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal ((1 : ℝ) / 2) := by
          simp
        rw [hh]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  filter_upwards [hinc, hscalePos] with n hi hB
  have htail (s d : ℝ≥0) (hd : (d : ℝ) ≤ δ * n) :
      P {ω | ε * normalization n / 2 < ‖X (s + d) ω - X s ω‖} ≤
        ENNReal.ofReal ζ := by
    apply (measure_mono ?_).trans (hi s d hd)
    intro ω hω
    have hω' : ε / 2 * normalization n ≤ ‖X (s + d) ω - X s ω‖ := by
      change ε * normalization n / 2 < ‖X (s + d) ω - X s ω‖ at hω
      nlinarith
    change ε / 2 ≤ ‖(normalization n)⁻¹ * (X (s + d) ω - X s ω)‖
    simpa only [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hB,
      div_eq_mul_inv, mul_comm] using (le_div_iff₀ hB).mpr hω'
  intro s d hd
  have hb := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalMaximum_le_of_incrementBound (h := h) hmeas hright hζhalf
    (T := d) (a := ε * normalization n)
    (fun t d' hd' => htail t d'
      ((show (d' : ℝ) ≤ d from by exact_mod_cast hd').trans hd)) s d le_rfl
  refine hb.trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  dsimp [ζ]
  ring

end ProbabilityTheory.HasIndepIncrements

end
