/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.IndepIncrements.TwoExcursions.Windows
import Mathlib.Algebra.Order.Floor.Ring

namespace BranchProc

/-!
# Uniform deterministic windows and both endpoint controls

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_doubleExcursionFailure_le_of_shortMaximum`:
  the interior error `P(¬HasDoubleExcursionBound f (1/m) (2a)) ≤ (m+1)b²`
  assumes only a.e. right-continuous paths; left limits are not an input.

- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_partitionFailure_le_of_shortMaximum`:
  if every deterministic interval of duration at most `2/m` has maximum
  excursion probability at most `b` at threshold `a>0`, then
  `P(no partition with gap > 1/(32m) and oscillation < 12a) ≤ (m+1)b²+2b`.

There are `m+1` overlapping windows `[j/m,min((j+2)/m,1)]`. The endpoint
windows are `[0,1/m]` and `[1−1/m,1]`; their errors are estimated separately.
The proof uses the existing finite-window two-excursion assembly and
Billingsley converse, *Convergence of Probability Measures*, Wiley, 1968,
Chapter 3, §14, Theorem 14.4, p. 119, https://ru.djvu.online/file/vaaIHv9IWlVeK.
No stationarity, moments, strong Markov property or tightness is assumed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.MeasureTheory _root_.Set
open scoped _root_.ENNReal

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

private noncomputable def windowLeft (m : ℕ) (hm : 0 < m) (j : Fin (m + 1)) : unitInterval :=
  ⟨(j : ℝ) / m, div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity)).2 (by exact_mod_cast j.is_le)⟩

private noncomputable def windowRight (m : ℕ) (hm : 0 < m) (j : Fin (m + 1)) : unitInterval :=
  ⟨min (((j : ℝ) + 2) / m) 1,
    le_min (by positivity) (by norm_num), min_le_right _ _⟩

private lemma uniformWindowCover (m : ℕ) (hm : 0 < m) :
    (∀ j, windowLeft m hm j ≤ windowRight m hm j) ∧
    (∀ s u : unitInterval, s ≤ u → dist s u < 1 / (m : ℝ) →
      ∃ j, windowLeft m hm j ≤ s ∧ u ≤ windowRight m hm j) ∧
    (∀ w (t : unitInterval), t ∈ Icc (windowLeft m hm w) (windowRight m hm w) →
      (windowRight m hm w : ℝ) - t ≤ 2 / m) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have horder (j : Fin (m + 1)) : windowLeft m hm j ≤ windowRight m hm j := by
    change (j : ℝ) / m ≤ min (((j : ℝ) + 2) / m) 1
    exact le_min (by gcongr; norm_num) (windowLeft m hm j).property.2
  have hcover (s u : unitInterval) (hsu : s ≤ u) (hspan : dist s u < 1 / (m : ℝ)) :
      ∃ j : Fin (m + 1), windowLeft m hm j ≤ s ∧ u ≤ windowRight m hm j := by
    let k : ℕ := ⌊(m : ℝ) * (s : ℝ)⌋₊
    have hlow : (k : ℝ) ≤ (m : ℝ) * (s : ℝ) := Nat.floor_le (mul_nonneg hmR.le s.property.1)
    have hupp : (m : ℝ) * (s : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk : k ≤ m := by
      exact_mod_cast hlow.trans (mul_le_of_le_one_right hmR.le s.property.2)
    let j : Fin (m + 1) := ⟨k, by omega⟩
    refine ⟨j, ?_, ?_⟩
    · change (k : ℝ) / m ≤ s
      exact (div_le_iff₀ hmR).2 (by nlinarith)
    · change (u : ℝ) ≤ min (((k : ℝ) + 2) / m) 1
      apply le_min _ u.property.2
      apply (le_div_iff₀ hmR).2
      have hsuR : (s : ℝ) ≤ u := hsu
      have hspan' : (u : ℝ) - s < 1 / m := by
        have hx : |(s : ℝ) - u| < 1 / m := hspan
        rw [abs_of_nonpos (sub_nonpos.mpr hsuR)] at hx
        linarith
      have hmul := (lt_div_iff₀ hmR).1 hspan'
      nlinarith
  have hwindow (w : Fin (m + 1)) (t : unitInterval)
      (ht : t ∈ Icc (windowLeft m hm w) (windowRight m hm w)) :
      (windowRight m hm w : ℝ) - t ≤ 2 / m := by
    have hr : (windowRight m hm w : ℝ) ≤ ((w : ℝ) + 2) / m := min_le_left _ _
    have hl : (w : ℝ) / m ≤ t := ht.1
    have heq : ((w : ℝ) + 2) / m - (w : ℝ) / m = 2 / m := by ring
    linarith
  exact ⟨horder, hcover, hwindow⟩

/-- On right-continuous paths, short deterministic maxima control the
interior double-excursion modulus without presupposing left limits. -/
theorem measure_doubleExcursionFailure_le_of_shortMaximum
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSub₂ E] {P : Measure Ω}
    (path : Ω → unitInterval → E)
    (h : HasIndepIncrements (fun t ω => path ω t) P)
    (hmeas : ∀ t, AEMeasurable (fun ω => path ω t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (path ω))
    (m : ℕ) (hm : 0 < m) {a : ℝ} {b : ℝ≥0∞}
    (hmax : ∀ l r : unitInterval, l ≤ r → (r : ℝ) - l ≤ 2 / m →
      P {ω | ∃ t ∈ Icc l r, a < ‖path ω t - path ω l‖} ≤ b) :
    P {ω | ¬ Skorokhod.HasDoubleExcursionBound (path ω) (1 / m) (2 * a)} ≤
      (m + 1 : ℕ) * b ^ 2 := by
  obtain ⟨horder, hcover, hwindow⟩ := uniformWindowCover m hm
  simpa only [Fintype.card_fin] using
    BranchProc.ProbabilityTheory.HasIndepIncrements.measure_not_hasDoubleExcursionBound_le_of_windowCover (h := h) path hmeas hright
      (windowLeft m hm) (windowRight m hm) horder hcover
      (fun w t ht => hmax t (windowRight m hm w) ht.2 (hwindow w t ht))

/-- Short deterministic maxima provide a genuine finite uniform cover and
both endpoint bounds, hence an explicit partition-admission estimate. -/
theorem measure_partitionFailure_le_of_shortMaximum
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSub₂ E] {P : Measure Ω}
    (path : Ω → CadlagPath unitInterval E)
    (h : HasIndepIncrements (fun t ω => path ω t) P)
    (hmeas : ∀ t, AEMeasurable (fun ω => path ω t) P)
    (m : ℕ) (hm : 0 < m) {a : ℝ} (ha : 0 < a) {b : ℝ≥0∞}
    (hmax : ∀ l r : unitInterval, l ≤ r → (r : ℝ) - l ≤ 2 / m →
      P {ω | ∃ t ∈ Icc l r, a < ‖path ω t - path ω l‖} ≤ b) :
    P {ω | path ω ∉ Skorokhod.admitsOscillationPartition
      (E := E) (1 / (32 * m)) (12 * a)} ≤ (m + 1 : ℕ) * b ^ 2 + 2 * b := by
  classical
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let δ : ℝ := 1 / m
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp [δ]
    exact (div_le_one hmR).2 (by exact_mod_cast hm)
  obtain ⟨horder, hcover, hwindow⟩ := uniformWindowCover m hm
  let r₀ : unitInterval := ⟨δ, hδ.le, hδ₁⟩
  let l₁ : unitInterval := ⟨1 - δ, by linarith, by linarith [hδ]⟩
  let A : Set Ω := {ω | ∃ t ∈ Icc ⊥ r₀, a < ‖path ω t - path ω ⊥‖}
  let B : Set Ω := {ω | ∃ t ∈ Icc l₁ ⊤, a < ‖path ω t - path ω l₁‖}
  have hA : P A ≤ b := hmax ⊥ r₀ bot_le (by change δ - 0 ≤ 2 / m; dsimp [δ]; nlinarith [show (2 : ℝ) / m = 2 * (1 / m) by ring, one_div_pos.mpr hmR])
  have hB : P B ≤ b := hmax l₁ ⊤ le_top (by change 1 - (1 - δ) ≤ 2 / m; dsimp [δ]; nlinarith [show (2 : ℝ) / m = 2 * (1 / m) by ring, one_div_pos.mpr hmR])
  have hendsub : {ω | ¬ Skorokhod.HasEndpointOscillationBound (path ω) δ (2 * a)} ⊆ A ∪ B := by
    intro ω hbad
    by_contra hn
    have hnA : ω ∉ A := fun hv => hn (Or.inl hv)
    have hnB : ω ∉ B := fun hv => hn (Or.inr hv)
    apply hbad
    have hpair (l r s t : unitInterval) (hs : s ∈ Icc l r) (ht : t ∈ Icc l r)
        (hnot : ¬ ∃ u ∈ Icc l r, a < ‖path ω u - path ω l‖) :
        dist (path ω s) (path ω t) ≤ 2 * a := by
      have hs' : ‖path ω s - path ω l‖ ≤ a := le_of_not_gt (fun h => hnot ⟨s, hs, h⟩)
      have ht' : ‖path ω t - path ω l‖ ≤ a := le_of_not_gt (fun h => hnot ⟨t, ht, h⟩)
      have htri := norm_sub_le (path ω s - path ω l) (path ω t - path ω l)
      have heq : (path ω s - path ω l) - (path ω t - path ω l) = path ω s - path ω t := by abel
      rw [heq] at htri
      rw [dist_eq_norm]
      linarith
    constructor
    · intro s t hs ht
      exact hpair ⊥ r₀ s t ⟨bot_le, hs.le⟩ ⟨bot_le, ht.le⟩ hnA
    · intro s t _ _ hs ht
      exact hpair l₁ ⊤ s t ⟨hs.le, le_top⟩ ⟨ht.le, le_top⟩ hnB
  have hend : P {ω | ¬ Skorokhod.HasEndpointOscillationBound (path ω) δ (2 * a)} ≤ 2 * b := by
    exact (measure_mono hendsub).trans ((measure_union_le _ _).trans
      ((add_le_add hA hB).trans_eq (two_mul b).symm))
  have hp := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_noOscillationPartition_le_of_windowCover (h := h) path hmeas
    (windowLeft m hm) (windowRight m hm) horder hδ hδ₁ ha hcover
    (fun w t ht => hmax t (windowRight m hm w) ht.2 (hwindow w t ht)) hend
  refine (measure_mono ?_).trans (by simpa only [Fintype.card_fin] using hp)
  intro ω hnot hadmit
  obtain ⟨partition, hmesh, hosc⟩ := hadmit
  apply hnot
  refine ⟨partition, ?_, 10 * a, by linarith, hosc⟩
  have hgap : 1 / (32 * (m : ℝ)) < δ / 16 := by dsimp [δ]; field_simp; norm_num
  exact hgap.trans_le hmesh

end ProbabilityTheory.HasIndepIncrements

end
