/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.IndepIncrements.Maximal.ShortTime
public import BranchProc.Probability.Process.StationaryIncrements.Basic
public import BranchProc.Probability.Process.Path.Regularity.ShortIncrements
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring

namespace BranchProc

/-!
# Deterministic grids for stationary independent increments

## Public declarations

- `BranchProc.ProbabilityTheory.HasIndepIncrements.exists_linear_shortMaximum_bound`:
  for each `a>0`, some `C,δ>0` give a continuous maximum probability at most
  `Cd`, uniformly over deterministic starts and durations `d≤δ`.

- `BranchProc.ProbabilityTheory.HasIndepIncrements.exists_linear_shortIncrement_bound`:
  a.e. right continuity and stationary independent increments imply, for each
  `a>0`, constants `C,δ>0` with `P(a<‖X(s+d)−X(s)‖)≤Cd` for `d≤δ`.

- `BranchProc.ProbabilityTheory.HasIndepIncrements.measure_boundedMaximum_le_incrementBound_pow`:
  for stationary independent increments and `kd≤T`,
  `P(∀t∈[0,T], ‖X(t)−X(0)‖≤a/2) ≤ P(‖X(d)−X(0)‖≤a)^k`.
  The maximum event need not be measurable. No path regularity or moment
  assumption is used.

On the bounded-maximum event, each adjacent deterministic grid increment has
norm at most `a`. Native independent increments factor the grid event and
stationarity identifies its factors. This supplies the quantitative step from
stochastic continuity to linear short-time tails without integrability.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open _root_.MeasureTheory _root_.Set _root_.Filter
open scoped _root_.NNReal _root_.ENNReal _root_.Topology

namespace ProbabilityTheory.HasIndepIncrements
open _root_.ProbabilityTheory _root_.ProbabilityTheory.HasIndepIncrements

/-- A bounded continuous-time maximum forces every adjacent grid increment
to be small. Independence and stationarity give the product bound. -/
theorem measure_boundedMaximum_le_incrementBound_pow
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} {X : ℝ≥0 → Ω → E} (h : HasIndepIncrements X P)
    (hs : HasStationaryIncrements X P) (T d : ℝ≥0) (k : ℕ)
    (hk : (k : ℝ≥0) * d ≤ T) (a : ℝ) :
    P {ω | ∀ t ∈ Icc 0 T, ‖X t ω - X 0 ω‖ ≤ a / 2} ≤
      (P {ω | ‖X d ω - X 0 ω‖ ≤ a}) ^ k := by
  classical
  let t : Fin (k + 1) → ℝ≥0 := fun i => (i : ℝ≥0) * d
  have ht : Monotone t := by
    intro i j hij
    dsimp [t]
    gcongr
    exact_mod_cast hij
  let A (i : Fin k) : Set Ω := {ω | ‖X (t i.succ) ω - X (t i.castSucc) ω‖ ≤ a}
  have hind := h k t ht
  have hprod : P (⋂ i, A i) = ∏ i, P (A i) := by
    simpa [A] using hind.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun _ => {x : E | ‖x‖ ≤ a})
      (fun _ _ => measurableSet_le measurable_id.norm measurable_const)
  have hlaw (i : Fin k) : P (A i) = P {ω | ‖X d ω - X 0 ω‖ ≤ a} := by
    have heq : t i.succ = t i.castSucc + d := by
      dsimp [t]
      push_cast
      ring
    change P ((fun ω => X (t i.succ) ω - X (t i.castSucc) ω) ⁻¹' {x : E | ‖x‖ ≤ a}) = _
    rw [heq]
    exact (hs (t i.castSucc) d).measure_mem_eq
      (s := {x : E | ‖x‖ ≤ a}) (measurableSet_le measurable_id.norm measurable_const)
  calc
    _ ≤ P (⋂ i, A i) := measure_mono (by
      intro ω hω
      apply mem_iInter.2
      intro i
      have hi (j : Fin (k + 1)) : t j ∈ Icc 0 T := by
        refine ⟨by positivity, le_trans ?_ hk⟩
        dsimp [t]
        gcongr
        exact_mod_cast j.is_le
      have h1 := hω (t i.succ) (hi i.succ)
      have h2 := hω (t i.castSucc) (hi i.castSucc)
      have htri := norm_sub_le (X (t i.succ) ω - X 0 ω)
        (X (t i.castSucc) ω - X 0 ω)
      have heq : (X (t i.succ) ω - X 0 ω) - (X (t i.castSucc) ω - X 0 ω) =
          X (t i.succ) ω - X (t i.castSucc) ω := by abel
      rw [heq] at htri
      exact htri.trans (by linarith))
    _ = _ := by rw [hprod]; simp only [hlaw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma mul_one_sub_le_one_of_half_le_pow {g : ℝ} (hg : 0 ≤ g)
    {k : ℕ} (hk : 0 < k) (hp : (1 : ℝ) / 2 ≤ g ^ k) :
    (k : ℝ) * (1 - g) ≤ 1 := by
  have hgpos : 0 < g := by
    by_contra hn
    have hz : g = 0 := le_antisymm (le_of_not_gt hn) hg
    norm_num [hz, Nat.ne_of_gt hk] at hp
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hp
  rw [Real.log_pow, one_div, Real.log_inv] at hl
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hgpos)
    (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hlog : Real.log 2 ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1; norm_num
  nlinarith

/-- Stationary independent increments and right continuity imply a linear
short-time tail, uniformly over the deterministic starting time. No moment
assumption or scalar domain-of-attraction hypothesis is needed. -/
theorem exists_linear_shortIncrement_bound
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → E}
    (h : HasIndepIncrements X P) (hs : HasStationaryIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s d : ℝ≥0, d ≤ δ →
      P {ω | a < ‖X (s + d) ω - X s ω‖} ≤ ENNReal.ofReal (C * d) := by
  obtain ⟨T, hT, htail⟩ :=
    exists_shortIncrement_probability_bound_of_rightContinuous hmeas hright
      (a := a / 4) (by positivity) (η := (1 : ℝ≥0∞) / 8) (by norm_num)
  have hinc (s d : ℝ≥0) (hd : d ≤ T) :
      P {ω | (a / 2) / 2 < ‖X (s + d) ω - X s ω‖} ≤ (1 : ℝ≥0∞) / 8 := by
    have hl := (hs s d).measure_mem_eq (s := {x : E | a / 4 < ‖x‖})
      (measurableSet_lt measurable_const measurable_id.norm)
    have heq : (a / 2) / 2 = a / 4 := by ring
    rw [heq]
    exact hl.trans_le (htail d hd)
  have hmax := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalMaximum_le_of_incrementBound (h := h) hmeas hright
    (by norm_num : (1 : ℝ≥0∞) / 8 ≤ 1 / 2) hinc 0 T le_rfl
  let G : Set Ω := {ω | ∀ t ∈ Icc 0 T, ‖X t ω - X 0 ω‖ ≤ a / 2}
  have hbad : P Gᶜ ≤ (1 : ℝ≥0∞) / 4 := by
    simpa only [G, compl_ofPred, not_forall, not_le, exists_prop, zero_add,
      show (2 : ℝ≥0∞) * (1 / 8) = 1 / 4 by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
        norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]] using hmax
  have hgood : (1 : ℝ≥0∞) / 2 ≤ P G := by
    have hsum : (1 : ℝ≥0∞) ≤ P G + P Gᶜ := by
      simpa only [union_compl_self, measure_univ] using (measure_union_le (μ := P) G Gᶜ)
    calc
      (1 : ℝ≥0∞) / 2 = 1 - 1 / 2 := by norm_num
      _ ≤ 1 - P Gᶜ := tsub_le_tsub_left (hbad.trans (by norm_num)) 1
      _ ≤ P G := tsub_le_iff_right.2 hsum
  have hTR : (0 : ℝ) < T := hT
  refine ⟨2 / T, by positivity, T / 2, by positivity, ?_⟩
  intro s d hd
  have hlaw := (hs s d).measure_mem_eq (s := {x : E | a < ‖x‖})
    (measurableSet_lt measurable_const measurable_id.norm)
  change P {ω | a < ‖X (s + d) ω - X s ω‖} =
    P {ω | a < ‖X d ω - X 0 ω‖} at hlaw
  rw [hlaw]
  by_cases hd0 : d = 0
  · simp [hd0, not_lt_of_ge ha.le]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast pos_iff_ne_zero.2 hd0
  have hdR : (d : ℝ) ≤ (T : ℝ) / 2 := by exact_mod_cast hd
  let k : ℕ := ⌊(T : ℝ) / d⌋₊
  have hkupper : (k : ℝ) * d ≤ T := by
    exact (le_div_iff₀ hdpos).1 (Nat.floor_le (by positivity))
  have hklower : (T : ℝ) / 2 < (k : ℝ) * d := by
    have ht := (div_lt_iff₀ hdpos).1 (Nat.lt_floor_add_one ((T : ℝ) / d))
    nlinarith
  have hkpos : 0 < k := by
    by_contra hn
    have hk0 : k = 0 := by omega
    simp only [hk0, Nat.cast_zero, zero_mul] at hklower
    linarith
  have hgpow : (1 : ℝ≥0∞) / 2 ≤ (P {ω | ‖X d ω - X 0 ω‖ ≤ a}) ^ k :=
    hgood.trans (BranchProc.ProbabilityTheory.HasIndepIncrements.measure_boundedMaximum_le_incrementBound_pow (h := h) hs T d k
      (by exact_mod_cast hkupper) a)
  let g : ℝ := (P {ω | ‖X d ω - X 0 ω‖ ≤ a}).toReal
  have hgp : (1 : ℝ) / 2 ≤ g ^ k := by
    have hb := ENNReal.toReal_mono
      (ENNReal.pow_ne_top (measure_ne_top _ _) : (P {ω | ‖X d ω - X 0 ω‖ ≤ a}) ^ k ≠ ∞)
      hgpow
    simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.toReal_pow, g] using hb
  have hkg := mul_one_sub_le_one_of_half_le_pow ENNReal.toReal_nonneg hkpos hgp
  have hg : g ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono
      (by simp : (1 : ℝ≥0∞) ≠ ∞) (prob_le_one (μ := P) : P {ω | ‖X d ω - X 0 ω‖ ≤ a} ≤ 1)
  have hp : (P {ω | a < ‖X d ω - X 0 ω‖}).toReal = 1 - g := by
    have hm : NullMeasurableSet {ω | ‖X d ω - X 0 ω‖ ≤ a} P :=
      ((hmeas _).sub (hmeas _) |>.norm).nullMeasurableSet_preimage measurableSet_Iic
    have heq := prob_compl_eq_one_sub₀ hm
    simp only [compl_ofPred, not_le] at heq
    rw [heq, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).1
  rw [hp, ENNReal.toReal_ofReal (by positivity)]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hTR).2
  change (k : ℝ) * (1 - g) ≤ 1 at hkg
  have hmul := mul_le_mul_of_nonneg_right hklower.le (sub_nonneg.mpr hg)
  nlinarith

/-- Continuous short-time maxima have a linear probability bound under the
same moment-free stationary independent-increment assumptions. -/
theorem exists_linear_shortMaximum_bound
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → E}
    (h : HasIndepIncrements X P) (hs : HasStationaryIncrements X P)
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s d : ℝ≥0, d ≤ δ →
      P {ω | ∃ t ∈ Icc s (s + d), a < ‖X t ω - X s ω‖} ≤
        ENNReal.ofReal (C * d) := by
  obtain ⟨C, hC, δ, hδ, hb⟩ :=
    BranchProc.ProbabilityTheory.HasIndepIncrements.exists_linear_shortIncrement_bound (h := h) hs hmeas hright (half_pos ha)
  let δ' : ℝ≥0 := min δ ⟨1 / (2 * C), by positivity⟩
  have hδ' : 0 < δ' := lt_min hδ (by change (0 : ℝ) < 1 / (2 * C); positivity)
  refine ⟨2 * C, by positivity, δ', hδ', ?_⟩
  intro s d hd
  have hdδ : d ≤ δ := hd.trans (min_le_left _ _)
  have hdC : C * (d : ℝ) ≤ 1 / 2 := by
    have hh : (d : ℝ) ≤ 1 / (2 * C) := hd.trans (min_le_right _ _)
    have := (le_div_iff₀ (by positivity : 0 < 2 * C)).1 hh
    linarith
  have hp : ENNReal.ofReal (C * d) ≤ (1 : ℝ≥0∞) / 2 := by
    convert ENNReal.ofReal_le_ofReal hdC using 1; simp
  have hmax := BranchProc.ProbabilityTheory.HasIndepIncrements.measure_intervalMaximum_le_of_incrementBound (h := h) hmeas hright hp
    (T := d) (a := a) (fun t d' hd' =>
      (hb t d' (hd'.trans hdδ)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hd') hC.le))) s d le_rfl
  refine hmax.trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

end ProbabilityTheory.HasIndepIncrements

end
