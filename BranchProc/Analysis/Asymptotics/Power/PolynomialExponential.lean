/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace BranchProc

/-!
# Absorbing a polynomial entrance cost into an exponential budget

## Public declarations

- `BranchProc.Asymptotics.eventually_exp_neg_horizon_le_polynomial`:
  for $C,\delta,\varepsilon,q>0$ and $p\in\mathbb R$, sufficiently large
  $\Delta$, and $L\ge\lfloor\Delta^{q+\varepsilon}\rfloor$,
  $\exp(-\delta L/\Delta^q)\le C/\Delta^p$.

This is the deterministic comparison following the entrance estimate in
Wang Yiyang, *Asymptotic Speed of the N-Branching Random Walk with Infinite
Offspring* (master's thesis, Fudan University, 2026), Chapter 3, proof of
Lemma 3.5.
-/

@[expose] public section

open _root_.Filter
open scoped _root_.Topology

namespace Asymptotics
open _root_.Asymptotics

/-- An exponential in a positive power eventually dominates every prescribed
inverse power. -/
private lemma eventually_exp_neg_rpow_le_div_rpow
    {a b C p : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-a * x ^ b) ≤ C / x ^ p := by
  have hlittleBase :=
    (isLittleO_exp_neg_mul_rpow_atTop ha (-p / b)).comp_tendsto
      (_root_.tendsto_rpow_atTop hb)
  have hpow : (fun x : ℝ => (x ^ b) ^ (-p / b)) =ᶠ[atTop]
      fun x => x ^ (-p) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_mul (le_of_lt hx)]
    congr 1
    field_simp [ne_of_gt hb]
  have hlittle : (fun x : ℝ => Real.exp (-a * x ^ b)) =o[atTop]
      fun x => x ^ (-p) :=
    hlittleBase.congr' EventuallyEq.rfl hpow
  have hratio := hlittle.tendsto_div_nhds_zero
  have hsmall := hratio.eventually (Iio_mem_nhds hC)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with x hx hsmall
  have hdenom : x ^ (-p) = (x ^ p)⁻¹ :=
    Real.rpow_neg (le_of_lt hx) p
  have hratioEq : Real.exp (-a * x ^ b) / x ^ (-p) =
      Real.exp (-a * x ^ b) * x ^ p := by
    rw [hdenom]
    simp
  rw [hratioEq] at hsmall
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hx p)]
  exact le_of_lt hsmall

/-- A polynomial cost is absorbed by an exponential budget when the horizon
grows faster than the scale denominator by a positive power. The case `q = 2`
is used in Wang Yiyang, *Asymptotic Speed of the N-Branching Random Walk with
Infinite Offspring* (master's thesis, Fudan University, 2026), Chapter 3,
proof of Lemma 3.5. -/
theorem eventually_exp_neg_horizon_le_polynomial
    {C δ ε p q : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ Delta : ℝ in atTop,
      ∀ L : ℕ, Nat.floor (Delta ^ (q + ε)) ≤ L →
        Real.exp (-δ * (L : ℝ) / Delta ^ q) ≤
          C / Delta ^ p := by
  have hsmallExp := eventually_exp_neg_rpow_le_div_rpow
    (C := C) (a := δ / 2) (b := ε) (p := p) (by linarith) hε hC
  have hlargePower :=
    (_root_.tendsto_rpow_atTop (by linarith : 0 < q + ε)).eventually
      (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hsmallExp, eventually_ge_atTop (2 : ℝ), hlargePower]
    with Delta hsmallExp hDelta hlargePower
  intro L hL
  have hDeltaPos : 0 < Delta := by linarith
  have hwidthPower : Delta ^ (q + ε) = Delta ^ q * Delta ^ ε :=
    Real.rpow_add hDeltaPos q ε
  have hfloorLower : Delta ^ (q + ε) / 2 ≤
      (Nat.floor (Delta ^ (q + ε)) : ℝ) := by
    have hfloor : Delta ^ (q + ε) <
        (Nat.floor (Delta ^ (q + ε)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    nlinarith [hlargePower]
  have hfloorLeL : (Nat.floor (Delta ^ (q + ε)) : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast hL
  have htime : Delta ^ ε / 2 ≤ (L : ℝ) / Delta ^ q := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2)
      (Real.rpow_pos_of_pos hDeltaPos q)]
    nlinarith [hfloorLower.trans hfloorLeL, hwidthPower]
  have hexponent : -δ * (L : ℝ) / Delta ^ q ≤
      -(δ / 2) * Delta ^ ε := by
    have hmul := mul_le_mul_of_nonneg_left htime hδ.le
    calc
      -δ * (L : ℝ) / Delta ^ q =
          -(δ * ((L : ℝ) / Delta ^ q)) := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hDeltaPos q)]
      _ ≤ -(δ * (Delta ^ ε / 2)) := neg_le_neg hmul
      _ = -(δ / 2) * Delta ^ ε := by ring
  exact (Real.exp_le_exp.mpr hexponent).trans hsmallExp

/-- The linear union bound times a negative cubic-scale exponential tends to zero. -/
theorem tendsto_cubic_exponential_budget_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((2*n+1:ℕ):ENNReal) *
      ENNReal.ofReal (Real.exp ((n:ℝ)^(1/3:ℝ)*(-ε/2)))) atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have he := (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (ε/2)
    (by positivity)).comp ha
  have hl : Tendsto (fun n : ℕ => 3 * ((n:ℝ)^(1/3:ℝ))^(3:ℝ) *
      Real.exp ((n:ℝ)^(1/3:ℝ)*(-ε/2))) atTop (𝓝 0) := by
    have hc := (tendsto_const_nhds (x := (3:ℝ))).mul he
    simpa only [Function.comp_def, mul_zero, mul_assoc, neg_div, mul_neg, neg_mul, mul_comm (ε/2 : ℝ)] using hc
  have hr : Tendsto (fun n : ℕ => ((2*n+1:ℕ):ℝ) *
      Real.exp ((n:ℝ)^(1/3:ℝ)*(-ε/2))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    · exact Eventually.of_forall fun n => by positivity
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hpow : ((n:ℝ)^(1/3:ℝ))^(3:ℝ) = n := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num
      rw [hpow]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      push_cast
      linarith
  have hf := ENNReal.tendsto_ofReal hr
  simpa only [ENNReal.ofReal_zero, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast] using hf

/-- A positive cubically scaled terminal window is eventually nonempty and shorter than the horizon. -/
theorem eventually_cubic_terminal_window (ζ : ℝ) (hζ : 0 < ζ) :
    ∀ᶠ n : ℕ in atTop, 0 < ⌊ζ * (n:ℝ)^(1/3:ℝ)⌋₊ ∧ ⌊ζ * (n:ℝ)^(1/3:ℝ)⌋₊ < n := by
  have ha : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => ζ*(n:ℝ)^(-(2/3:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ζ)).mul ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).comp tendsto_natCast_atTop_atTop)
  have hA := ha.eventually (eventually_ge_atTop (1/ζ))
  have hB := hb.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hA,hB,eventually_gt_atTop (0:ℕ)] with n hn₁ hn₂ hn₃
  have hn : (0:ℝ)<n := by exact_mod_cast hn₃
  constructor
  · have hh : 1 ≤ ζ*(n:ℝ)^(1/3:ℝ) := by
      have h := (div_le_iff₀ hζ).mp hn₁
      nlinarith
    exact Nat.floor_pos.mpr hh
  · have hr : (n:ℝ)^(1/3:ℝ) / n = (n:ℝ)^(-(2/3:ℝ)) := by
      nth_rw 2 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_sub hn]
      norm_num
    have hh : ζ*(n:ℝ)^(1/3:ℝ)<n := by
      have hdiv : ζ*(n:ℝ)^(1/3:ℝ)/n < 1 := by
        rw [mul_div_assoc,hr]
        exact hn₂
      simpa using (div_lt_iff₀ hn).mp hdiv
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ ζ*(n:ℝ)^(1/3:ℝ))).trans_lt hh


/-- Removing a cubically scaled terminal window preserves the asymptotic time fraction. -/
theorem tendsto_cubic_terminal_window_ratio (ζ : ℝ) (hζ : 0 < ζ) :
    Tendsto (fun n : ℕ => ((n - ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ : ℕ):ℝ)/n) atTop (𝓝 1) := by
  have hb : Tendsto (fun n : ℕ => ζ*(n:ℝ)^(-(2/3:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ζ)).mul ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).comp tendsto_natCast_atTop_atTop)
  have hc : Tendsto (fun n : ℕ => 1-ζ*(n:ℝ)^(-(2/3:ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds
  · filter_upwards [eventually_cubic_terminal_window ζ hζ] with n hn
    have hp : (0:ℝ)<n := by exact_mod_cast (lt_trans hn.1 hn.2)
    rw [Nat.cast_sub (le_of_lt hn.2), sub_div, div_self (ne_of_gt hp)]
    have hr : (n:ℝ)^(1/3:ℝ) / n = (n:ℝ)^(-(2/3:ℝ)) := by
      nth_rw 2 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_sub hp]
      norm_num
    rw [← hr, ← mul_div_assoc]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hp.le) _
  · filter_upwards [eventually_cubic_terminal_window ζ hζ] with n hn
    have hp : (0:ℝ)<n := by exact_mod_cast (lt_trans hn.1 hn.2)
    apply (div_le_iff₀ hp).mpr
    simp


theorem tendsto_cubicWindow_div (ζ : ℝ) (hζ : 0 < ζ) :
    Tendsto (fun n : ℕ => (⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊:ℝ)/n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (div_self (by exact_mod_cast hn.ne' : (n:ℝ)≠0)).symm
  have h := h1.sub (tendsto_cubic_terminal_window_ratio ζ hζ)
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_cubic_terminal_window ζ hζ] with n hn
  rw [Nat.cast_sub hn.2.le]
  ring

theorem tendsto_proportional_horizon_sub_cubicWindow (ζ : ℝ) (hζ : 0 < ζ)
    (H : ℕ → ℕ) (v : ℝ) (hv : 0 < v)
    (ht : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => ((H n-⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ : ℕ):ℝ)/n) atTop (𝓝 v) := by
  have hk := tendsto_cubicWindow_div ζ hζ
  have h := ht.sub hk
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [(tendsto_order.1 ht).1 (v/2) (by linarith),
    (tendsto_order.1 hk).2 (v/2) (by positivity),eventually_gt_atTop (0:ℕ)] with n hH hK hn
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hle : ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ H n := by
    exact_mod_cast (le_of_lt ((div_lt_div_iff_of_pos_right hnR).mp (hK.trans hH)))
  rw [Nat.cast_sub hle]
  ring

theorem eventually_proportional_horizon_window (ζ : ℝ) (hζ : 0 < ζ)
    (H : ℕ → ℕ) (v : ℝ) (hv : 0 < v)
    (ht : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 v)) :
    ∀ᶠ n : ℕ in atTop, 0 < ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ ∧ ⌊ζ*(n:ℝ)^(1/3:ℝ)⌋₊ < H n := by
  have hk := tendsto_cubicWindow_div ζ hζ
  filter_upwards [eventually_cubic_terminal_window ζ hζ,(tendsto_order.1 ht).1 (v/2) (by linarith),
    (tendsto_order.1 hk).2 (v/2) (by positivity),eventually_gt_atTop (0:ℕ)] with n hw hH hK hn
  refine ⟨hw.1,?_⟩
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  exact_mod_cast ((div_lt_div_iff_of_pos_right hnR).mp (hK.trans hH))


end Asymptotics

end
