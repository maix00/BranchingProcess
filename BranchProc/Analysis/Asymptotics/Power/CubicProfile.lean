/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.ContinuousMap.Interval
public import Mathlib.Topology.UnitInterval
open Filter MeasureTheory
open scoped Topology
/-!
# Shifted cubic capacity profiles

The positive profile `b (t + ε)^(1/3)` has a one-sided terminal linear bound,
hence satisfies the repaired cubic little-o condition. Its inverse-squared
width integral has an exact elementary expression. Mallein,
*Branching random walk with selection at critical rate*, arXiv:1502.07390v3,
proof of Theorem 1.1 (pp. 26–27).
-/

@[expose] public section

namespace BranchProc.Asymptotics

/-- Smooth positive profile corresponding to restarting the critical-rate process
at a positive proportion of the terminal time. -/
noncomputable def shiftedCubicProfile (b ε : ℝ) : C(unitInterval,ℝ) :=
  ⟨fun t => b*((t:ℝ)+ε)^(1/3:ℝ), continuous_const.mul
    ((Real.continuous_rpow_const (by norm_num : (0:ℝ)≤1/3)).comp
      (continuous_subtype_val.add continuous_const))⟩

theorem shiftedCubicProfile_pos (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∀ t, 0 < shiftedCubicProfile b ε t := by
  intro t
  exact mul_pos hb (Real.rpow_pos_of_pos (by linarith [t.2.1]) _)

theorem shiftedCubicProfile_sub_le_linear (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∀ s t : unitInterval, t ≤ s → shiftedCubicProfile b ε s-shiftedCubicProfile b ε t ≤
      (b/(ε^(1/3:ℝ))^2)*((s:ℝ)-(t:ℝ)) := by
  intro s t hts
  let u := ((s:ℝ)+ε)^(1/3:ℝ)
  let v := ((t:ℝ)+ε)^(1/3:ℝ)
  let w := ε^(1/3:ℝ)
  have hw : 0 < w := Real.rpow_pos_of_pos hε _
  have hvw : w ≤ v := Real.rpow_le_rpow hε.le (by linarith [t.2.1]) (by norm_num)
  have hvu : v ≤ u := Real.rpow_le_rpow (by linarith [t.2.1]) (by linarith [show (t:ℝ) ≤ s from hts]) (by norm_num)
  have hc (x : ℝ) (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hcu : u^3=(s:ℝ)+ε := hc _ (by linarith [s.2.1])
  have hcv : v^3=(t:ℝ)+ε := hc _ (by linarith [t.2.1])
  have hprod : (u-v)*(u^2+u*v+v^2) = (s:ℝ)-(t:ℝ) := by
    calc
      _ = u^3-v^3 := by ring
      _ = _ := by rw [hcu,hcv]; ring
  have hfactor : w^2 ≤ u^2+u*v+v^2 := by
    have hu0 : 0 ≤ u := hw.le.trans (hvw.trans hvu)
    have hv0 : 0 ≤ v := hw.le.trans hvw
    nlinarith [sq_nonneg (v-w),mul_nonneg hu0 hv0,mul_nonneg (sub_nonneg.mpr hvw) hw.le]
  have hle := mul_le_mul_of_nonneg_left hfactor (sub_nonneg.mpr hvu)
  rw [hprod] at hle
  change b*u-b*v ≤ (b/w^2)*((s:ℝ)-(t:ℝ))
  have haux : u-v ≤ ((s:ℝ)-(t:ℝ))/w^2 := (le_div_iff₀ (sq_pos_of_pos hw)).2 hle
  calc
    _ = b*(u-v) := by ring
    _ ≤ b*(((s:ℝ)-(t:ℝ))/w^2) := mul_le_mul_of_nonneg_left haux hb.le
    _ = _ := by ring


theorem eventually_shiftedCubicProfile_horizon_slope (b ε c : ℝ)
    (hb : 0 < b) (hε : 0 < ε) (hc : 0 < c) (H : ℕ → ℕ) (hH : ∀ n, H n ≤ n) :
    ∀ᶠ n : ℕ in atTop, ∀ i < H n,
      (n:ℝ)^(1/3:ℝ)*(shiftedCubicProfile b ε (Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n))-
        shiftedCubicProfile b ε (Set.projIcc 0 1 zero_le_one ((i:ℝ)/n))) ≤ (H n-i:ℕ)*c := by
  let M := b/(ε^(1/3:ℝ))^2
  have hM : 0 < M := by dsimp [M]; positivity
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^(-(2/3:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have ht := hr.const_mul M
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hc,eventually_gt_atTop (0:ℕ)] with n hn hn0 i hi
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hmem (k : ℕ) (hk : k ≤ n) : (k:ℝ)/n ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨by positivity,(div_le_one hnR).mpr (by exact_mod_cast hk)⟩
  have hproj (k : ℕ) (hk : k ≤ n) :
      ((Set.projIcc 0 1 zero_le_one ((k:ℝ)/n):unitInterval):ℝ) = (k:ℝ)/n := by
    simp [Set.projIcc_of_mem zero_le_one (hmem k hk)]
  have hle : Set.projIcc 0 1 zero_le_one ((i:ℝ)/n) ≤ Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n) := by
    change ((Set.projIcc 0 1 zero_le_one ((i:ℝ)/n):unitInterval):ℝ) ≤
      ((Set.projIcc 0 1 zero_le_one ((H n:ℝ)/n):unitInterval):ℝ)
    rw [hproj i (hi.le.trans (hH n)),hproj (H n) (hH n)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi.le) hnR.le
  have hh := shiftedCubicProfile_sub_le_linear b ε hb hε _ _ hle
  rw [hproj i (hi.le.trans (hH n)),hproj (H n) (hH n)] at hh
  have hp : (n:ℝ)^(1/3:ℝ)/n = (n:ℝ)^(-(2/3:ℝ)) := by
    calc
      _ = (n:ℝ)^(1/3:ℝ) / (n:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hnR]; congr 1; norm_num
  have hc' : M*((n:ℝ)^(1/3:ℝ)/n) ≤ c := by rw [hp]; exact hn.le
  calc
    _ ≤ (n:ℝ)^(1/3:ℝ)*(M*((H n:ℝ)/n-(i:ℝ)/n)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = ((H n:ℝ)-(i:ℝ))*(M*((n:ℝ)^(1/3:ℝ)/n)) := by ring
    _ ≤ ((H n:ℝ)-(i:ℝ))*c := mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr (by exact_mod_cast hi.le))
    _ = (H n-i:ℕ)*c := by rw [Nat.cast_sub hi.le]


theorem shiftedCubicProfile_terminal_linear (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∀ t : unitInterval, shiftedCubicProfile b ε 1-shiftedCubicProfile b ε t ≤
      (b/(ε^(1/3:ℝ))^2)*(1-(t:ℝ)) := by
  intro t
  exact shiftedCubicProfile_sub_le_linear b ε hb hε 1 t t.2.2

/-- A global one-sided linear terminal bound implies the repaired local cubic condition. -/
theorem oneSidedCubicLittleO_of_linear_terminal_bound (h : C(unitInterval,ℝ)) (M : ℝ)
    (hM : 0 ≤ M) (hlin : ∀ t : unitInterval, h 1-h t ≤ M*(1-(t:ℝ))) :
    ∀ L > (0:ℝ), ∃ r > (0:ℝ), ∀ t : unitInterval,
      1-r < (t:ℝ) → h 1-h t ≤ L*(1-(t:ℝ))^(1/3:ℝ) := by
  intro L hL
  let r := (L/(M+1))^(3/2:ℝ)
  have hp : 0 < L/(M+1) := div_pos hL (by positivity)
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  refine ⟨r,hr,?_⟩
  intro t ht
  let z := 1-(t:ℝ)
  have hz : 0 ≤ z := sub_nonneg.mpr t.2.2
  have hzr : z ≤ r := by dsimp [z]; linarith
  have hpower : z^(2/3:ℝ) ≤ L/(M+1) := by
    have he := Real.rpow_le_rpow hz hzr (by norm_num : (0:ℝ)≤2/3)
    dsimp only [r] at he
    rw [← Real.rpow_mul hp.le] at he
    norm_num at he
    exact he
  have hprod : z^(1/3:ℝ)*z^(2/3:ℝ) = z := by
    rw [← Real.rpow_add' hz (by norm_num)]
    norm_num
  have hMpower : M*z^(2/3:ℝ) ≤ L := by
    have hh := mul_le_mul_of_nonneg_left hpower hM
    have hj : M*(L/(M+1)) ≤ L := by
      have hpos : 0 < M+1 := by positivity
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hpos).2
      nlinarith
    exact hh.trans hj
  calc
    h 1-h t ≤ M*z := hlin t
    _ = M*(z^(1/3:ℝ)*z^(2/3:ℝ)) := congrArg (fun y => M*y) hprod.symm
    _ = z^(1/3:ℝ)*(M*z^(2/3:ℝ)) := by ring
    _ ≤ z^(1/3:ℝ)*L := mul_le_mul_of_nonneg_left hMpower (Real.rpow_nonneg hz _)
    _ = _ := mul_comm _ _

theorem shiftedCubicProfile_terminal_cubicLittleO (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∀ L > (0:ℝ), ∃ r > (0:ℝ), ∀ t : unitInterval,
      1-r < (t:ℝ) → shiftedCubicProfile b ε 1-shiftedCubicProfile b ε t ≤
        L*(1-(t:ℝ))^(1/3:ℝ) :=
  oneSidedCubicLittleO_of_linear_terminal_bound _ _ (by positivity)
    (shiftedCubicProfile_terminal_linear b ε hb hε)

/-- Integrated inverse squared width up to an arbitrary profile time. -/
theorem integral_shiftedCubicProfile_invSq_to (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) (v : unitInterval) :
    (∫ s in (0:ℝ)..(v:ℝ), shiftedCubicProfile b ε (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) =
      (3/b^2)*(((v:ℝ)+ε)^(1/3:ℝ)-ε^(1/3:ℝ)) := by
  calc
    _ = ∫ s in (0:ℝ)..(v:ℝ), (b^2)⁻¹*(s+ε)^(-(2/3:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : s ∈ Set.Icc (0:ℝ) 1 := by
        have hh : s ∈ Set.Icc (0:ℝ) (v:ℝ) := by simpa only [Set.uIcc_of_le v.2.1] using hs
        exact ⟨hh.1,hh.2.trans v.2.2⟩
      have hp : ((Set.projIcc 0 1 zero_le_one s:unitInterval):ℝ) = s := by simp [Set.projIcc,hs'.1,hs'.2]
      change (b*((((Set.projIcc 0 1 zero_le_one s:unitInterval):ℝ)+ε)^(1/3:ℝ)))^(-(2:ℝ)) = _
      rw [hp,Real.mul_rpow hb.le (Real.rpow_nonneg (by linarith [hs'.1]) _),← Real.rpow_mul (by linarith [hs'.1] : 0 ≤ s+ε)]
      rw [show (-(2:ℝ)) = -(2:ℕ) by norm_num,Real.rpow_neg hb.le,Real.rpow_natCast]
      congr 1
      norm_num
    _ = (b^2)⁻¹*(∫ s in (0:ℝ)..(v:ℝ), (s+ε)^(-(2/3:ℝ))) := by rw [intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x^(-(2/3:ℝ))) ε, zero_add,
        integral_rpow (Or.inl (by norm_num : -1 < -(2/3:ℝ)))]
      have he : -(2/3:ℝ)+1 = 1/3 := by ring
      rw [he]
      ring

/-- The exact integrated inverse squared width of the shifted cubic profile. -/
theorem integral_shiftedCubicProfile_invSq (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    (∫ s in (0:ℝ)..1, shiftedCubicProfile b ε (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ))) =
      (3/b^2)*((1+ε)^(1/3:ℝ)-ε^(1/3:ℝ)) := by
  simpa using integral_shiftedCubicProfile_invSq_to b ε hb hε 1

end BranchProc.Asymptotics
