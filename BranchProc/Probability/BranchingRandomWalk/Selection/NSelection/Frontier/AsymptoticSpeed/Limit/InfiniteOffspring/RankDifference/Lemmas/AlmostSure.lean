/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Diameter
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Linear diameter thresholds

## Internal proof declarations

- `BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.ae_eventually_run_diameter_lt_linear`:
  under the quantitative diameter theorem's assumptions, for each ε>0,
  every pair difference is less than εn eventually almost surely. The error
  series is summable by log x=o(x^(1/4)) and the native p-series test.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.4, pp.14–15, using Lemma 4.3.
-/
open Filter Asymptotics
open scoped Topology

namespace BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory
open scoped ENNReal
open _root_.BranchProc.Combinatorics.Branching
private lemma summable_logarithmic_diameter_tail (C N a : ℝ) :
    Summable (fun n : ℕ => C*(N*(a+Real.log (n : ℝ))/(n : ℝ))^2) := by
  have hc : (fun _ : ℝ => a) =o[atTop] (fun x : ℝ => x^((1:ℝ)/4)) := by
    apply isLittleO_const_left.mpr
    right
    apply (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp [abs_of_nonneg (Real.rpow_nonneg hx _)]
  have hl := hc.add (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4))
  have hinv : (fun x : ℝ => x⁻¹) =O[atTop] (fun x : ℝ => x^(-1:ℝ)) := by
    simpa only [Real.rpow_neg_one] using
      (isBigO_refl (fun x : ℝ => x⁻¹) atTop)
  have hmul : (fun x : ℝ => (a+Real.log x)*x⁻¹) =O[atTop]
      (fun x : ℝ => x^(-(3:ℝ)/4)) := by
    exact Asymptotics.IsBigO.mul_atTop_rpow_of_isBigO_rpow (1/4) (-1) (-3/4) hl.isBigO hinv (by norm_num)
  have hsq := (hmul.const_mul_left N).pow 2 |>.const_mul_left C
  have hcomp := hsq.comp_tendsto (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have heq : (fun n : ℕ => C*(N*(a+Real.log (n : ℝ))/(n : ℝ))^2) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(-(3:ℝ)/2)) := by
    convert hcomp using 1
    · ext n; simp only [Function.comp_def,div_eq_mul_inv]; ring
    · ext n
      simp only [Function.comp_def]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
  exact summable_of_isBigO_nat
    (Real.summable_nat_rpow.mpr (by norm_num : -(3:ℝ)/2 < -1)) heq

lemma ae_eventually_run_diameter_lt_linear {N : ℕ} (hN : 2 ≤ N)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hne : μ nonemptySupport = 1)
    (hs : ∀ᵐ ξ ∂μ, Step.IsSiblingClosed ξ)
    (hm : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hi : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ)
    (x : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂generationEnvironmentLaw μ N, ∀ᶠ n : ℕ in atTop,
      ∀ i j, measurableRepairedInfiniteOffspringRun n (x,ω) i -
        measurableRepairedInfiniteOffspringRun n (x,ω) j < ε*n := by
  let P := generationEnvironmentLaw μ N
  have : IsProbabilityMeasure P := generationEnvironmentLaw_isProbability μ N
  let E : ℕ → Set (GenerationEnvironment N) := fun n => {ω | ∃ i j,
    ε*n ≤ measurableRepairedInfiniteOffspringRun n (x,ω) i -
      measurableRepairedInfiniteOffspringRun n (x,ω) j}
  obtain ⟨C,hC,hbound⟩ := exists_infiniteOffspringRun_diameter_tail_bound μ hb hne hs hm hi
  let a : ℝ := Real.log (N : ℝ)+Real.log ε
  let b : ℕ → ℝ := fun n => C*((N : ℝ)/ε*(a+Real.log (n : ℝ))/(n : ℝ))^2
  have hbSumm : Summable b := summable_logarithmic_diameter_tail C ((N : ℝ)/ε) a
  have hlog : Tendsto (fun n : ℕ => C*((a+Real.log (n : ℝ))/(n : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat a).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop)
    simpa only [add_div,mul_zero,add_zero,Function.comp_def,id_eq] using h.const_mul C
  have htime := hlog.eventually_lt_const (by norm_num : (0:ℝ)<1)
  have hy : ∀ᶠ n : ℕ in atTop, 1 ≤ ε*(n : ℝ) :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop 1)
  have htail : ∀ᶠ n : ℕ in atTop, P (E n) ≤ ENNReal.ofReal (b n) := by
    filter_upwards [htime,hy,eventually_ge_atTop 1] with n hn hyn hn1
    have hnpos : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn1
    have hle : C*(Real.log (N : ℝ)+Real.log (ε*n)) ≤ (n : ℝ) := by
      rw [Real.log_mul hε.ne' hnpos.ne']
      apply le_trans ((div_le_iff₀ hnpos).mp ?_) (by simp : (1 : ℝ)*n ≤ n)
      have heq : C*((a+Real.log (n : ℝ))/(n : ℝ)) =
          (C*(Real.log (N : ℝ)+(Real.log ε+Real.log (n : ℝ))))/(n : ℝ) := by
        dsimp [a]; ring
      rw [← heq]
      exact hn.le
    have h := hbound N hN x (ε*n) hyn n hle
    change P (E n) ≤ _ at h
    convert h using 1
    dsimp [b,a]
    congr 1
    rw [Real.log_mul hε.ne' hnpos.ne']
    field_simp
    ring
  have hsreal : Summable (fun n => P.real (E n)) := by
    apply hbSumm.of_norm_bounded_eventually_nat
    filter_upwards [htail] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    have h := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn
    simpa only [Measure.real,ENNReal.toReal_ofReal (show 0 ≤ b n by dsimp [b]; positivity)] using h
  have hfinite : (∑' n, P (E n)) ≠ ∞ := by
    convert hsreal.tsum_ofReal_ne_top using 1
    congr 1
    ext n
    exact (ofReal_measureReal (μ := P) (s := E n)).symm
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  simpa only [E,Set.mem_ofPred_eq,not_exists,not_le] using hn
end BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
