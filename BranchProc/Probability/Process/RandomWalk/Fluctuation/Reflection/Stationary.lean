/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import BranchProc.Probability.MeasureTheory.IdentDistrib
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace BranchProc

/-!
# Stationary reflection at zero mean

## Public declarations

* `BranchProc.ProbabilityTheory.RandomWalk.ae_eq_zero_of_stationary_reflection`:
  if `M` and `M'` have the same law, `M' ≥ 0`, `X` is independent of `M'`,
  `E[X] = 0`, `X` is integrable, and `M = max 0 (X + M')`, then `X = 0` a.s.
  No moment of the stationary height or exponential moment of `X` is assumed.

The recursion is the one-sided Lindley reflection; see Lars Nørvang Andersen,
Søren Asmussen, Peter W. Glynn and Mats Pihlsgård, *Lévy Processes with Two-Sided
Reflection*, Lévy Matters V, LNM 2149 (2015), §2,
DOI 10.1007/978-3-319-23138-9_2. The proof here uses equal marginal laws and
native independent-product integration. This is a stationary obstruction,
not a theorem asserting random-walk oscillation or existence of a stationary law.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory
open _root_.MeasureTheory
set_option backward.isDefEq.respectTransparency false

/-- A centered integrable nonzero innovation admits no finite stationary
nonnegative Lindley reflection. Neither stationary height need be integrable. -/
theorem ae_eq_zero_of_stationary_reflection
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X M M' : Ω → ℝ} (hX : Integrable X P) (hmean : (∫ ω, X ω ∂P) = 0)
    (hstationary : IdentDistrib M M' P P) (hindep : X ⟂ᵢ[P] M')
    (hnonneg : ∀ᵐ ω ∂P, 0 ≤ M' ω)
    (hrec : ∀ᵐ ω ∂P, M ω = max 0 (X ω + M' ω)) :
    X =ᵐ[P] 0 := by
  have hdiff : Integrable (fun ω => M ω - M' ω) P := by
    apply hX.abs.mono' (hstationary.aemeasurable_fst.sub
      hstationary.aemeasurable_snd).aestronglyMeasurable
    filter_upwards [hnonneg, hrec] with ω hp he
    change |M ω - M' ω| ≤ |X ω|
    rw [he]
    have hh := abs_max_sub_max_le_max (0 : ℝ) (X ω + M' ω) 0 (M' ω)
    simpa only [sub_self, abs_zero, add_sub_cancel_right,
      max_eq_right hp, max_eq_right (abs_nonneg (X ω))] using hh
  have hzero := BranchProc.ProbabilityTheory.IdentDistrib.integral_sub_eq_zero_of_integrable_sub (h := hstationary) hdiff
  have hle : X ≤ᵐ[P] (fun ω => M ω - M' ω) := by
    filter_upwards [hrec] with ω he
    have := le_max_right (0 : ℝ) (X ω + M' ω)
    rw [he]
    linarith
  have heq : X =ᵐ[P] (fun ω => M ω - M' ω) :=
    (integral_eq_iff_of_ae_le hX hdiff hle).mp (hmean.trans hzero.symm)
  have hadd : ∀ᵐ ω ∂P, M ω = X ω + M' ω := by
    filter_upwards [heq] with ω he
    change X ω = M ω - M' ω at he
    linarith
  let U := fun ω => Real.exp (-M' ω)
  let V := fun ω => Real.exp (-M ω)
  let E := fun ω => Real.exp (-X ω)
  have hUm : AEStronglyMeasurable U P :=
    hstationary.aemeasurable_snd.neg.exp.aestronglyMeasurable
  have hEm : AEStronglyMeasurable E P := hX.aemeasurable.neg.exp.aestronglyMeasurable
  have hUi : Integrable U P := by
    apply (integrable_const (1 : ℝ)).mono' hUm
    filter_upwards [hnonneg] with ω hp
    simpa only [U, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))
  have hEV : IdentDistrib V U P P := by
    simpa only [V, U, Function.comp_def] using
      hstationary.comp (by fun_prop : Measurable (fun x : ℝ => Real.exp (-x)))
  have hVi : Integrable V P := hEV.integrable_iff.mpr hUi
  have hprod : (fun ω => E ω * U ω) =ᵐ[P] V := by
    filter_upwards [hadd] with ω he
    simp only [E, U, V, he, neg_add, Real.exp_add]
  have hEU : E ⟂ᵢ[P] U := by
    exact hindep.comp
      (by fun_prop : Measurable (fun x : ℝ => Real.exp (-x)))
      (by fun_prop : Measurable (fun x : ℝ => Real.exp (-x)))
  have hUne : ¬U =ᵐ[P] 0 := by
    intro he
    have hh : ∀ᵐ ω ∂P, False := he.mono (fun ω hω => (Real.exp_ne_zero _) hω)
    have hz : P Set.univ = 0 := by simpa using ae_iff.mp hh
    simp at hz
  have hEi : Integrable E P :=
    hEU.integrable_left_of_integrable_op (· * ·) 1 (by norm_num)
      (by intro x y; simp [eNorm_mul])
      (hVi.congr hprod.symm) hEm hUm hUne
  have hUpos : 0 < ∫ ω, U ω ∂P := integral_exp_pos hUi
  have hexp : (∫ ω, E ω ∂P) = 1 := by
    have hh := hEU.integral_mul_eq_mul_integral hEm hUm
    have he : (∫ ω, E ω * U ω ∂P) = ∫ ω, U ω ∂P :=
      (integral_congr_ae hprod).trans hEV.integral_eq
    change (∫ ω, E ω * U ω ∂P) = _ at hh
    rw [he] at hh
    nlinarith
  have hnonnegexp : ∀ᵐ ω ∂P, 0 ≤ E ω - 1 + X ω := by
    exact ae_of_all _ (fun ω => by dsimp [E]; linarith [Real.add_one_le_exp (-X ω)])
  have hiexp : Integrable (fun ω => E ω - 1 + X ω) P :=
    (hEi.sub (integrable_const 1)).add hX
  have hiexpzero : (∫ ω, E ω - 1 + X ω ∂P) = 0 := by
    change (∫ ω, (E - (fun _ : Ω => (1 : ℝ))) ω + X ω ∂P) = 0
    rw [integral_add (hEi.sub (integrable_const 1)) hX]
    simp only [Pi.sub_apply]
    rw [integral_sub hEi (integrable_const 1), hexp, hmean]
    simp
  have hh := (integral_eq_zero_iff_of_nonneg_ae hnonnegexp hiexp).mp hiexpzero
  filter_upwards [hh] with ω he
  change Real.exp (-X ω) - 1 + X ω = 0 at he
  change X ω = 0
  by_contra hn
  have ht := Real.add_one_lt_exp (neg_ne_zero.mpr hn)
  linarith

end ProbabilityTheory.RandomWalk
