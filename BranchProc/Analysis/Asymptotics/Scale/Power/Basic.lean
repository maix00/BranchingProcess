/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace BranchProc

/-!
# Power normalizations and implicit power balances

## Public declarations

* `BranchProc.Asymptotics.tendsto_rpow_div_of_ratio_limit`: along any filter, if
  `L→+∞`, `H/L^q→t≠0`, and `p<q`, then `L^p/H→0`.
  Exponents are arbitrary real numbers; `H` need not be positive.

* `BranchProc.Asymptotics.tendsto_powerBalance_root`: if θ→∞, w>0 eventually,
  and θ w^α+A w^β=K eventually, with α,β>0 and A≥0, then
  w→0 and θ^(1/α)w→K^(1/α). No continuity of the chosen roots is required.
  This generalizes the inverse-width asymptotic in B. Mallein,
  *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
  Remark 3.2, p.8.

This uses Mathlib's negative-power limit and quotient-limit theorem.
It has no probability, integer-horizon or cubic-scale hypothesis.
-/

@[expose] public section
namespace Asymptotics
open _root_.Asymptotics
open _root_.Filter
open scoped _root_.Topology

set_option backward.isDefEq.respectTransparency false

/-- A normalization comparable to a higher power dominates every lower
power. Only the nonzero ratio limit is required. -/
theorem tendsto_rpow_div_of_ratio_limit {I : Type*} {l : Filter I}
    {L H : I → ℝ} {p q t : ℝ}
    (hL : Tendsto L l atTop)
    (hH : Tendsto (fun i => H i / L i ^ q) l (𝓝 t))
    (ht : t ≠ 0) (hpq : p < q) :
    Tendsto (fun i => L i ^ p / H i) l (𝓝 0) := by
  have hpower := (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).comp hL
  have h := hpower.div hH ht
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with i hi
  change L i ^ (-(q - p)) / (H i / L i ^ q) = L i ^ p / H i
  by_cases hHi : H i = 0
  · simp [hHi]
  · rw [show -(q - p) = p - q by ring, Real.rpow_sub hi]
    field_simp [(Real.rpow_pos_of_pos hi q).ne', hHi]

/-- A positive implicit root has its leading power normalization, with a
nonnegative higher-order correction. The exponents need not be ordered. -/
theorem tendsto_powerBalance_root {I : Type*} {l : Filter I}
    {θ w : I → ℝ} {α β A K : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 ≤ A)
    (hθ : Tendsto θ l atTop) (hw : ∀ᶠ i in l, 0 < w i)
    (hbalance : ∀ᶠ i in l, θ i * (w i)^α + A*(w i)^β = K) :
    Tendsto w l (𝓝 0) ∧
      Tendsto (fun i => (θ i)^(1/α)*w i) l (𝓝 (K^(1/α))) := by
  have hpow : Tendsto (fun i => (w i)^α) l (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop hθ :
      Tendsto (fun i => K/θ i) l (𝓝 0))
    · filter_upwards [hw] with i hi
      exact Real.rpow_nonneg hi.le _
    · filter_upwards [hw,hbalance,hθ.eventually_gt_atTop 0] with i hi hb ht
      apply (le_div_iff₀ ht).2
      have hnon : 0 ≤ A*(w i)^β := mul_nonneg hA (Real.rpow_nonneg hi.le _)
      nlinarith
  have hroot := hpow.rpow_const_nhds_zero (one_div_pos.mpr hα)
  have hrootEq : (fun i => ((w i)^α)^(1/α)) =ᶠ[l] w := by
    filter_upwards [hw] with i hi
    rw [← Real.rpow_mul hi.le,mul_one_div_cancel hα.ne',Real.rpow_one]
  have hwzero : Tendsto w l (𝓝 0) := hroot.congr' hrootEq
  refine ⟨hwzero,?_⟩
  have hsmall := hwzero.rpow_const_nhds_zero hβ
  have hprod : Tendsto (fun i => θ i*(w i)^α) l (𝓝 K) := by
    have h : Tendsto (fun i => K-A*(w i)^β) l (𝓝 (K-A*0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hsmall)
    simp only [mul_zero,sub_zero] at h
    apply h.congr'
    filter_upwards [hbalance] with i hi
    exact sub_eq_iff_eq_add.mpr (by linarith)
  have hnorm := hprod.rpow_const (Or.inr (one_div_pos.mpr hα).le)
  apply hnorm.congr'
  filter_upwards [hw,hθ.eventually_gt_atTop 0] with i hi ht
  rw [Real.mul_rpow ht.le (Real.rpow_nonneg hi.le _),
    ← Real.rpow_mul hi.le,mul_one_div_cancel hα.ne',Real.rpow_one]

end Asymptotics
