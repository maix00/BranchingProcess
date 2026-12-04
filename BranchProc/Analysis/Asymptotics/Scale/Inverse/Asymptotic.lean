/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Analysis.Asymptotics.Scale.Inverse.Basic
public import BranchProc.Analysis.Asymptotics.Scale.Block.Length
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic inversion by the existing discrete threshold inverse

## Public declarations

* `BranchProc.Asymptotics.tendsto_apply_inverseScale_floor_div`: if f_n→∞
  and f_(n+1)/f_n→1, the existing first-threshold inverse of floor(f_n)
  satisfies f_(inverse(n+1))/n→1. The forward sequence need not be monotone.

No second inverse definition is introduced. This is the discrete first-crossing
argument for a large asymptotic inverse, as used for critical scales in
B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Remark 3.2 p.8; it does not identify the literal infimum
over all positive exact solutions in that reference.
-/
@[expose] public section
namespace BranchProc.Asymptotics
open _root_.Filter
open scoped _root_.Topology

/-- Asymptotic first-threshold inversion requires only divergence and vanishing
relative adjacent jumps, rather than monotonicity or continuity. -/
theorem tendsto_apply_inverseScale_floor_div {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop)
    (hstep : Tendsto (fun n => f (n+1)/f n) atTop (𝓝 1)) :
    Tendsto (fun n => f (inverseScale (fun k => ⌊f k⌋₊) (n+1))/n) atTop (𝓝 1) := by
  let L := fun k => ⌊f k⌋₊
  let g := fun n => inverseScale L (n+1)
  have hL : Tendsto L atTop atTop := tendsto_nat_floor_atTop.comp hf
  have hg : Tendsto g atTop atTop :=
    (tendsto_inverseScale_atTop hL).comp (tendsto_add_atTop_nat 1)
  have hpred : Tendsto (fun n => g n-1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hg.eventually_ge_atTop (k+1)] with n hn
    omega
  have htop : Tendsto (fun n => f (g n)/f (g n-1)) atTop (𝓝 1) := by
    apply (hstep.comp hpred).congr'
    filter_upwards [hg.eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply]
    rw [Nat.sub_add_cancel hn]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ),
      (hf.comp hg).eventually_gt_atTop 0] with n hn hfn
    have hreach := inverseScale_spec hL (n+1)
    have hfloor : n ≤ L (g n) := by dsimp [g]; omega
    have hreal : (n : ℝ) ≤ f (g n) :=
      (show (n : ℝ) ≤ (L (g n) : ℝ) by exact_mod_cast hfloor).trans (Nat.floor_le hfn.le)
    exact (one_le_div (by exact_mod_cast hn)).2 hreal
  · filter_upwards [hg.eventually_gt_atTop 0,eventually_gt_atTop (0 : ℕ),
      (hf.comp hpred).eventually_gt_atTop 0,
      (hf.comp hg).eventually_gt_atTop 0] with n hgn hn hfp hfg
    have hfail := scale_pred_inverseScale_add_one_lt (L := L) (by exact hgn)
    have hprev : L (g n-1) < n := by dsimp [g]; omega
    have hprevReal : f (g n-1) < n := Nat.lt_of_floor_lt hprev
    exact div_le_div_of_nonneg_left hfg.le hfp hprevReal.le
