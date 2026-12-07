/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The least positive inverse branch at a singular endpoint

## Public declarations

- `BranchProc.Asymptotics.tendsto_sInf_pos_fiber_zero_of_tendsto_zero_right`:
  if f is continuous on (0,∞) and f(x) → ∞ as x ↓ 0, then
  inf {x > 0 : f(x) = y} → 0 as y → ∞.

The intermediate value theorem supplies a positive root below every fixed
positive cutoff for all sufficiently large levels. No monotonicity or tail
regularity is assumed, and no second inverse object is defined.
-/

open _root_.Filter _root_.Set
open scoped _root_.Topology
@[expose] public section
namespace BranchProc.Asymptotics

theorem tendsto_sInf_pos_fiber_zero_of_tendsto_zero_right {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (ht : Tendsto f (𝓝[>] 0) atTop) :
    Tendsto (fun y : ℝ => sInf {x : ℝ | 0 < x ∧ f x = y}) atTop (𝓝 0) := by
  have hroot (ε : ℝ) (hε : 0 < ε) {y : ℝ} (hy : f ε ≤ y) :
      ∃ x : ℝ, 0 < x ∧ x ≤ ε ∧ f x = y := by
    have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < ε ∧ y ≤ f x := by
      filter_upwards [self_mem_nhdsWithin,
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds hε),
        ht.eventually_ge_atTop y] with x hx hxε hxy
      exact ⟨hx,hxε,hxy⟩
    obtain ⟨x,hx,hxε,hxy⟩ := hsmall.exists
    obtain ⟨z,hz,heq⟩ := intermediate_value_Icc' hxε.le
      (hf.mono (fun z hz => hx.trans_le hz.1)) ⟨hy,hxy⟩
    exact ⟨z,hx.trans_le hz.1,hz.2,heq⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (f 1)] with y hy
    obtain ⟨x,hx,hx1,hxy⟩ := hroot 1 zero_lt_one hy
    exact ha.trans_le (le_csInf ⟨x,hx,hxy⟩ (fun z hz => hz.1.le))
  · intro b hb
    filter_upwards [eventually_ge_atTop (f (b/2))] with y hy
    obtain ⟨x,hx,hxb,hxy⟩ := hroot (b/2) (by positivity) hy
    have hinf : sInf {z : ℝ | 0 < z ∧ f z = y} ≤ x :=
      csInf_le ⟨0,fun z hz => hz.1.le⟩ ⟨hx,hxy⟩
    linarith

end BranchProc.Asymptotics
