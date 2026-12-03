/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Cadlag.Basic
public import BranchProc.Topology.Order.UnitInterval.Time

namespace BranchProc

/-!
# Càdlàg regularity from bounded time restrictions

## Public declarations

- `BranchProc.IsCadlag.of_unitInterval_restrictions`: a right-continuous function on
  nonnegative real time is càdlàg if each path `u ↦ f((n+1)u)` on `[0,1]`
  is càdlàg. No metric, completeness or vector-space assumption is needed.

A clamped affine clock extends each bounded restriction to the whole time
axis. It agrees with the original path below the corresponding horizon,
which transfers every left limit. Integer horizons form a countable cover.
-/

@[expose] public section

open _root_.Filter _root_.Set
open scoped _root_.Topology _root_.NNReal

/-- Integer bounded horizons suffice to check all finite left limits. -/
theorem IsCadlag.of_unitInterval_restrictions
    {E : Type*} [TopologicalSpace E] {f : ℝ≥0 → E}
    (hright : IsRightContinuous f)
    (hlocal : ∀ n : ℕ, IsCadlag
      (fun u : unitInterval => f ((n + 1 : ℝ≥0) * unitInterval.toNNReal u))) :
    IsCadlag f := by
  refine ⟨hright, fun t => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
  let g (s : ℝ≥0) : unitInterval := ⟨min ((s : ℝ) / (n + 1 : ℝ)) 1,
    le_min (by positivity) (by norm_num), min_le_right _ _⟩
  have hg : Monotone g := by
    intro s u hsu
    change min ((s : ℝ) / (n + 1 : ℝ)) 1 ≤ min ((u : ℝ) / (n + 1 : ℝ)) 1
    gcongr
  have hgc : Continuous g := by
    apply Continuous.subtype_mk
    fun_prop
  have hc := BranchProc.IsCadlag.comp_monotone_continuous (hf := (hlocal n)) hg hgc
  obtain ⟨l, hl⟩ := hc.tendsto_nhdsLT t
  refine ⟨l, hl.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  change f ((n + 1 : ℝ≥0) * unitInterval.toNNReal (g s)) = f s
  congr 1
  apply NNReal.coe_injective
  change (n + 1 : ℝ) * min ((s : ℝ) / (n + 1 : ℝ)) 1 = (s : ℝ)
  rw [min_eq_left ((div_le_one (by positivity)).2 (by
    have hst : (s : ℝ) < t := hs
    linarith))]
  field_simp

end
