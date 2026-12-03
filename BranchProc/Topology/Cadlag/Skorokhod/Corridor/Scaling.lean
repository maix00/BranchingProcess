/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Cadlag.Skorokhod.Corridor.Basic
public import BranchProc.Topology.Cadlag.Skorokhod.Path.Scaling

namespace BranchProc

/-!
# Positive scaling of open and closed path corridors

## Public declarations

- `BranchProc.Skorokhod.mem_rangeInOpenInterval_scalePath_iff`: for `c > 0`,
  `cf ∈ O(l,u) ↔ f ∈ O(l/c,u/c)`, including the uniform interior margin.
- `BranchProc.Skorokhod.mem_rangeInClosedInterval_scalePath_iff`: for `c > 0`,
  `cf ∈ C(l,u) ↔ f ∈ C(l/c,u/c)`.

These deterministic identities do not require zero-start paths or a process law.
-/

@[expose] public section

namespace Skorokhod

/-- Positive scaling divides both boundaries and the uniform interior margin. -/
theorem mem_rangeInOpenInterval_scalePath_iff
    {lower upper scale : ℝ} (hscale : 0 < scale)
    (path : CadlagPath unitInterval ℝ) :
    scalePath scale path ∈ rangeInOpenInterval lower upper ↔
      path ∈ rangeInOpenInterval (lower / scale) (upper / scale) := by
  constructor
  · rintro ⟨margin, hmargin, hpath⟩
    refine ⟨margin / scale, div_pos hmargin hscale, fun t => ?_⟩
    constructor
    · have h' : (lower + margin) / scale ≤ path t :=
        (div_le_iff₀ hscale).2 (by simpa [mul_comm] using (hpath t).1)
      simpa [add_div] using h'
    · have h' : path t ≤ (upper - margin) / scale :=
        (le_div_iff₀ hscale).2 (by simpa [mul_comm] using (hpath t).2)
      simpa [sub_div] using h'
  · rintro ⟨margin, hmargin, hpath⟩
    refine ⟨scale * margin, mul_pos hscale hmargin, fun t => ?_⟩
    constructor
    · have h' := mul_le_mul_of_nonneg_right (hpath t).1 hscale.le
      change lower + scale * margin ≤ scale * path t
      convert h' using 1 <;> field_simp [hscale.ne']
    · have h' := mul_le_mul_of_nonneg_right (hpath t).2 hscale.le
      change scale * path t ≤ upper - scale * margin
      convert h' using 1 <;> field_simp [hscale.ne']

/-- Positive scaling divides both boundaries of a closed corridor. -/
theorem mem_rangeInClosedInterval_scalePath_iff
    {lower upper scale : ℝ} (hscale : 0 < scale)
    (path : CadlagPath unitInterval ℝ) :
    scalePath scale path ∈ rangeInClosedInterval lower upper ↔
      path ∈ rangeInClosedInterval (lower / scale) (upper / scale) := by
  simp only [mem_rangeInClosedInterval_iff, scalePath_apply]
  constructor
  · intro h t
    exact ⟨(div_le_iff₀ hscale).2 (by simpa [mul_comm] using (h t).1),
      (le_div_iff₀ hscale).2 (by simpa [mul_comm] using (h t).2)⟩
  · intro h t
    exact ⟨by simpa [mul_comm] using (div_le_iff₀ hscale).mp (h t).1,
      by simpa [mul_comm] using (le_div_iff₀ hscale).mp (h t).2⟩

end Skorokhod

end
