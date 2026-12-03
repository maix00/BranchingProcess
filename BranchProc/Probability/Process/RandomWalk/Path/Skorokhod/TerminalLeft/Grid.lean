/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.TerminalLeft.Basic

namespace BranchProc

/-!
# Completing the terminal-left path to the full discrete grid

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.InClosedCorridorOnGrid.of_terminalLeft_and_last`:
  if the terminal-left path lies with margin ε between two boundaries and
  the last increment has absolute value at most ε times the spatial scale,
  then every positive grid point through the nth step lies in the closed
  corridor. The boundaries need not be continuous or measurable.

This is a deterministic endpoint comparison, not an equality of the two
path events. It accounts for the terminal convention in Mogul'skii (1974),
Theorem 3, and Mallein arXiv:1503.03762v2, Lemma 2.6.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk
open scoped _root_.Topology
set_option backward.isDefEq.respectTransparency false

/-- A protected final increment completes the terminal-left path to all n steps. -/
theorem InClosedCorridorOnGrid.of_terminalLeft_and_last (scale : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (lower upper : ℝ → ℝ) (ε : ℝ) (ξ : ℕ → ℝ)
    (hscale : 0 < scale n)
    (hp : ∀ t : unitInterval,
      lower t + ε < terminalLeftNormalizedStepCadlagPathIcc scale n ξ t ∧
      terminalLeftNormalizedStepCadlagPathIcc scale n ξ t < upper t - ε)
    (hlast : |ξ (n - 1)| ≤ ε * scale n) :
    InClosedCorridorOnGrid scale n lower upper ξ := by
  have hε : 0 ≤ ε := by nlinarith [abs_nonneg (ξ (n - 1))]
  have hbound : |(scale n)⁻¹ * ξ (n - 1)| ≤ ε := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hscale)]
    calc
      _ ≤ (scale n)⁻¹ * (ε * scale n) :=
        mul_le_mul_of_nonneg_left hlast (inv_nonneg.mpr hscale.le)
      _ = ε := by field_simp
  intro k
  dsimp only
  by_cases hk : k.val + 1 = n
  · rw [hk]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [div_self hnR]
    have htop := hp ⊤
    rw [terminalLeftNormalizedStepCadlagPathIcc_apply_top scale hn] at htop
    change lower 1 + ε < (scale n)⁻¹ * AdditivePath.displacement (n - 1) ξ ∧
      (scale n)⁻¹ * AdditivePath.displacement (n - 1) ξ < upper 1 - ε at htop
    have hsum : AdditivePath.displacement n ξ =
        AdditivePath.displacement (n - 1) ξ + ξ (n - 1) := by
      simpa only [Nat.sub_add_cancel hn] using AdditivePath.displacement_succ (n - 1) ξ
    have hs : normalizedStepPath scale n ξ 1 =
        (scale n)⁻¹ * AdditivePath.displacement n ξ := by
      simpa only [div_self hnR] using normalizedStepPath_grid scale hn (k := n) ξ
    rw [hs, hsum, mul_add]
    constructor <;> linarith [(abs_le.mp hbound).1, (abs_le.mp hbound).2]
  · have hkn : k.val + 1 < n := by omega
    let t : unitInterval := ⟨((k.val + 1 : ℕ) : ℝ) / n,
      ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hkn.le)⟩⟩
    have ht : t ≠ ⊤ := by
      intro he
      have hval : (t : ℝ) = 1 := congrArg Subtype.val he
      have hlt : (t : ℝ) < 1 :=
        (div_lt_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hkn)
      linarith
    have hh := hp t
    rw [terminalLeftNormalizedStepCadlagPathIcc_apply_of_ne_top scale n ξ ht] at hh
    change lower (((k.val + 1 : ℕ) : ℝ) / n) + ε <
        normalizedStepPath scale n ξ (((k.val + 1 : ℕ) : ℝ) / n) ∧
      normalizedStepPath scale n ξ (((k.val + 1 : ℕ) : ℝ) / n) <
        upper (((k.val + 1 : ℕ) : ℝ) / n) - ε at hh
    constructor <;> linarith [hh.1, hh.2]

end ProbabilityTheory.RandomWalk
end
