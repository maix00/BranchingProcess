/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.TerminalLeft.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor

namespace BranchProc

/-!
# Completing the terminal-left path to the full discrete grid

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.eventually_terminalLeft_between_of_closedGrid`:
  continuous closed grid bounds imply strict path bounds after any positive
  enlargement, uniformly in the increments and spatial scales.

- `BranchProc.ProbabilityTheory.RandomWalk.terminalLeftNormalizedStepCadlagPathIcc_exists_nearby_grid`:
  each carried path value is a partial sum at a grid time within distance 1/n.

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

/-- Every terminal-left value is a grid partial sum at distance at most 1/n
from the observation time, including the left limit at the terminal time. -/
theorem terminalLeftNormalizedStepCadlagPathIcc_exists_nearby_grid
    (scale : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (increment : ℕ → ℝ)
    (t : unitInterval) :
    ∃ k : Fin (n + 1),
      |(t : ℝ) - (k : ℝ) / n| ≤ 1 / n ∧
      terminalLeftNormalizedStepCadlagPathIcc scale n increment t =
        (scale n)⁻¹ * AdditivePath.displacement k increment := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases ht : t = ⊤
  · subst t
    refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
    · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      change |1 - ((n - 1 : ℕ) : ℝ) / n| ≤ 1 / n
      rw [hcast]
      have heq : 1 - ((n : ℝ) - 1) / n = 1 / n := by field_simp; ring
      rw [heq, abs_of_pos (one_div_pos.mpr hnR)]
    · exact terminalLeftNormalizedStepCadlagPathIcc_apply_top scale hn increment
  · let k := ⌊(n : ℝ) * (t : ℝ)⌋₊
    have hk : k ≤ n := Nat.floor_le_of_le (by nlinarith [t.property.2])
    refine ⟨⟨k, by omega⟩, ?_, ?_⟩
    · have hnonneg : 0 ≤ (n : ℝ) * (t : ℝ) := mul_nonneg hnR.le t.property.1
      have hlow := Nat.floor_le hnonneg
      have hupp := Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))
      change |(t : ℝ) - (k : ℝ) / n| ≤ 1 / n
      have hkt : (k : ℝ) / n ≤ (t : ℝ) := (div_le_iff₀ hnR).2 (by simpa [k, mul_comm] using hlow)
      rw [abs_of_nonneg (sub_nonneg.mpr hkt)]
      apply (le_div_iff₀ hnR).2
      have hcancel : ((t : ℝ) - (k : ℝ) / n) * n = (n : ℝ) * (t : ℝ) - k := by
        field_simp
      rw [hcancel]
      dsimp [k]
      linarith
    · rw [terminalLeftNormalizedStepCadlagPathIcc_apply_of_ne_top scale n increment ht]
      rfl

/-- Uniform continuity converts every full closed grid constraint into a
strict continuous corridor enlarged by any fixed positive margin. The
conclusion is uniform in the increments and spatial normalization. -/
theorem eventually_terminalLeft_between_of_closedGrid
    (lower upper : C(unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ hn : 0 < n, ∀ (scale : ℕ → ℝ) (increment : ℕ → ℝ),
      (∀ k : Fin (n + 1),
        let t : unitInterval := ⟨(k : ℝ) / n,
          ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            (div_le_one (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (by exact_mod_cast k.is_le)⟩⟩
        lower t ≤ (scale n)⁻¹ * AdditivePath.displacement k increment ∧
          (scale n)⁻¹ * AdditivePath.displacement k increment ≤ upper t) →
      ∀ t : unitInterval,
        lower t - ε < terminalLeftNormalizedStepCadlagPathIcc scale n increment t ∧
        terminalLeftNormalizedStepCadlagPathIcc scale n increment t < upper t + ε := by
  have hucL : UniformContinuous lower := CompactSpace.uniformContinuous_of_continuous lower.continuous
  have hucU : UniformContinuous upper := CompactSpace.uniformContinuous_of_continuous upper.continuous
  obtain ⟨δL, hδL, hL⟩ := (Metric.uniformContinuous_iff.mp hucL) ε hε
  obtain ⟨δU, hδU, hU⟩ := (Metric.uniformContinuous_iff.mp hucU) ε hε
  have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ),
    hinv.eventually (gt_mem_nhds (lt_min hδL hδU))] with n hn hsmall
  refine ⟨hn, ?_⟩
  intro scale increment hgrid t
  obtain ⟨k, hk, hval⟩ := terminalLeftNormalizedStepCadlagPathIcc_exists_nearby_grid scale hn increment t
  let u : unitInterval := ⟨(k : ℝ) / n,
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast k.is_le)⟩⟩
  have hdist : dist t u ≤ 1 / (n : ℝ) := by
    simpa only [Subtype.dist_eq, Real.dist_eq, u] using hk
  have hlow := hL (lt_of_le_of_lt hdist (hsmall.trans_le (min_le_left _ _)))
  have hupp := hU (lt_of_le_of_lt hdist (hsmall.trans_le (min_le_right _ _)))
  have hb := hgrid k
  change lower u ≤ _ ∧ _ ≤ upper u at hb
  rw [hval]
  rw [Real.dist_eq] at hlow hupp
  exact ⟨by linarith [(abs_lt.mp hlow).2], by linarith [(abs_lt.mp hupp).1]⟩

end ProbabilityTheory.RandomWalk
end
