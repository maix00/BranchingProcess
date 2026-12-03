/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.Cadlag.Skorokhod.Oscillation.DoubleExcursion.Basic
import Mathlib.Topology.MetricSpace.Cauchy

namespace BranchProc

/-!
# Left limits from the double-excursion criterion

## Public declarations

- `BranchProc.Skorokhod.exists_leftLimit_of_doubleExcursionBounds`: in a complete metric
  space, `∀ ε > 0, ∃ δ > 0, HasDoubleExcursionBound f δ ε` implies that `f`
  has a finite left limit at every point of `[0,1]`. No right continuity or
  bounded-range assumption is needed.
- `BranchProc.Skorokhod.isCadlag_of_rightContinuous_of_doubleExcursionBounds`: adding
  right continuity gives a càdlàg path, without assuming it in the modulus.

If values fail to be Cauchy from the left, every left neighbourhood contains
an ordered pair at some fixed positive distance. Choosing two successive
pairs contradicts the double-excursion bound on a sufficiently short interval.
Completeness then gives the left limit. This criterion uses the same modulus
as the existing oscillation-partition API, before càdlàg regularity is known.
-/

@[expose] public section

open _root_.Filter _root_.Set
open scoped _root_.Topology

namespace Skorokhod

private lemma exists_ordered_pair_of_no_leftOscillation
    {E : Type*} [MetricSpace E] {f : unitInterval → E}
    {t : unitInterval} {ε : ℝ} (hε : 0 < ε)
    (hbad : ∀ a < t, ∃ x ∈ Ioo a t, ∃ y ∈ Ioo a t, ε ≤ dist (f x) (f y))
    {a : unitInterval} (ha : a < t) :
    ∃ x ∈ Ioo a t, ∃ y ∈ Ioo a t, x < y ∧ ε ≤ dist (f x) (f y) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hbad a ha
  have hne : x ≠ y := by
    rintro rfl
    simp only [dist_self] at hxy
    exact (not_le_of_gt hε) hxy
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨x, hx, y, hy, h, hxy⟩
  · exact ⟨y, hy, x, hx, h, by simpa only [dist_comm] using hxy⟩

/-- Vanishing double excursions force finite left limits in a complete metric
space. The function need not already be right-continuous or locally bounded. -/
theorem exists_leftLimit_of_doubleExcursionBounds
    {E : Type*} [MetricSpace E] [CompleteSpace E]
    {f : unitInterval → E}
    (hbound : ∀ ε > 0, ∃ δ > 0, HasDoubleExcursionBound f δ ε)
    (t : unitInterval) : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l) := by
  by_cases ht : t = ⊥
  · subst t
    exact ⟨f ⊥, by simp⟩
  have htpos : (0 : ℝ) < t := by
    exact_mod_cast bot_lt_iff_ne_bot.mpr ht
  have : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨⊥, bot_lt_iff_ne_bot.mpr ht⟩
  apply cauchy_map_iff_exists_tendsto.1
  apply Metric.cauchy_iff.2
  refine ⟨inferInstance, fun ε hε => ?_⟩
  have hosc : ∃ a < t, ∀ x ∈ Ioo a t, ∀ y ∈ Ioo a t, dist (f x) (f y) < ε := by
    by_contra hn
    push Not at hn
    obtain ⟨δ, hδ, hb⟩ := hbound (ε / 2) (half_pos hε)
    let a : unitInterval := ⟨max 0 ((t : ℝ) - δ / 2),
      le_max_left _ _, max_le (by norm_num) (by linarith [t.property.2])⟩
    have hat : a < t := by
      change max 0 ((t : ℝ) - δ / 2) < (t : ℝ)
      exact max_lt htpos (by linarith)
    obtain ⟨x, hx, y, hy, hxy, hdist₁⟩ :=
      exists_ordered_pair_of_no_leftOscillation hε hn hat
    obtain ⟨z, hz, w, hw, hzw, hdist₂⟩ :=
      exists_ordered_pair_of_no_leftOscillation hε hn hy.2
    obtain ⟨u, hwu, hut⟩ := exists_between hw.2
    have hspan : dist x u < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos]
      · have hax : max 0 ((t : ℝ) - δ / 2) < (x : ℝ) := hx.1
        have hut' : (u : ℝ) < t := hut
        have hlow := le_max_right 0 ((t : ℝ) - δ / 2)
        linarith
      · exact sub_nonpos.mpr (le_of_lt (hxy.trans (hz.1.trans (hzw.trans hwu))))
    have hsmall := hb x y u hxy (hz.1.trans (hzw.trans hwu))
      (ne_of_lt (hut.trans_le le_top)) hspan
      x y z w le_rfl hxy.le le_rfl hz.1.le hzw.le hwu.le
    have hlarge : ε ≤ min (dist (f x) (f y)) (dist (f z) (f w)) :=
      le_min hdist₁ hdist₂
    linarith
  obtain ⟨a, ha, hosc⟩ := hosc
  refine ⟨f '' Ioo a t, image_mem_map (Ioo_mem_nhdsLT ha), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact hosc x hx y hy

/-- A right-continuous function with vanishing double-excursion modulus is
càdlàg in a complete metric space. -/
theorem isCadlag_of_rightContinuous_of_doubleExcursionBounds
    {E : Type*} [MetricSpace E] [CompleteSpace E]
    {f : unitInterval → E} (hright : IsRightContinuous f)
    (hbound : ∀ ε > 0, ∃ δ > 0, HasDoubleExcursionBound f δ ε) : IsCadlag f :=
  ⟨hright, exists_leftLimit_of_doubleExcursionBounds hbound⟩

end Skorokhod

end
