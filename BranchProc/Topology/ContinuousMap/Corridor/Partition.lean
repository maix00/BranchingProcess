/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Topology.ContinuousMap.Corridor
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BranchProc

/-!
# Uniform cells and endpoint cores inside continuous corridors

## Public declarations

* `ContinuousMap.eventually_uniformCorridor_outer_sections` gives
  f(grid_j)−ε≤f(t) and g(t)≤g(grid_j)+ε when dist(t,grid_j)≤2/m,
  for every sufficiently fine grid; no separation or differentiability is needed.

* `ContinuousMap.exists_uniformCorridor_partition_margin`: a strictly
  separated continuous corridor and a compact initial interval inside its
  initial section admit a positive ε₀. Every 0<ε<ε₀ gives, on sufficiently
  fine uniform grids, contained horizontal cells [f(j/m)+ε,g(j/m)−ε],
  an initial core equal to the given interval and later cores of radius ε
  around the boundary midpoint, except for an arbitrary interior terminal
  center. Every source core and next core center lie
  strictly inside the relevant cell; containment holds within distance 2/m
  of its sample time, allowing floor-rounded discrete cut times.

This deterministic result is the cell/core choice in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 2.6, p.7. Initial endpoint margins are retained explicitly; the
midpoint margin alone need not contain the whole initial interval.
-/

@[expose] public section
namespace ContinuousMap
open _root_.Filter _root_.Set
open scoped _root_.Topology

/-- Cells and adjacent endpoint cores can be chosen uniformly inside a
continuous corridor, with arbitrarily small margin and sufficiently fine mesh. -/
theorem exists_uniformCorridor_partition_margin
    (lower upper : C(unitInterval, ℝ)) (hwidth : ∀ t, lower t < upper t)
    {left right terminal : ℝ} (hl : lower ⊥ < left) (hlr : left ≤ right)
    (hu : right < upper ⊥) (htl : lower ⊤ < terminal) (htu : terminal < upper ⊤) :
    ∃ ε₀ > 0, (∀ t, 12 * ε₀ ≤ upper t - lower t) ∧
      ∀ ε, 0 < ε → ε < ε₀ →
      ∀ᶠ m : ℕ in atTop, 0 < m ∧
        let grid := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)
        let center := fun j : ℕ => if j = 0 then (left + right) / 2
          else if j = m then terminal else (lower (grid j) + upper (grid j)) / 2
        let radius := fun j : ℕ => if j = 0 then (right - left) / 2 else ε
        (center 0 - radius 0 = left ∧ center 0 + radius 0 = right) ∧
        (∀ j < m, 0 ≤ radius j ∧ 0 < radius (j + 1) ∧
          lower (grid j) + ε < center j - radius j ∧
          center j + radius j < upper (grid j) - ε ∧
          lower (grid j) + ε < center (j + 1) ∧ center (j + 1) < upper (grid j) - ε) ∧
        (∀ j < m, ∀ t : unitInterval, dist t (grid j) ≤ 2 / (m : ℝ) →
          Icc (lower (grid j) + ε) (upper (grid j) - ε) ⊆ Icc (lower t) (upper t)) := by
  have hwcont : Continuous (fun t : unitInterval => upper t - lower t) :=
    upper.continuous.sub lower.continuous
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn
    (show (Set.univ : Set unitInterval).Nonempty from ⟨⊥, Set.mem_univ _⟩) hwcont.continuousOn
  let w := upper t₀ - lower t₀
  have hw : 0 < w := sub_pos.mpr (hwidth t₀)
  have hmin (t : unitInterval) : w ≤ upper t - lower t := ht₀ (mem_univ t)
  let base := min (left - lower ⊥) (min (upper ⊥ - right) (w / 12))
  let ε₀ := min base (min ((terminal - lower ⊤) / 2) ((upper ⊤ - terminal) / 2))
  have hbase : 0 < base := lt_min (sub_pos.mpr hl)
    (lt_min (sub_pos.mpr hu) (by positivity))
  have he₀ : 0 < ε₀ := lt_min hbase (lt_min (by positivity) (by positivity))
  have hεbase : ε₀ ≤ base := min_le_left _ _
  refine ⟨ε₀, he₀, ?_, ?_⟩
  · intro t
    have hew : ε₀ ≤ w / 12 := hεbase.trans
      ((min_le_right _ _).trans (min_le_right _ _))
    linarith [hmin t]
  intro ε hε he
  have hleft : ε < left - lower ⊥ := he.trans_le (hεbase.trans (min_le_left _ _))
  have hright : ε < upper ⊥ - right :=
    he.trans_le (hεbase.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htleft : 2 * ε < terminal - lower ⊤ := by
    have h := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    change ε < (terminal - lower ⊤) / 2 at h
    linarith
  have htright : 2 * ε < upper ⊤ - terminal := by
    have h := he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    change ε < (upper ⊤ - terminal) / 2 at h
    linarith
  have hwidthε : 12 * ε < w := by
    have h := he.trans_le (hεbase.trans ((min_le_right _ _).trans (min_le_right _ _)))
    change ε < w / 12 at h
    linarith
  let mid : C(unitInterval, ℝ) :=
    ⟨fun t => (lower t + upper t) / 2, (lower.continuous.add upper.continuous).div_const 2⟩
  have hucL : UniformContinuous lower := CompactSpace.uniformContinuous_of_continuous lower.continuous
  have hucU : UniformContinuous upper := CompactSpace.uniformContinuous_of_continuous upper.continuous
  have hucM : UniformContinuous mid := CompactSpace.uniformContinuous_of_continuous mid.continuous
  obtain ⟨δL, hδL, hL⟩ := (Metric.uniformContinuous_iff.mp hucL) ε hε
  obtain ⟨δU, hδU, hU⟩ := (Metric.uniformContinuous_iff.mp hucU) ε hε
  obtain ⟨δM, hδM, hM⟩ := (Metric.uniformContinuous_iff.mp hucM) ε hε
  have hsmall : Tendsto (fun m : ℕ => (2 : ℝ) / m) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    hsmall.eventually (gt_mem_nhds (lt_min hδL (lt_min hδU hδM)))] with m hm₁ hmesh
  have hm : 0 < m := by omega
  refine ⟨hm, ?_⟩
  dsimp only
  let grid := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hwj (j : ℕ) : 12 * ε < upper (grid j) - lower (grid j) :=
    hwidthε.trans_le (hmin _)
  have hnext (j : ℕ) : dist (grid (j + 1)) (grid j) ≤ 1 / (m : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have h := Set.abs_projIcc_sub_projIcc zero_le_one
      (c := ((j + 1 : ℕ) : ℝ) / m) (d := (j : ℝ) / m)
    have heq : ((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m = 1 / (m : ℝ) := by push_cast; ring
    simpa only [grid, heq, abs_of_pos (one_div_pos.mpr hmR)] using h
  refine ⟨⟨by simp; ring, by simp; ring⟩, ?_, ?_⟩
  · intro j hj
    have hmid := hM ((hnext j).trans_lt (by
      have h := hmesh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hi : 1 / (m : ℝ) ≤ 2 / m :=
        div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hmR.le
      exact hi.trans_lt h))
    rw [Real.dist_eq] at hmid
    change |(lower (grid (j + 1)) + upper (grid (j + 1))) / 2 -
      (lower (grid j) + upper (grid j)) / 2| < ε at hmid
    by_cases hj0 : j = 0
    · subst j
      simp only [ite_true, Nat.zero_add, one_ne_zero, ne_of_lt hm₁, ite_false]
      have hgrid : grid 0 = ⊥ := by
        apply Subtype.ext
        simp [grid]
      have hw0 := hwj 0
      rw [hgrid] at hmid hw0
      dsimp only [grid] at hgrid hmid
      rw [hgrid]
      refine ⟨by linarith, hε, ?_, ?_, ?_, ?_⟩
      all_goals linarith [hw0, (abs_lt.mp hmid).1, (abs_lt.mp hmid).2]
    · have hjn : j + 1 ≠ 0 := by omega
      have hjm : j ≠ m := Nat.ne_of_lt hj
      simp only [hj0, hjn, hjm, ite_false]
      by_cases hlast : j + 1 = m
      · simp only [hlast, ite_true]
        have htop : grid (j+1) = ⊤ := by
          apply Subtype.ext
          simp [grid, hlast, hmR.ne']
        have hdist : dist (⊤ : unitInterval) (grid j) < min δL δU := by
          rw [← htop]
          exact (hnext j).trans_lt (lt_of_le_of_lt
            (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hmR.le)
            (hmesh.trans_le (by exact min_le_min_left _ (min_le_left _ _))))
        have hl := hL (hdist.trans_le (min_le_left _ _))
        have hu := hU (hdist.trans_le (min_le_right _ _))
        rw [Real.dist_eq] at hl hu
        refine ⟨hε.le,hε,?_,?_,?_,?_⟩
        all_goals linarith [hwj j, (abs_lt.mp hl).1, (abs_lt.mp hl).2,
          (abs_lt.mp hu).1, (abs_lt.mp hu).2]
      · simp only [hlast, ite_false]
        refine ⟨hε.le, hε, ?_, ?_, ?_, ?_⟩
        all_goals linarith [hwj j, (abs_lt.mp hmid).1, (abs_lt.mp hmid).2]
  · intro j hj t ht x hx
    have hdist := ht.trans_lt hmesh
    have hlow := hL (hdist.trans_le (min_le_left _ _))
    have hupp := hU (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq] at hlow hupp
    exact ⟨by linarith [(abs_lt.mp hlow).2, hx.1],
      by linarith [(abs_lt.mp hupp).1, hx.2]⟩

/-- Uniformly fine sample cells give outer bounds for both continuous boundaries. -/
theorem eventually_uniformCorridor_outer_sections (lower upper : C(unitInterval, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ ∀ j : ℕ, ∀ t : unitInterval,
      dist t (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)) ≤ 2 / (m : ℝ) →
      lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)) - ε ≤ lower t ∧
        upper t ≤ upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)) + ε := by
  obtain ⟨δL, hδL, hL⟩ := (Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous lower.continuous)) ε hε
  obtain ⟨δU, hδU, hU⟩ := (Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous upper.continuous)) ε hε
  have hsmall : Tendsto (fun m : ℕ => (2 : ℝ) / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hsmall.eventually (gt_mem_nhds (lt_min hδL hδU))] with m hm hmesh
  refine ⟨hm, ?_⟩
  intro j t ht
  have hl := hL (lt_of_le_of_lt ht (hmesh.trans_le (min_le_left _ _)))
  have hu := hU (lt_of_le_of_lt ht (hmesh.trans_le (min_le_right _ _)))
  rw [Real.dist_eq] at hl hu
  exact ⟨by linarith [(abs_lt.mp hl).1], by linarith [(abs_lt.mp hu).2]⟩

end ContinuousMap
end
