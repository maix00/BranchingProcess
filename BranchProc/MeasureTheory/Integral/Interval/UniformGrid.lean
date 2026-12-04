/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace BranchProc

/-!
# Uniform left sums on the unit interval

## Public declarations

* `MeasureTheory.tendsto_uniformGrid_average`: for continuous real q on
  [0,1], `(1/m) ∑_(j<m) q(j/m) → ∫_[0,1] q`. The integral is native
  Lebesgue integration on `unitInterval`. The projection totalizes m=0
  only; no regularity beyond continuity is required.

The proof uses native adjacent-interval integration and its uniform norm
bound, rather than a second integral or Riemann-sum framework. The result
supplies the continuous-width energy sum in the deterministic partition of
B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 2.6, p.7.
-/

@[expose] public section
namespace MeasureTheory
open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.BigOperators

/-- Uniform left averages converge to the native unit-interval integral. -/
theorem tendsto_uniformGrid_average (q : C(unitInterval, ℝ)) :
    Tendsto (fun m : ℕ =>
      (∑ j ∈ Finset.range m, q (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m))) / m)
      atTop (nhds (∫ t : unitInterval, q t ∂volume)) := by
  let f : ℝ → ℝ := fun x => q (Set.projIcc 0 1 zero_le_one x)
  have hf : Continuous f := q.continuous.comp continuous_projIcc
  have hIntegral : (∫ x in (0 : ℝ)..1, f x) = ∫ t : unitInterval, q t ∂volume := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc f]
    congr 1
    funext t
    simp only [f, Set.projIcc_of_mem zero_le_one t.property]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuous q := CompactSpace.uniformContinuous_of_continuous q.continuous
  obtain ⟨δ, hδ, hmod⟩ := (Metric.uniformContinuous_iff.mp huc) (ε / 2) (half_pos hε)
  have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / m) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℕ)).and (hinv.eventually (gt_mem_nhds hδ)))
  refine ⟨M, ?_⟩
  intro m hm
  obtain ⟨hmpos, hmesh⟩ := hM m hm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hmpos
  let a : ℕ → ℝ := fun j => (j : ℝ) / m
  have hcell (j : ℕ) (hj : j < m) :
      |f (a j) / m - ∫ x in a j..a (j + 1), f x| ≤ (ε / 2) / m := by
    have ha0 : 0 ≤ a j := div_nonneg (Nat.cast_nonneg _) hmR.le
    have hab : a j ≤ a (j + 1) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hmR.le
    have hb1 : a (j + 1) ≤ 1 := (div_le_one hmR).2 (by exact_mod_cast (Nat.succ_le_of_lt hj))
    have hlen : a (j + 1) - a j = 1 / (m : ℝ) := by dsimp [a]; push_cast; ring
    have hbound : ∀ x ∈ Set.uIoc (a j) (a (j + 1)), ‖f x - f (a j)‖ ≤ ε / 2 := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have hx0 : 0 ≤ x := ha0.trans hx.1.le
      have hx1 : x ≤ 1 := hx.2.trans hb1
      have ht0 : a j ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, hab.trans hb1⟩
      have hdist : dist (Set.projIcc 0 1 zero_le_one x)
          (Set.projIcc 0 1 zero_le_one (a j)) < δ := by
        rw [Set.projIcc_of_mem zero_le_one ⟨hx0, hx1⟩, Set.projIcc_of_mem zero_le_one ht0, Subtype.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
        exact (by linarith [hx.2] : x - a j ≤ 1 / (m : ℝ)).trans_lt hmesh
      exact (hmod hdist).le
    have he := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hlen,
      abs_of_nonneg (one_div_nonneg.mpr hmR.le), Real.norm_eq_abs] at he
    simpa only [abs_sub_comm, div_eq_mul_inv, mul_comm, mul_one] using he
  have hsum := Finset.abs_sum_le_sum_abs (fun j : ℕ => f (a j) / m -
    ∫ x in a j..a (j + 1), f x) (Finset.range m)
  have hbound : |(∑ j ∈ Finset.range m, f (a j)) / m -
      ∫ x in (0 : ℝ)..1, f x| ≤ ε / 2 := by
    calc
      _ = |∑ j ∈ Finset.range m, (f (a j) / m - ∫ x in a j..a (j + 1), f x)| := by
        rw [Finset.sum_sub_distrib, Finset.sum_div,
          intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable _ _)]
        simp [a, hmR.ne']
      _ ≤ ∑ j ∈ Finset.range m, |f (a j) / m - ∫ x in a j..a (j + 1), f x| := hsum
      _ ≤ ∑ _j ∈ Finset.range m, (ε / 2) / m :=
        Finset.sum_le_sum fun j hj => hcell j (Finset.mem_range.1 hj)
      _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
  rw [Real.dist_eq]
  change |(∑ j ∈ Finset.range m, f (a j)) / m - ∫ t : unitInterval, q t ∂volume| < ε
  rw [← hIntegral]
  exact hbound.trans_lt (by linarith)

end MeasureTheory
end
