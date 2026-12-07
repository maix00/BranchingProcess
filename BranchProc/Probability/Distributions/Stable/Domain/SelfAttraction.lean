/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.Stable.Domain.Attraction
import BranchProc.Probability.Distributions.Stable.Operations.Convolution
import BranchProc.Probability.Sequence.IID.Law
import Mathlib.Probability.IdentDistrib
import all BranchProc.Probability.Distributions.DomainOfAttraction.Basic

/-!
# Strictly stable laws attract themselves

## Public declarations

- `BranchProc.ProbabilityTheory.strictStable_normalized_sum_law`: for a strictly
  α-stable law μ and n > 0, the law of n^(-1/α) times the sum of n independent
  μ variables is exactly μ.
- `BranchProc.ProbabilityTheory.strictStable_self_attraction`: the same identity
  gives zero-centered attraction to μ along n^(1/α), without moment assumptions.

These are direct consequences of strict stability. They separate the limiting
law's own normalization from a different increment law's domain of attraction;
compare B. Mallein, N-Branching random walk with α-stable spine,
arXiv:1503.03762v2, (1.6)–(1.7), p.2.
-/

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Topology

@[expose] public section
namespace BranchProc.ProbabilityTheory

theorem strictStable_normalized_sum_law {α : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : IsStrictlyAlphaStable α μ) {n : ℕ} (hn : 0 < n) :
    (iidSequenceLaw μ).map (fun sequence : ℕ → ℝ =>
      ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, sequence k) = μ := by
  have hp : (n : ℝ)^(1/α) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
  change (iidSequenceLaw μ).map ((fun x : ℝ => ((n : ℝ)^(1/α))⁻¹*x) ∘
    (fun sequence : ℕ → ℝ => ∑ k ∈ Finset.range n, sequence k)) = μ
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    iidSequenceLaw_map_sum_range_eq_convPower, ← h.stableTimeLaw_nat n, stableTimeLaw,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (fun x : ℝ => ((n : ℝ)^(1/α))⁻¹*x) ∘
      (fun x : ℝ => (n : ℝ)^(1/α)*x) = id := by
    funext x
    change ((n : ℝ)^(1/α))⁻¹*((n : ℝ)^(1/α)*x) = x
    rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  rw [he, Measure.map_id]

theorem strictStable_self_attraction {α : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : IsStrictlyAlphaStable α μ) :
    IsInDomainOfAttractionAlong μ μ (fun n => (n : ℝ)^(1/α)) (fun _ => 0) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hm (n : ℕ) : AEMeasurable
      (normalizedIidSum (fun n => (n : ℝ)^(1/α)) (fun _ => 0) n) (iidSequenceLaw μ) :=
    (normalizedIidSum_measurable _ _ n).aemeasurable
  refine ⟨hm, measurable_id.aemeasurable, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply Subtype.ext
  simp only [Measure.map_id]
  have heq : normalizedIidSum (fun n => (n : ℝ)^(1/α)) (fun _ => 0) n =
      (fun sequence : ℕ → ℝ => ((n : ℝ) ^ (1 / α))⁻¹ *
        ∑ k ∈ Finset.range n, sequence k) := by
    funext sequence
    simp [normalizedIidSum]
  rw [heq]
  exact (strictStable_normalized_sum_law h hn).symm

end BranchProc.ProbabilityTheory
