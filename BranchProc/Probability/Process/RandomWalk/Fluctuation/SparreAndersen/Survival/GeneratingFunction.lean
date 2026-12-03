/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Algebra.PowerSeries.Exponential
public import BranchProc.Probability.Process.RandomWalk.Fluctuation.SparreAndersen.Survival.Recurrence
import all BranchProc.Probability.Process.RandomWalk.Fluctuation.SparreAndersen.Survival.Lemmas.Recurrence

namespace BranchProc

/-!
# Sparre--Andersen formal ordinary generating function

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.nonnegativeSurvival_generatingFunction`:
  for every probability increment law, $q_n=P(S_1\ge0,\ldots,S_n\ge0)$ and
  $p_n=P(S_n\ge0)$ satisfy the formal identity
  $\sum_{n\ge0}q_nX^n=\exp(\sum_{n\ge1}p_nX^n/n)$.

No moments, continuity or lattice hypotheses are imposed. The theorem uses
native `PowerSeries` and formal exponential substitution. Analytic evaluation
for $|z|<1$ and Tauberian consequences are separate obligations.

M. Bauer, C. Godrèche and J.-M. Luck, *Statistics of persistent events in the
binomial random walk: Will the drunken sailor hit the sober man?*, Journal
of Statistical Physics 96 (1999), 963--1019, DOI 10.1023/A:1004636216365,
Section 2, (2.1)--(2.2), and Appendix A, (A.7)--(A.8). The existing finite
composition proof supplies the coefficients; native formal differential
uniqueness recovers their generating-function identity without an analytic
summation interchange.
-/

@[expose] public section

open _root_.MeasureTheory

namespace ProbabilityTheory.RandomWalk

/-- Formal Sparre--Andersen identity, Bauer--Godrèche--Luck (1999), (2.1),
from the finite coefficient recurrence (2.2). Nonnegative survival pairs
with the nonnegative endpoint event, including possible atoms at zero. -/
theorem nonnegativeSurvival_generatingFunction
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    PowerSeries.mk (fun n ↦ (Measure.pi (fun _ : Fin n => ν)).real
      {z : Fin n → ℝ | ∀ t : Fin (n + 1), 0 ≤ Fin.partialSum z t}) =
    (PowerSeries.exp ℝ).subst (PowerSeries.mk fun n ↦ if n = 0 then 0 else
      (Measure.pi (fun _ : Fin n => ν)).real
        {z : Fin n → ℝ | 0 ≤ Fin.partialSum z (Fin.last n)} / (n : ℝ)) := by
  change PowerSeries.mk (nonnegativeSurvivalProbability ν) =
    (PowerSeries.exp ℝ).subst (PowerSeries.mk fun n ↦ if n = 0 then 0 else
      nonnegativeEndpointProbability ν n / (n : ℝ))
  have hq : nonnegativeSurvivalProbability ν 0 = 1 := by
    simp [nonnegativeSurvivalProbability, Fin.eq_zero, Fin.partialSum_zero]
  apply PowerSeries.mk_eq_exp_subst_of_convolution _ _ hq
  intro n
  have hr0 := nonnegativeEndpointProbability_recurrence ν (Nat.succ_pos n)
  rw [Nat.succ_sub_one] at hr0
  have hr : nonnegativeEndpointProbability ν (n + 1) =
      ((n + 1 : ℕ) : ℝ) * nonnegativeSurvivalProbability ν (n + 1) -
        ∑ k ∈ Finset.range n, nonnegativeSurvivalProbability ν (k + 1) *
          nonnegativeEndpointProbability ν (n + 1 - (k + 1)) := by
    simpa only [Finset.sum_range, Nat.succ_eq_add_one] using hr0
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp only [Nat.sub_zero, hq, one_mul]
  have hs : (∑ k ∈ Finset.range n,
      nonnegativeSurvivalProbability ν (k + 1) *
        nonnegativeEndpointProbability ν (n - (k + 1) + 1)) =
      ∑ k ∈ Finset.range n, nonnegativeSurvivalProbability ν (k + 1) *
        nonnegativeEndpointProbability ν (n + 1 - (k + 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    congr 2
    omega
  rw [hs]
  rw [Nat.cast_add_one] at hr
  linarith

end ProbabilityTheory.RandomWalk

end
