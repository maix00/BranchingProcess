/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.StableEndpointLower
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.Partition

namespace BranchProc

/-!
# Stable lower costs for finite moving-corridor partitions

## Public declarations

* `ProbabilityTheory.RandomWalk.SmallDeviation.Marked.exists_partitionLowerBound_of_stableDomain`:
  scalar stable attraction and the vanishing joint-mark tail imply the
  actual moving-event lower bound `exp(∑_(j<m) D_j H_(n,j)/κ(a_n))` for
  every finite contained-cell partition, where each D_j is below its
  horizontal stable rate. Local window probability bounds are derived,
  not assumed. Only eventual positive H_(n,j) and κ(a_n)/H_(n,j)→0 are
  required; no density relative to n or norming monotonicity is imposed.

This is the finite-partition lower estimate in B. Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 2.6, p.7, following (2.10). The same outer threshold is used in
all cells, including the last observation. The continuous choice of
contained cells and the reciprocal-width integral are separate deterministic
steps. The existing endpoint proof and actual-event kernel product are reused.
-/

@[expose] public section
namespace ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open Combinatorics.Sequence
open scoped _root_.Topology _root_.ENNReal _root_.BigOperators

/-- The actual finite moving-event exponential bound follows from scalar
attraction and the original joint-mark tail, without input local rates. -/
theorem exists_partitionLowerBound_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ))
        atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ (m : ℕ) (lower upper center radius rate : ℕ → ℝ),
          (∀ j < m, 0 ≤ radius j ∧ 0 < radius (j + 1) ∧
            lower j < center j - radius j ∧ center j + radius j < upper j ∧
            lower j < center (j + 1) ∧ center (j + 1) < upper j) →
          (∀ j < m, rate j < d * (C / (((upper j - lower j) / 2) ^ α))) →
          ∀ (scale threshold : ℕ → ℝ) (length : ℕ → ℕ → ℕ)
            (allowed : ℕ → ℕ → Set ℝ),
          (∀ n k, MeasurableSet (allowed n k)) →
          Tendsto scale atTop atTop →
          (∀ j < m, ∀ᶠ n in atTop, 0 < length n j) →
          (∀ j < m, Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
            (length n j : ℝ)) atTop (𝓝 0)) →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
            ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
          (∀ᶠ n in atTop, ∀ j < m, ∀ i < length n j,
            Set.Icc (lower j * scale n) (upper j * scale n) ⊆
              allowed n (blockStart (length n) j + (i + 1))) →
          ∀ᶠ n in atTop,
            ∀ x ∈ Set.Icc ((center 0 - radius 0) * scale n) ((center 0 + radius 0) * scale n),
            ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range m,
              rate j * (length n j : ℝ) / stableScaleTime α (ν.map Prod.fst) (scale n))) ≤
              iidSequenceLaw ν (movingCorridorEndpointEvent (allowed n) 0 (threshold n)
                0 (blockStart (length n) m) x
                (Set.Icc ((center m - radius m) * scale n)
                  ((center m + radius m) * scale n))) := by
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hwindow⟩ :=
    exists_endpointLowerRate_of_stableDomain ν hDOA hStable hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro m lower upper center radius rate hcores hrates scale threshold length allowed
    ha hscale hpositive hsmall htail hcell
  have hlocal : ∀ᶠ n in atTop, ∀ j ∈ Finset.range m,
      ∀ x ∈ Set.Icc ((center j - radius j) * scale n) ((center j + radius j) * scale n),
      ENNReal.ofReal (Real.exp (rate j * (length n j : ℝ) /
        stableScaleTime α (ν.map Prod.fst) (scale n))) ≤
        iidSequenceLaw ν (corridorEndpointEvent (lower j * scale n) (upper j * scale n)
          0 (threshold n) (length n j) x
          (Set.Icc ((center (j + 1) - radius (j + 1)) * scale n)
            ((center (j + 1) + radius (j + 1)) * scale n))) := by
    apply (Finset.range m).eventually_all.2
    intro j hj
    have hj' := Finset.mem_range.1 hj
    obtain ⟨hr, hrnext, hl, hu, htl, htu⟩ := hcores j hj'
    exact hwindow (lower j) (upper j) (center j - radius j) (center j + radius j)
      (center (j + 1)) (radius (j + 1)) (rate j) hl (by linarith) hu htl htu hrnext
      (hrates j hj') scale threshold (fun n => length n j) hscale
      (hpositive j hj') (hsmall j hj') htail
  filter_upwards [hlocal, hcell] with n hn hc
  intro x hx
  have hprod := prod_le_measure_movingCorridorEndpointEvent ν (allowed n) (ha n)
    0 (threshold n) (length n) (fun j => lower j * scale n) (fun j => upper j * scale n)
    (fun j => Set.Icc ((center j - radius j) * scale n) ((center j + radius j) * scale n))
    (fun j => ENNReal.ofReal (Real.exp (rate j * (length n j : ℝ) /
      stableScaleTime α (ν.map Prod.fst) (scale n)))) m
    (fun _ _ => measurableSet_Icc) hc (fun j hj => hn j (Finset.mem_range.2 hj)) x hx
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum] at hprod
  exact hprod

end ProbabilityTheory.RandomWalk.SmallDeviation.Marked
end
