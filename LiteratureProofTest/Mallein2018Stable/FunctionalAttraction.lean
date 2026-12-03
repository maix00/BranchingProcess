/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.FromIncrementLaw

/-!
# Non-Gaussian, non-index-one part of Mallein's functional-limit input

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.FunctionalAttraction.exists_stablePathLimit_of_index_ne_one`:
  for uncentered attraction to a strictly stable μ with α<2 and α≠1,
  constructs the unit-interval stable path law and the full functional
  limit at the original norming, without supplied tightness or moments.

This is a source-assumption regression for the stated subrange of
Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Theorem 2.4, p. 5. It calls the library theorem and is not a separate proof
of Prokhorov's result. The unrestricted α=1 drift and α=2 endpoint are
explicitly NOT covered by this regression. The raw normalizer is not
silently set equal to the printed (1.6)–(1.7) normalizer.
-/

@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.FunctionalAttraction
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

/-- The stated subrange of v2 Theorem 2.4, retaining the original increment
law, stable limit and raw normalization. -/
theorem exists_stablePathLimit_of_index_ne_one
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hStable : IsStrictlyAlphaStable α μ) (hα₂ : α < 2) (hne : α ≠ 1) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
      TendstoInDistribution (RandomWalk.normalizedStepCadlagPathIcc B)
        atTop (id : CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ)
        (fun _ => iidSequenceLaw ν) (P : Measure _) :=
  exists_stableClockProcessLaw_of_stableDomain hDOA hStable hα₂ (Or.inl hne)

end LiteratureProofTest.Mallein2018Stable.FunctionalAttraction

#print axioms LiteratureProofTest.Mallein2018Stable.FunctionalAttraction.exists_stablePathLimit_of_index_ne_one
