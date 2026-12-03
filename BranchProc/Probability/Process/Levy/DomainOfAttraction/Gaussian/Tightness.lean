/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Tightness
public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Gaussian.ShortTime
public import BranchProc.Probability.Distributions.Stable.Gaussian.Basic

namespace BranchProc

/-!
# Actual Lévy path tightness at the Gaussian endpoint

## Public declarations

- `BranchProc.ProbabilityTheory.IsLevyProcess.isTightMeasureSet_normalizedPathLaws_of_gaussian_attraction`:
  attraction of the time-one law to `N(0,v)`, `v>0`, implies J₁ tightness of
  the actual normalized Lévy paths. No finite variance of the original law,
  full-prefix positivity or target-tightness premise is imposed.

This is the index-two adapter to the same short-maximum/partition/tightness
assembly as the non-Gaussian case. It does not duplicate that construction.
It supplies the Gaussian endpoint of the functional limit used by
A. A. Mogul'skii, “Small deviations in the sample function space”,
Theorem 4, §5 (1974), DOI:10.1137/1119081.
-/

@[expose] public section

open _root_.MeasureTheory _root_.Set
open scoped _root_.NNReal

namespace ProbabilityTheory.IsLevyProcess
open _root_.ProbabilityTheory

/-- A Gaussian domain of attraction suffices for actual continuous-time J₁
tightness, including infinite-variance increment laws in that domain. -/
theorem isTightMeasureSet_normalizedPathLaws_of_gaussian_attraction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (ν : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {v : ℝ≥0} (hv : v ≠ 0) {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (gaussianReal 0 v)
      normalization (fun _ => 0)) :
    IsTightMeasureSet (Set.range fun n : ℕ =>
      (((h.unitIntervalPathLaw (n : ℝ≥0)).map (Skorokhod.scalePath (normalization n)⁻¹)) :
        Measure (CadlagPath unitInterval ℝ))) :=
  h.isTightMeasureSet_normalizedPathLaws_of_shortMaximum ν ⟨gaussianReal 0 v, inferInstance⟩
    hν (isStrictlyAlphaStable_gaussianReal_zero hv).isAlphaStable hDOA
    (fun _ hε => h.exists_shortMaximum_constants_of_gaussian_attraction ν hν hv hDOA hε)

end ProbabilityTheory.IsLevyProcess

end
