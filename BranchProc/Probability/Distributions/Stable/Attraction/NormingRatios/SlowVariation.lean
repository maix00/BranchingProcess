/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.Stable.Attraction.NormingRatios.Tauberian
public import BranchProc.Probability.Distributions.Stable.Attraction.Normal.Normalization
public import BranchProc.Probability.Distributions.Stable.Attraction.Normal.QuadraticTail
public import BranchProc.Probability.Distributions.Stable.Gaussian.Basic

namespace BranchProc

/-!
# Truncated-moment slow variation for every strictly stable attraction limit

## Public declarations

- `BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.isSlowlyVarying_stableSlowVariation_of_strictStable`:
  attraction to a nondegenerate strictly stable law of index `0<α≤2` implies
  slow variation of `L*(x)=x^(α-2) ∫_{[-x,x]} y²ν(dy)`.

Below index two the proof uses the existing tail-Tauberian theorem; at two it
identifies the strictly stable limit as `N(0,v)` and standardizes its variance
before invoking the existing normal-domain truncated-moment result. No finite
increment variance or norming-prefix positivity is imposed. This supplies the
slow-variation input for the inverse scale in A. A. Mogul'skii, “Small deviations
in the sample function space”, Theorem 4, §5, equations (39)--(44),
*Teoriya Veroyatnostei i ee Primeneniya* 19(4) (1974), 755--765;
English translation, *Theory of Probability and Its Applications* 19(4)
(1975), 726--736, DOI:10.1137/1119081.
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory

/-- Stable attraction gives the truncated-moment slow variation used in
Mogul'skii (1974), Theorem 4, including its Gaussian endpoint. -/
theorem IsInDomainOfAttractionAlong.isSlowlyVarying_stableSlowVariation_of_strictStable
    {α : ℝ} {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hlimit : IsStrictlyAlphaStable α μ) {scale center : ℕ → ℝ}
    (h : IsInDomainOfAttractionAlong ν μ scale center) :
    Asymptotics.IsSlowlyVaryingAtTop (stableSlowVariation α ν) := by
  have hα₀ := hlimit.isAlphaStable.alpha_pos
  rcases lt_or_eq_of_le hlimit.isAlphaStable.alpha_le_two with hα₂ | heq
  · exact h.isSlowlyVarying_stableSlowVariation hlimit.isAlphaStable hα₀ hα₂
  · subst α
    obtain ⟨v, hv, hμ⟩ := hlimit.exists_gaussianReal_zero
    have hg : IsInDomainOfAttractionAlong ν (gaussianReal 0 v) scale center := by
      simpa only [hμ] using h
    exact (hg.standardize_gaussian_limit hv).stableSlowVariation_two_isSlowlyVarying_of_gaussian

end ProbabilityTheory

end
