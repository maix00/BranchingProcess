/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Distributions.DomainOfAttraction.Normalization
public import Mathlib.Probability.Distributions.Gaussian.Real

namespace BranchProc

/-!
# Standardizing a Gaussian attraction limit

## Public declarations

- `BranchProc.ProbabilityTheory.IsInDomainOfAttractionAlong.standardize_gaussian_limit`:
  attraction along `Bₙ` to `N(0,v)`, `v>0`, is attraction along `√v Bₙ`
  to `N(0,1)`, with the original deterministic centering unchanged.

Only the variance of the *limit law* occurs; no second moment of the original
increment law is assumed. The proof uses the existing normalization-rescaling
and Mathlib Gaussian pushforward identities, keeping variance and standard
deviation distinct.
-/

@[expose] public section

open _root_.MeasureTheory
open scoped _root_.NNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-- A Gaussian limit with variance `v` is made standard by multiplying the
normalization by `√v`, without requiring positivity of initial normalization values. -/
theorem IsInDomainOfAttractionAlong.standardize_gaussian_limit
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {v : ℝ≥0} (hv : v ≠ 0)
    {scale center : ℕ → ℝ}
    (h : IsInDomainOfAttractionAlong ν (gaussianReal 0 v) scale center) :
    IsInDomainOfAttractionAlong ν (gaussianReal 0 1)
      (fun n => Real.sqrt (v : ℝ) * scale n) center := by
  have hvR : 0 < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hs : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 hvR
  have hvar : NNReal.mk ((Real.sqrt (v : ℝ))⁻¹ ^ 2) (sq_nonneg _) * v = 1 := by
    apply NNReal.eq
    change (Real.sqrt (v : ℝ))⁻¹ ^ 2 * (v : ℝ) = 1
    rw [inv_pow]
    have hsq : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt v.property
    rw [hsq]
    exact inv_mul_cancel₀ hvR.ne'
  have htarget : (gaussianReal 0 v).map
      (fun x : ℝ => (Real.sqrt (v : ℝ))⁻¹ * x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero, hvar]
  simpa only [htarget, inv_inv] using h.rescale (Real.sqrt (v : ℝ))⁻¹ (inv_pos.2 hs)

end ProbabilityTheory

end
