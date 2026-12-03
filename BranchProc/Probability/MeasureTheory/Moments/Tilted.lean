/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.Probability.Moments.Tilted

namespace BranchProc

/-!
# Cumulants under exponential changes of measure

## Public declarations

* `BranchProc.ProbabilityTheory.cgf_tilted`: for any measure `μ`, arbitrary bias
  `f` and real observation `X`,
  $\operatorname{cgf}_{\mu^f}(X,t)
  =\log\int e^{f+tX}\,d\mu-\log\int e^f\,d\mu$,
  provided the two exponentials are integrable. The base measure need not be
  finite or a probability. No neighborhood of exponential integrability,
  differentiability, branching or survival hypothesis is imposed.

The change of measure uses Mathlib's `Measure.tilted`; its exponential integral
identity is reused directly. For `f=θX`, the right-hand side becomes
`cgf X μ (θ+t) - cgf X μ θ`. This includes the spine increment calculation in
*Branching random walk*, Fudan University lecture notes (Fall 2023), Chapter II,
p. 25, Exercise 5 (author not specified in the supplied copy), and the
exponential change of law in R. Lyons, *A Simple Path to Biggins' Martingale
Convergence for Branching Random Walk* (1997), pp. 217–222 (author version of 20 April 2012),
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf.
-/

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

open _root_.MeasureTheory _root_.Real

/-- The log moment under an arbitrary exponential bias. Only the two
exponential integrals used in the identity must be finite. -/
theorem cgf_tilted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f X : Ω → ℝ} {t : ℝ}
    (hf : Integrable (fun ω => exp (f ω)) μ)
    (hft : Integrable (fun ω => exp (f ω + t * X ω)) μ) :
    cgf X (μ.tilted f) t =
      log (∫ ω, exp (f ω + t * X ω) ∂μ) - log (∫ ω, exp (f ω) ∂μ) := by
  by_cases hμ : μ = 0
  · subst μ
    simp [cgf, mgf]
  have hpos (g : Ω → ℝ) (hg : Integrable (fun ω => exp (g ω)) μ) :
      0 < ∫ ω, exp (g ω) ∂μ := by
    simpa only [mgf, one_mul] using mgf_pos' (X := g) (t := 1) hμ (by simpa using hg)
  rw [cgf, mgf, integral_exp_tilted]
  exact log_div (hpos _ hft).ne' (hpos _ hf).ne'

end ProbabilityTheory
