/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

import BranchProc.Probability.ConvergenceInDistribution.Mapping
import BranchProc.Probability.Process.Brownian.AboveStart.FirstWindow.Shift.CenteredFiniteHorizon
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Donsker.Path.FiniteHorizon

namespace BranchProc

/-!
# Donsker convergence after a finite first-window shift

## Internal proof declarations

The finite-horizon continuous-mapping step used by the first-window limit is:

- `BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Conditioned.tendstoInDistribution_centeredFirstWindowShiftFiniteHorizon`:
  for every finite $s$, the law of the centered first-window shift of the
  polygonal walk restricted to $[0,s]$ converges to
  the law of the centered shift of the projected Brownian path.

This is the centered continuous-mapping step corresponding to (3.3) of Erwin Bolthausen,
*On a Functional Central Limit Theorem for Random Walks Conditioned to Stay Positive*, Theorem 3.2, Ann. Probab. 4(3) (1976), 480--485,
DOI 10.1214/aop/1176996098. The centered map is required by the
random-walk block in equation (3.2) and by the limit described on
p. 484; the printed definition of $\Phi_s$ on p. 482 omits this
centering. The argument uses the continuity proof of Lemma 2.5.
-/

section

namespace ProbabilityTheory.RandomWalk.FunctionalLimit.Conditioned
open _root_.ProbabilityTheory

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.NNReal

/-- The centered finite-horizon continuous-mapping step required by
Bolthausen's Theorem 3.2. The integer `m` covers the real horizon `s`. -/
lemma tendstoInDistribution_centeredFirstWindowShiftFiniteHorizon
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcentered : ∫ x, x ∂ν = 0)
    (hsecondMoment : ∫ x, x ^ 2 ∂ν = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P)
    (hcontinuous : ∀ ω, Continuous (B · ω))
    (hmeasurable : ∀ t, Measurable (B t))
    (s : ℝ≥0) (m : ℕ) (hm : 0 < m) (hsm : s ≤ m) :
    TendstoInDistribution
      (fun n increment => centeredFirstWindowShiftFiniteHorizon s
        (restrictPathTo s
          (normalizedLinearContinuousPathUnbounded
            (fun n => Real.sqrt n) n increment)))
      atTop
      (fun ω => centeredFirstWindowShiftFiniteHorizon s
        (restrictPathTo s
          (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hmeasurable ω)))
      (fun _ => iidSequenceLaw ν) P := by
  have hDonsker :=
    RandomWalk.tendstoInDistribution_normalizedLinearContinuousPath_finiteHorizon
      ν hcentered hsecondMoment hB hcontinuous hmeasurable s m hm hsm
  have hcont :
      ∀ᵐ f ∂P.map (fun ω => restrictPathTo s
        (BranchProc.ProbabilityTheory.IsBrownianReal.continuousPathMap (hB := hB) hmeasurable ω)),
        ContinuousAt (centeredFirstWindowShiftFiniteHorizon s) f := by
    convert BranchProc.ProbabilityTheory.IsBrownianReal.ae_continuousAt_centeredFirstWindowShiftFiniteHorizon (hB := hB)
      hmeasurable s using 1
    rw [finiteHorizonPathLaw, Measure.map_map]
    · rfl
    · exact (continuous_restrictPathTo s).measurable
    · exact BranchProc.ProbabilityTheory.IsBrownianReal.measurable_continuousPathMap (hB := hB) hmeasurable
  simpa only [Function.comp_def] using
    BranchProc.MeasureTheory.TendstoInDistribution.measurable_comp_of_continuousAt_ae (h := hDonsker)
      (measurable_centeredFirstWindowShiftFiniteHorizon s) hcont

end ProbabilityTheory.RandomWalk.FunctionalLimit.Conditioned

end
