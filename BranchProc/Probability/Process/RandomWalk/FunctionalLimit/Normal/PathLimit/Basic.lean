/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.Convergence
public import BranchProc.Probability.Process.Stable.Brownian.PathLaw
import all BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Normal.Tightness.Basic

namespace BranchProc

/-!
# Functional limits in the normal domain of attraction

The scalar Gaussian-domain assumption supplies finite-dimensional convergence,
and the normal-domain estimates supply `J₁` tightness. The target remains an
explicit Brownian path law with the stable-clock increment specification; this
keeps the functional theorem independent of a particular Brownian construction.
## Public declarations

- `tendsto_normalizedStepPathLaw_of_gaussian` states that if $\nu$ is in the
  centered Gaussian domain of attraction with norming $a_n$, then the laws of
  the normalized càdlàg step paths converge in the Skorokhod $J_1$ topology
  to any given standard Brownian path law.
- `tendsto_normalizedStepPathLaw_of_gaussian_of_brownian` specializes this to
  the path law induced by an `IsBrownianReal` process; in both cases,
  $\mathcal L(S_{\lfloor n\cdot\rfloor}/a_n)\Rightarrow\mathcal L(B)$.

-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.Topology
open scoped _root_.NNReal

@[expose] public section

namespace ProbabilityTheory.RandomWalk.FunctionalLimit.Normal
open _root_.ProbabilityTheory

/-- The centered normal-domain random walk converges in the Skorokhod `J₁`
topology to any standard Brownian path law. The source law may have infinite
variance: tightness follows from the truncated-second-moment estimates, and
the Gaussian domain-of-attraction hypothesis supplies the finite-dimensional
limits. -/
theorem tendsto_normalizedStepPathLaw_of_gaussian
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν (gaussianReal 0 1)
      normalization (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    (hP : IsStableClockProcessLaw 2 (gaussianReal 0 1)
      unitInterval.clock P) :
    Tendsto (fun n : ℕ =>
      (⟨RandomWalk.normalizedStepPathLaw ν normalization n,
        (inferInstance : IsProbabilityMeasure
          (RandomWalk.normalizedStepPathLaw ν normalization n))⟩ :
        ProbabilityMeasure (CadlagPath unitInterval ℝ)))
      atTop (@nhds (ProbabilityMeasure (CadlagPath unitInterval ℝ)) inferInstance
    (⟨P, (inferInstance : IsProbabilityMeasure P)⟩ :
          ProbabilityMeasure (CadlagPath unitInterval ℝ))) := by
  exact RandomWalk.FunctionalLimit.Stable.tendsto_normalizedStepPathLaw_of_zeroCenter_stableDomain_of_tight
    hDOA hP
    (isTightMeasureSet_range_normalizedStepPathLaw_of_gaussian
      hDOA)

/-- Source-level exponent-two functional limit for Mathlib's Brownian
process. The source increments may have infinite variance. The path law is
constructed from rational coordinates and uses only Brownian's almost-sure
continuity, rather than requiring every sample path to be continuous. -/
theorem tendsto_normalizedStepPathLaw_of_gaussian_of_brownian
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν (gaussianReal 0 1)
      normalization (fun _ => 0))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    Tendsto (fun n : ℕ =>
      (⟨RandomWalk.normalizedStepPathLaw ν normalization n,
        (inferInstance : IsProbabilityMeasure
          (RandomWalk.normalizedStepPathLaw ν normalization n))⟩ :
        ProbabilityMeasure (CadlagPath unitInterval ℝ)))
      atTop (@nhds (ProbabilityMeasure (CadlagPath unitInterval ℝ)) inferInstance
        (⟨Process.Path.Cadlag.pathLaw P
            (fun t ω => B (unitInterval.toNNReal t) ω)
            (fun t => hB.toIsPreBrownianReal.aemeasurable
              (unitInterval.toNNReal t)),
          (inferInstance : IsProbabilityMeasure
            (Process.Path.Cadlag.pathLaw P
              (fun t ω => B (unitInterval.toNNReal t) ω)
              (fun t => hB.toIsPreBrownianReal.aemeasurable
                (unitInterval.toNNReal t))))⟩ :
          ProbabilityMeasure (CadlagPath unitInterval ℝ))) := by
  have hStableLaw : IsStableClockProcessLaw 2 (gaussianReal 0 1)
      unitInterval.clock
      (Process.Path.Cadlag.pathLaw P
        (fun t ω => B (unitInterval.toNNReal t) ω)
        (fun t => hB.toIsPreBrownianReal.aemeasurable
          (unitInterval.toNNReal t))) := by
    simpa [IsStableLevyProcess.unitIntervalPathLaw,
      IsLevyProcess.unitIntervalPathLaw, Process.Path.Cadlag.pathLaw] using
      BranchProc.ProbabilityTheory.IsBrownianReal.isStableClockProcessLaw_cadlagunitIntervalProcessPathLaw (hB := hB)
  exact tendsto_normalizedStepPathLaw_of_gaussian hDOA hStableLaw

end ProbabilityTheory.RandomWalk.FunctionalLimit.Normal

end
