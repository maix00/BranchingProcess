/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.NormalizedStep.BlockLimit
public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.Convergence
public import BranchProc.Topology.Cadlag.Skorokhod.Path.Scaling

namespace BranchProc

/-!
# Functional limits for variable-length blocks

The proof calls the general normalized-block path-limit theorem. Only the
base-limit input is specialized here to stable scalar attraction and tightness.
The fixed-horizon path-law limit transfers to variable-length blocks by
combining weak convergence of the base path laws with convergence of the
deterministic normalization ratio. A product with a Dirac law and the
continuous mapping theorem avoid imposing an additive structure on the
Skorokhod `J₁` path space.
## Public declarations

Write $S_m=\sum_{i=0}^{m-1}X_i$ for IID increments of law $\nu$, and
$a_m=\texttt{normalization}(m)$. For
$k_n=\texttt{blockLength}(n)$ and $c_n=\texttt{spatialScale}(n)$,
\[
 \texttt{normalizedStepBlockPathLaw}(\nu,c,k,n)
 =\operatorname{Law}_\nu\!\left(t\mapsto
   \frac{S_{\lfloor tk_n\rfloor}}{c_n}\right).
\]
`tendstoInDistribution_normalizedStepBlockPathLaw_of_baseTightness` proves
\[
 \operatorname{Law}_\nu\!\left(t\mapsto
   \frac{S_{\lfloor tk_n\rfloor}}{c_n}\right)
 \;\Longrightarrow_{J_1}\;
 (\operatorname{scalePath}(r))_*P
\]
when the fixed-horizon laws
$\operatorname{Law}_\nu\!\left(t\mapsto
  \frac{S_{\lfloor mt\rfloor}}{a_m}\right)$ converge to
the stable path law $P$, $k_n\to\infty$, $c_n>0$ and $a_{k_n}>0$ eventually,
and $\frac{a_{k_n}}{c_n}\to r$. The theorem derives the fixed-horizon convergence
from the scalar stable-domain, stable-process-law, and tightness hypotheses in
its Lean type.

-/

@[expose] public section

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.Topology

namespace ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.ProbabilityTheory

variable {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  {α : ℝ} {normalization spatialScale : ℕ → ℝ}
  {blockLength : ℕ → ℕ}
  {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]

/-- A fixed-horizon stable path limit transfers to blocks whose length and
spatial normalization vary with the outer parameter. The path-space
implementation uses weak convergence of measures and the continuous product
of probability measures with a Dirac law, so no vector-space structure is
required on the Skorokhod `J₁` path space. -/
theorem tendstoInDistribution_normalizedStepBlockPathLaw_of_baseTightness
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hP : IsStableClockProcessLaw α μ unitInterval.clock P)
    (htightBase : IsTightMeasureSet
      (Set.range fun n => RandomWalk.normalizedStepPathLaw ν normalization n))
    (hblock : Tendsto blockLength atTop atTop)
    (hscale : ∀ᶠ n in atTop, 0 < spatialScale n)
    (hnorm : ∀ᶠ n in atTop, 0 < normalization (blockLength n))
    {r : ℝ}
    (hratio : Tendsto
      (fun n => normalization (blockLength n) / spatialScale n)
      atTop (nhds r)) :
    TendstoInDistribution
      (RandomWalk.normalizedStepBlockCadlagPathIcc spatialScale blockLength)
      atTop (id : CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ)
      (fun _ => iidSequenceLaw ν)
      (P.map (Skorokhod.scalePath r)) := by
  exact FunctionalLimit.tendstoInDistribution_normalizedStepBlockPathLaw_of_baseLimit
    (tendsto_normalizedStepPathLaw_of_zeroCenter_stableDomain_of_tight hDOA hP htightBase)
    hblock hscale hnorm hratio

end ProbabilityTheory.RandomWalk.FunctionalLimit.Stable

end
