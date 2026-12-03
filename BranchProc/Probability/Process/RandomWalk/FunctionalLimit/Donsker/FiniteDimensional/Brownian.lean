/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Algebra.BigOperators.AdditivePath.Basic
public import BranchProc.Analysis.Asymptotics.Scale.Block.Proportional
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.BrownianMotion.Basic
public import BranchProc.Probability.Process.Brownian.FiniteDimensional.UniformGrid
public import BranchProc.Probability.Sequence.IID.Basic
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Donsker.FiniteDimensional.Basic
import BranchProc.Probability.ConvergenceInDistribution.Basic

namespace BranchProc

/-!
# Random-walk limits on Brownian uniform grids

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.tendstoInDistribution_proportionalBlockEndpoints_brownian`:
  for centered increments with \(\mathbb E X_1^2=1\), the normalized
  endpoints \((S_{j\lfloor rn\rfloor}/\sqrt n)_{j=0}^m\) converge jointly
  in distribution to \((B_{jr})_{j=0}^m\) for each \(r>0\) and finite
  block count \(m\).
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory

open _root_.Asymptotics _root_.BranchProc.Asymptotics

/-- Equal-partition random-walk endpoints converge jointly to Brownian values
at the matching uniform grid. -/
theorem tendstoInDistribution_proportionalBlockEndpoints_brownian
    (nu : Measure ℝ) [IsProbabilityMeasure nu]
    (hcentered : ∫ x, x ∂nu = 0)
    (hsecondMoment : ∫ x, x ^ 2 ∂nu = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : NNReal → Ω → ℝ}
    (hB : IsPreBrownianReal B P)
    {fraction : ℝ} (hfraction : 0 < fraction) (blocks : ℕ) :
    TendstoInDistribution
      (fun n increment (j : Fin (blocks + 1)) =>
        AdditivePath.displacement (j * proportionalBlockLength fraction n) increment /
          Real.sqrt n)
      atTop
      (fun ω => fun j : Fin (blocks + 1) =>
        B (uniformGridTime ⟨fraction, hfraction.le⟩ j) ω)
      (fun _ => iidSequenceLaw nu) P := by
  have h := tendstoInDistribution_proportionalBlockEndpoints nu hcentered
    hsecondMoment hfraction blocks
  exact BranchProc.MeasureTheory.TendstoInDistribution.congr_limit_hasLaw (h := h) (by
    convert BranchProc.ProbabilityTheory.IsPreBrownianReal.hasLaw_uniformGrid_of_standardGaussian (hB := hB) ⟨fraction, hfraction.le⟩ blocks
      using 1
    congr 1)

end ProbabilityTheory.RandomWalk

end
