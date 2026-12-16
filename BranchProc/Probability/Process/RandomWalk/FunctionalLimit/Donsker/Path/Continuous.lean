/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.UnitInterval
public import BranchProc.Probability.Process.Path.Scaling.UnitInterval
public import BranchProc.Probability.Process.RandomWalk.Path.Interpolation.Basic
public import BranchProc.Probability.Sequence.IID.Basic
import BranchProc.Order.Interval.RationalCoordinate.UnitInterval
import BranchProc.Probability.ConvergenceInDistribution.ContinuousMap.FiniteDimensional
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Donsker.FiniteDimensional.Rational
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Donsker.Tightness.Path
import BranchProc.Probability.Process.RandomWalk.Path.Interpolation.Core
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.UniformSpace.CompactConvergence
import BranchProc.Topology.Order.UnitInterval.Rational

namespace BranchProc

/-!
# Continuous-path Donsker theorem

Tightness of the polygonal path laws and convergence on the dense family of
rational unit-interval times yield convergence in continuous-path space.

## Public declarations

- `BranchProc.ProbabilityTheory.RandomWalk.tendstoInDistribution_normalizedLinearContinuousPath_brownian`:
  if $\int x\,d\nu=0$, $\int x^2\,d\nu=1$, and $B$ is a measurable,
  continuous pre-Brownian process, the normalized polygonal paths converge
  in law in $C([0,1],\mathbb R)$ to $B$.

This is Donsker's invariance principle, stated as Theorem 4.20 in I. Karatzas
and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed.,
Graduate Texts in Mathematics 113, Springer (1991), DOI
10.1007/978-1-4612-0949-2.
-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory


/-- Donsker's invariance principle for the canonical IID increment law,
with an arbitrary measurable everywhere-continuous realization of the
Brownian finite-dimensional distributions as limit. This is Theorem 4.20 in
I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd
ed., Graduate Texts in Mathematics 113, Springer (1991), DOI
10.1007/978-1-4612-0949-2. -/
theorem tendstoInDistribution_normalizedLinearContinuousPath_brownian
    (nu : Measure ℝ) [IsProbabilityMeasure nu]
    (hcentered : ∫ x, x ∂nu = 0)
    (hsecondMoment : ∫ x, x ^ 2 ∂nu = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : NNReal → Ω → ℝ}
    (hB : IsPreBrownianReal B P)
    (hcontinuous : ∀ ω, Continuous (B · ω))
    (hmeasurable : ∀ t, Measurable (B t)) :
    TendstoInDistribution
      (fun n => normalizedLinearContinuousPathIcc
        (fun n => Real.sqrt n) n)
      atTop (continuousunitIntervalPath B hcontinuous)
      (fun _ => iidSequenceLaw nu) P := by
  let pathLaw : ℕ → ProbabilityMeasure C(unitInterval, ℝ) :=
    fun n => ⟨normalizedLinearPathLaw nu (fun n => Real.sqrt n) n,
      inferInstance⟩
  let brownianLaw : ProbabilityMeasure C(unitInterval, ℝ) :=
    ⟨P.map (continuousunitIntervalPath B hcontinuous), inferInstance⟩
  have htight : IsTightMeasureSet
      {((pathLaw n : ProbabilityMeasure C(unitInterval, ℝ)) :
        Measure C(unitInterval, ℝ)) | n} := by
    simpa only [pathLaw, ProbabilityMeasure.coe_mk, Set.range] using
      isTightMeasureSet_normalizedLinearPathLaw nu
        ⟨hcentered, hsecondMoment⟩
  have hfinite (I : Finset RationalCoordinate.UnitInterval) :
      Tendsto (fun n => (pathLaw n).map
          (ContinuousMap.finiteEvaluation
            (fun q : I => RationalCoordinate.toUnitInterval q))) atTop
        (nhds (brownianLaw.map
          (ContinuousMap.finiteEvaluation
            (fun q : I => RationalCoordinate.toUnitInterval q)))) := by
    have h :=
      (tendstoInDistribution_normalizedLinearPath_rationalFinite_continuousPath
        nu hcentered hsecondMoment hB hcontinuous I).tendsto
    have hsource :
        (fun n => (pathLaw n).map
          (ContinuousMap.finiteEvaluation
            (fun q : I => RationalCoordinate.toUnitInterval q))) =
        (fun n => ⟨Measure.map
          (fun increment q =>
            normalizedLinearContinuousPathIcc (fun n => Real.sqrt n) n
              increment (RationalCoordinate.toUnitInterval q))
          (iidSequenceLaw nu), inferInstance⟩) := by
      funext n
      apply Subtype.ext
      change Measure.map
          (ContinuousMap.finiteEvaluation
            (fun q : I => RationalCoordinate.toUnitInterval q))
          (normalizedLinearPathLaw nu (fun n => Real.sqrt n) n) = _
      rw [normalizedLinearPathLaw, Measure.map_map]
      · rfl
      · exact (ContinuousMap.continuous_finiteEvaluation
          (fun q : I => RationalCoordinate.toUnitInterval q)).measurable
      · exact measurable_normalizedLinearContinuousPathIcc _ _
    have htarget : brownianLaw.map
          (ContinuousMap.finiteEvaluation
            (fun q : I => RationalCoordinate.toUnitInterval q)) =
        ⟨Measure.map
          (ContinuousMap.finiteEvaluation
            (fun q : I => RationalCoordinate.toUnitInterval q) ∘
              continuousunitIntervalPath B hcontinuous) P,
          inferInstance⟩ := by
      apply Subtype.ext
      change Measure.map
          (ContinuousMap.finiteEvaluation
            (fun q : I => RationalCoordinate.toUnitInterval q))
          (P.map (continuousunitIntervalPath B hcontinuous)) = _
      rw [Measure.map_map]
      · exact (ContinuousMap.continuous_finiteEvaluation
          (fun q : I => RationalCoordinate.toUnitInterval q)).measurable
      · exact measurable_continuousunitIntervalPath B hcontinuous hmeasurable
    rw [hsource, htarget]
    exact h
  have hpathLaw : Tendsto pathLaw atTop (nhds brownianLaw) :=
    ContinuousMap.ProbabilityMeasure.tendsto_of_tight_of_finiteEvaluation
      RationalCoordinate.toUnitInterval
      RationalCoordinate.denseRange_toUnitInterval
      pathLaw brownianLaw htight hfinite
  refine ⟨fun n =>
      (measurable_normalizedLinearContinuousPathIcc
        (fun n => Real.sqrt n) n).aemeasurable,
    (measurable_continuousunitIntervalPath B hcontinuous hmeasurable).aemeasurable,
    ?_⟩
  simpa only [pathLaw, brownianLaw, normalizedLinearPathLaw,
    ProbabilityMeasure.coe_mk, Measure.toProbabilityMeasure] using hpathLaw

end ProbabilityTheory.RandomWalk
