/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Topology.UnitInterval
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.Core
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.Corridor.Endpoint.Core
public import BranchProc.MeasureTheory.Measure.CadlagPath.Corridor.Weight
public import BranchProc.Probability.ConvergenceInDistribution.Portmanteau

namespace BranchProc

/-!
# Weighted normalized-step functional limits

Portmanteau applies to continuous nonnegative path weights as well as open
events.  The normalized-step adapters below turn that fact into weighted
bounds for discrete killed-walk blocks, retaining endpoint information needed
for core-to-core estimates.
## Public declarations

- The corridor-weight theorems apply Portmanteau to continuous path weights
  supported by open tube and terminal-window events; the corridor-potential
  theorem gives the corresponding full-path weight estimate.
  For a continuous nonnegative path functional \(g\), the Portmanteau bound is
  \[
  \int^-_f \operatorname{ofReal}(g(f))\,
  d(\operatorname{map}(P,X))
  \le\liminf_{n\to\infty}
  \int^-_f \operatorname{ofReal}(g(f))\,
  d(\operatorname{normalizedStepPathLaw}(\nu,\operatorname{scale},n)).
  \]
  For \(0<w\), its centered-corridor specialization is
  \[
  \int^- \operatorname{ofReal}\!\left(
  \operatorname{corridorEndsInWeight}(-w/2,w/2,a_0,a_1,f)\right)
  \,d(\operatorname{normalizedStepPathLaw}(\nu,\operatorname{scale},n))
  \le \operatorname{iidSequenceLaw}(\nu)\!\left\{x:
  \operatorname{InOpenHorizontalTube}(1/2,w a_n,n,x)\land
  \frac{\operatorname{displacement}(n,x)}{a_n}\in(a_0,a_1)\right\},
  \]
  where \(a_n=\operatorname{scale}(n)\).

-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.ENNReal

@[expose] public section

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory


/-- A functional limit theorem transfers a continuous nonnegative path
weight to a `liminf` of its expectations under the normalized random-walk
path laws. -/
private theorem lintegral_map_le_liminf_normalizedStepPathLaw_of_functionalLimit
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ)
    (limit : Ω → CadlagPath unitInterval ℝ)
    (hlimit : TendstoInDistribution
      (fun n => normalizedStepCadlagPathIcc scale n)
      atTop limit (fun _ => iidSequenceLaw ν) P)
    {f : CadlagPath unitInterval ℝ → ℝ}
    (hf : Continuous f) (hfnn : ∀ path, 0 ≤ f path) :
    ∫⁻ path, ENNReal.ofReal (f path) ∂P.map limit ≤
      atTop.liminf (fun n =>
        ∫⁻ path, ENNReal.ofReal (f path) ∂normalizedStepPathLaw ν scale n) := by
  simpa [normalizedStepPathLaw] using
    (MeasureTheory.TendstoInDistribution.lintegral_map_le_liminf_of_continuous_nonneg
      hlimit hf hfnn)

/-- Under the canonical i.i.d. increment law, the cutoff integral for a
normalized step path is bounded by the strict tube event with its prescribed
normalized endpoint interval. -/
theorem lintegral_centeredCorridorEndsInWeight_le_strictTubeEndsIn
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (hscale : 0 < scale n)
    {width endpointLower endpointUpper : ℝ} (hwidth : 0 < width) :
    ∫⁻ path, ENNReal.ofReal
        (Skorokhod.corridorEndsInWeight
          (-(width / 2)) (width / 2) endpointLower endpointUpper path) ∂
          normalizedStepPathLaw ν scale n ≤
      iidSequenceLaw ν {increment |
        InOpenHorizontalTube (1 / 2) (width * scale n) n increment ∧
          AdditivePath.displacement n increment / scale n ∈
            Set.Ioo endpointLower endpointUpper} := by
  calc
    _ ≤ normalizedStepPathLaw ν scale n
        (Skorokhod.rangeInOpenIntervalEndsIn
          (-(width / 2)) (width / 2) endpointLower endpointUpper) :=
      lintegral_corridorEndsInWeight_le_measure
        (normalizedStepPathLaw ν scale n)
        (-(width / 2)) (width / 2) endpointLower endpointUpper
    _ = _ := normalizedStepPathLaw_apply_centeredOpenIntervalEndsIn
      ν scale hn hscale hwidth

/-- For a Donsker limit, the limiting weighted corridor integral is bounded
by the `liminf` of the discrete weighted path integrals. Unlike the event
version, the weight preserves the endpoint mode needed for later kernel
iteration. -/
theorem lintegral_map_corridorEndsInWeight_le_liminf_normalizedStepPathLaw
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ)
    (limit : Ω → CadlagPath unitInterval ℝ)
    (hlimit : TendstoInDistribution
      (fun n => normalizedStepCadlagPathIcc scale n)
      atTop limit (fun _ => iidSequenceLaw ν) P)
    {width endpointLower endpointUpper : ℝ} (_hwidth : 0 < width) :
    ∫⁻ path, ENNReal.ofReal
        (Skorokhod.corridorEndsInWeight
          (-(width / 2)) (width / 2) endpointLower endpointUpper path) ∂
          P.map limit ≤
      atTop.liminf (fun n =>
        ∫⁻ path, ENNReal.ofReal
          (Skorokhod.corridorEndsInWeight
            (-(width / 2)) (width / 2) endpointLower endpointUpper path) ∂
            normalizedStepPathLaw ν scale n) :=
  lintegral_map_le_liminf_normalizedStepPathLaw_of_functionalLimit
    P ν scale limit hlimit
    (Skorokhod.continuous_corridorEndsInWeight _ _ _ _)
    (fun path => Skorokhod.corridorEndsInWeight_nonneg _ _ _ _ path)

/-- The Donsker limit also transfers a corridor weight carrying an arbitrary
continuous nonnegative endpoint potential. This is the test-function form
needed for a positive eigenfunction of the killed transition operator. -/
theorem lintegral_map_corridorPotentialWeight_le_liminf_normalizedStepPathLaw
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ)
    (limit : Ω → CadlagPath unitInterval ℝ)
    (hlimit : TendstoInDistribution
      (fun n => normalizedStepCadlagPathIcc scale n)
      atTop limit (fun _ => iidSequenceLaw ν) P)
    {lower upper : ℝ} {potential : ℝ → ℝ}
    (hpotential : Continuous potential)
    (hpotentialNonneg : ∀ x, 0 ≤ potential x) :
    ∫⁻ path, ENNReal.ofReal
        (Skorokhod.corridorPotentialWeight lower upper potential path) ∂
          P.map limit ≤
      atTop.liminf (fun n =>
        ∫⁻ path, ENNReal.ofReal
          (Skorokhod.corridorPotentialWeight lower upper potential path) ∂
            normalizedStepPathLaw ν scale n) :=
  lintegral_map_le_liminf_normalizedStepPathLaw_of_functionalLimit
    P ν scale limit hlimit
    (Skorokhod.continuous_corridorPotentialWeight lower upper hpotential)
    (Skorokhod.corridorPotentialWeight_nonneg lower upper potential
      hpotentialNonneg)

end ProbabilityTheory.RandomWalk
