/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import BranchProc.Probability.ConvergenceInDistribution.Portmanteau
public import BranchProc.Topology.ContinuousMap.Corridor

namespace BranchProc

public section

/-!
# Corridor events for continuous stochastic processes

This file supplies the probability layer for deterministic continuous-path
corridors.  In particular, functional convergence in distribution gives the
Portmanteau lower bound for every open horizontal corridor.

## Public declarations

- `MeasureTheory.TendstoInDistribution.measure_horizontalCorridor_le_liminf`:
  for $a<b$, $\mathbb P(\operatorname{range}Z\subset(a,b))\le
  \liminf_i\mathbb P(\operatorname{range}X_i\subset(a,b))$.
- `MeasureTheory.TendstoInDistribution.limsup_measure_horizontalCorridor_le`:
  for nonempty $T$, $\limsup_i\mathbb P(\operatorname{range}X_i\subset[a,b])\le
  \mathbb P(\operatorname{range}Z\subset[a,b])$.
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory _root_.Set
open scoped _root_.Topology

namespace ProbabilityTheory
open _root_.ProbabilityTheory

variable {I T Ω' : Type*} {Ω : I → Type*}
  {mΩ : ∀ i, MeasurableSpace (Ω i)}
  {μ : (i : I) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [TopologicalSpace T] [CompactSpace T]
  [MeasurableSpace C(T, ℝ)]
  [OpensMeasurableSpace C(T, ℝ)] [HasOuterApproxClosed C(T, ℝ)]
  {X : (i : I) → Ω i → C(T, ℝ)} {Z : Ω' → C(T, ℝ)}
  {l : Filter I}

/-- Portmanteau lower bound for the event that an entire continuous path
stays inside a fixed nonempty open interval. -/
theorem MeasureTheory.TendstoInDistribution.measure_horizontalCorridor_le_liminf
    (h : TendstoInDistribution X l Z μ μ')
    {lower upper : ℝ} (hlowerUpper : lower < upper) :
    μ'.map Z (ContinuousMap.rangeInOpenInterval lower upper) ≤
      l.liminf (fun i =>
        (μ i).map (X i) (ContinuousMap.rangeInOpenInterval lower upper)) :=
  BranchProc.MeasureTheory.TendstoInDistribution.measure_map_le_liminf_of_isOpen (h := h)
    (ContinuousMap.isOpen_rangeInOpenInterval hlowerUpper)

/-- Portmanteau upper bound for the event that an entire continuous path
stays inside a fixed closed interval. -/
theorem MeasureTheory.TendstoInDistribution.limsup_measure_horizontalCorridor_le
    [Nonempty T] (h : TendstoInDistribution X l Z μ μ')
    (lower upper : ℝ) :
    l.limsup (fun i =>
        (μ i).map (X i) (ContinuousMap.rangeInClosedInterval lower upper)) ≤
      μ'.map Z (ContinuousMap.rangeInClosedInterval lower upper) :=
  BranchProc.MeasureTheory.TendstoInDistribution.limsup_measure_map_le_of_isClosed (h := h)
    (ContinuousMap.isClosed_rangeInClosedInterval lower upper)

end ProbabilityTheory
