/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Topology.UnitInterval
public import BranchProc.Probability.ConvergenceInDistribution.Portmanteau
public import BranchProc.Topology.Cadlag.Skorokhod.Corridor.Basic
public import BranchProc.Topology.Cadlag.Skorokhod.Corridor.Endpoint

namespace BranchProc

public section

/-!
# Corridor events for càdlàg stochastic processes

This file applies Portmanteau to uniformly interior corridor events in the
Skorokhod `J₁` path space.

## Public declarations

- `MeasureTheory.TendstoInDistribution.measure_skorokhodCorridor_le_liminf`:
  $\mathbb P(Z\in G)\le\liminf_i\mathbb P(X_i\in G)$ for an open path
  corridor $G$.
- `MeasureTheory.TendstoInDistribution.measure_skorokhodCorridorEndsIn_le_liminf`:
  the same lower bound for a corridor with an open terminal constraint.
- `MeasureTheory.TendstoInDistribution.limsup_measure_skorokhodCorridor_le`:
  $\limsup_i\mathbb P(X_i\in F)\le\mathbb P(Z\in F)$ for a closed
  path corridor $F$.
- `MeasureTheory.TendstoInDistribution.limsup_measure_skorokhodCorridorEndsIn_le`:
  the same upper bound for a corridor with a closed terminal constraint.
-/

open _root_.Filter _root_.MeasureTheory _root_.BranchProc.MeasureTheory
open scoped _root_.Topology

namespace ProbabilityTheory
open _root_.ProbabilityTheory

variable {I Ω' : Type*} {Ω : I → Type*}
  {mΩ : ∀ i, MeasurableSpace (Ω i)}
  {μ : (i : I) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {X : (i : I) → Ω i → CadlagPath unitInterval ℝ}
  {Z : Ω' → CadlagPath unitInterval ℝ}
  {l : Filter I}

/-- Portmanteau lower bound for a positive-margin corridor in Skorokhod
path space. -/
theorem MeasureTheory.TendstoInDistribution.measure_skorokhodCorridor_le_liminf
    (h : TendstoInDistribution X l Z μ μ') (lower upper : ℝ) :
    μ'.map Z (Skorokhod.rangeInOpenInterval lower upper) ≤
      l.liminf (fun i =>
        (μ i).map (X i) (Skorokhod.rangeInOpenInterval lower upper)) :=
  BranchProc.MeasureTheory.TendstoInDistribution.measure_map_le_liminf_of_isOpen (h := h)
    (Skorokhod.isOpen_rangeInOpenInterval lower upper)

/-- Portmanteau lower bound for an open corridor with an open terminal
constraint in Skorokhod path space. -/
theorem MeasureTheory.TendstoInDistribution.measure_skorokhodCorridorEndsIn_le_liminf
    (h : TendstoInDistribution X l Z μ μ')
    (lower upper endpointLower endpointUpper : ℝ) :
    μ'.map Z
        (Skorokhod.rangeInOpenIntervalEndsIn
          lower upper endpointLower endpointUpper) ≤
      l.liminf (fun i =>
        (μ i).map (X i)
          (Skorokhod.rangeInOpenIntervalEndsIn
            lower upper endpointLower endpointUpper)) :=
  BranchProc.MeasureTheory.TendstoInDistribution.measure_map_le_liminf_of_isOpen (h := h)
    (Skorokhod.isOpen_rangeInOpenIntervalEndsIn
      lower upper endpointLower endpointUpper)

/-- Portmanteau upper bound for a closed interval corridor in Skorokhod path
space. -/
theorem MeasureTheory.TendstoInDistribution.limsup_measure_skorokhodCorridor_le
    (h : TendstoInDistribution X l Z μ μ') (lower upper : ℝ) :
    l.limsup (fun i =>
        (μ i).map (X i) (Skorokhod.rangeInClosedInterval lower upper)) ≤
      μ'.map Z (Skorokhod.rangeInClosedInterval lower upper) :=
  BranchProc.MeasureTheory.TendstoInDistribution.limsup_measure_map_le_of_isClosed (h := h)
    (Skorokhod.isClosed_rangeInClosedInterval lower upper)

/-- Portmanteau upper bound for a closed corridor with a closed terminal
constraint in Skorokhod path space. -/
theorem MeasureTheory.TendstoInDistribution.limsup_measure_skorokhodCorridorEndsIn_le
    (h : TendstoInDistribution X l Z μ μ')
    (lower upper endpointLower endpointUpper : ℝ) :
    l.limsup (fun i =>
        (μ i).map (X i)
          (Skorokhod.rangeInClosedIntervalEndsIn
            lower upper endpointLower endpointUpper)) ≤
      μ'.map Z
        (Skorokhod.rangeInClosedIntervalEndsIn
          lower upper endpointLower endpointUpper) :=
  BranchProc.MeasureTheory.TendstoInDistribution.limsup_measure_map_le_of_isClosed (h := h)
    (Skorokhod.isClosed_rangeInClosedIntervalEndsIn
      lower upper endpointLower endpointUpper)

end ProbabilityTheory
