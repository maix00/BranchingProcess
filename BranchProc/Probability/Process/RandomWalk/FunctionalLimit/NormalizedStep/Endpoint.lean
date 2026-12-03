/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Topology.UnitInterval
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.Corridor.Endpoint.Core
public import BranchProc.Probability.ConvergenceInDistribution.Portmanteau
public import BranchProc.Probability.Process.Path.Skorokhod.Corridor.Basic

namespace BranchProc

/-!
# Normalized-step limits with an endpoint constraint

Portmanteau transfers open or closed path corridors together with matching
terminal intervals to the corresponding finite random-walk events.  The
path-space Portmanteau input is supplied by the process layer; this file only
identifies the normalized-step laws with horizontal-tube events.
## Public declarations

- `measure_centeredSkorokhodCorridorEndsIn_le_liminf_strictTubeEndsIn_of_functionalLimit`
  states
  \(P(\operatorname{limit}\in O)\le\liminf_n
  \mathbb P_\nu(\operatorname{strictTube}_n\land
  \operatorname{endpoint}_n\in(a,b))\), where the limit event is the open
  centered corridor with terminal value in \((a,b)\).
- `limsup_weakTubeEndsIn_le_measure_centeredSkorokhodCorridorEndsIn_of_functionalLimit`
  states the matching closed-set bound
  \(\limsup_n\mathbb P_\nu(\operatorname{weakTube}_n\land
  \operatorname{endpoint}_n\in[a,b])\le
  P(\operatorname{limit}\in C)\), where \(C\) is the closed centered
  corridor with terminal value in \([a,b]\).

-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.Topology

@[expose] public section

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory


/-- A càdlàg functional limit theorem gives the `liminf` bound for a centered
strict tube whose normalized endpoint lies in a prescribed open interval. -/
theorem measure_centeredSkorokhodCorridorEndsIn_le_liminf_strictTubeEndsIn_of_functionalLimit
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ) (hscale : ∀ᶠ n in atTop, 0 < scale n)
    (limit : Ω → CadlagPath unitInterval ℝ)
    (hlimit : TendstoInDistribution
      (fun n => normalizedStepCadlagPathIcc scale n)
      atTop limit (fun _ => iidSequenceLaw ν) P)
    {width endpointLower endpointUpper : ℝ} (hwidth : 0 < width) :
    P.map limit
        (Skorokhod.rangeInOpenIntervalEndsIn
          (-(width / 2)) (width / 2) endpointLower endpointUpper) ≤
      atTop.liminf (fun n : ℕ =>
        iidSequenceLaw ν {increment |
          InOpenHorizontalTube (1 / 2) (width * scale n) n increment ∧
            AdditivePath.displacement n increment / scale n ∈
              Set.Ioo endpointLower endpointUpper}) := by
  have hevent := hlimit.measure_skorokhodCorridorEndsIn_le_liminf
    (-(width / 2)) (width / 2) endpointLower endpointUpper
  refine hevent.trans_eq ?_
  apply liminf_congr
  filter_upwards [eventually_gt_atTop 0, hscale] with n hn hscalePos
  change normalizedStepPathLaw ν scale n
      (Skorokhod.rangeInOpenIntervalEndsIn
        (-(width / 2)) (width / 2) endpointLower endpointUpper) = _
  exact normalizedStepPathLaw_apply_centeredOpenIntervalEndsIn
    ν scale hn hscalePos hwidth

/-- A càdlàg functional limit theorem bounds centered weak tubes with a closed
endpoint constraint from above by the corresponding limit event. -/
theorem limsup_weakTubeEndsIn_le_measure_centeredSkorokhodCorridorEndsIn_of_functionalLimit
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ) (hscale : ∀ᶠ n in atTop, 0 < scale n)
    (limit : Ω → CadlagPath unitInterval ℝ)
    (hlimit : TendstoInDistribution
      (fun n => normalizedStepCadlagPathIcc scale n)
      atTop limit (fun _ => iidSequenceLaw ν) P)
    {width endpointLower endpointUpper : ℝ} (hwidth : 0 ≤ width) :
    atTop.limsup (fun n : ℕ =>
      iidSequenceLaw ν {increment |
        InHorizontalTube (1 / 2) (width * scale n) n increment ∧
          AdditivePath.displacement n increment / scale n ∈
            Set.Icc endpointLower endpointUpper}) ≤
      P.map limit
        (Skorokhod.rangeInClosedIntervalEndsIn
          (-(width / 2)) (width / 2) endpointLower endpointUpper) := by
  have hevent := hlimit.limsup_measure_skorokhodCorridorEndsIn_le
    (-(width / 2)) (width / 2) endpointLower endpointUpper
  refine Eq.trans_le ?_ hevent
  apply limsup_congr
  filter_upwards [eventually_gt_atTop 0, hscale] with n hn hscalePos
  change iidSequenceLaw ν {increment |
      InHorizontalTube (1 / 2) (width * scale n) n increment ∧
        AdditivePath.displacement n increment / scale n ∈
          Set.Icc endpointLower endpointUpper} =
    normalizedStepPathLaw ν scale n
      (Skorokhod.rangeInClosedIntervalEndsIn
        (-(width / 2)) (width / 2) endpointLower endpointUpper)
  symm
  exact normalizedStepPathLaw_apply_centeredClosedIntervalEndsIn
    ν scale hn hscalePos hwidth

end ProbabilityTheory.RandomWalk
