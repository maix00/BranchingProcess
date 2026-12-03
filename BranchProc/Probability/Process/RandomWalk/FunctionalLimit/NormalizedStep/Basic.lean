/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Topology.UnitInterval
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.Corridor.Core
public import BranchProc.Probability.ConvergenceInDistribution.Portmanteau
public import BranchProc.Probability.Process.Path.Skorokhod.Corridor.Basic

namespace BranchProc

/-!
# A normalized-step functional limit input (Skorokhod `J₁`)

The stable route of the small-deviation theorem takes as input that the
càdlàg step paths normalized by a positive norming sequence converge in
distribution to a limit process.  For a jump limit this is the Skorokhod
`J₁` convergence, whereas a continuous limit may use the uniform path
topology.

The consequences the corridor argument consumes are the scale-generic ones:
strict finite tubes are bounded below by the limit law of the open corridor,
centred strict tubes by the centred open corridor, and weak finite tubes are
bounded above by the limit law of the closed corridor.  The path-space
Portmanteau statements are applied directly here, while the identification
with horizontal-tube events comes from the random-walk path layer.
## Public declarations

Let $X_n(t)=S_{\lfloor nt\rfloor}/a_n$ denote the normalized càdlàg step
path, and suppose $\mathcal L(X_n)\Rightarrow\mathcal L(X)$.

- `measure_skorokhodCorridor_le_liminf_strictTube_of_functionalLimit` and
  `measure_centeredSkorokhodCorridor_le_liminf_strictTube_of_functionalLimit`
  give the open-corridor lower bounds for strict horizontal tubes.
- `limsup_weakTube_le_measure_skorokhodCorridor_of_functionalLimit` gives the
  closed-corridor upper bound for weak tubes.

-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.BranchProc.ProbabilityTheory
open scoped _root_.Topology

@[expose] public section

namespace ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory


/-- A normalized-step functional limit gives the `liminf` bound for strict
tubes with a positive uniform margin. -/
theorem measure_skorokhodCorridor_le_liminf_strictTube_of_functionalLimit
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ) (hscale : ∀ᶠ n in atTop, 0 < scale n)
    (limit : Ω → CadlagPath unitInterval ℝ)
    (hlimit : TendstoInDistribution
      (fun n => normalizedStepCadlagPathIcc scale n)
      atTop limit (fun _ => iidSequenceLaw ν) P)
    {a : ℝ} (ha : 0 < a) (haOne : a < 1) :
    P.map limit (Skorokhod.rangeInOpenInterval (-a) (1 - a)) ≤
      atTop.liminf (fun n : ℕ =>
        iidSequenceLaw ν
          {increment | InOpenHorizontalTube a (scale n) n increment}) := by
  have hcorridor :=
    hlimit.measure_skorokhodCorridor_le_liminf (-a) (1 - a)
  refine hcorridor.trans_eq ?_
  apply liminf_congr
  filter_upwards [eventually_gt_atTop 0, hscale] with n hn hscalePos
  change normalizedStepPathLaw ν scale n
      (Skorokhod.rangeInOpenInterval (-a) (1 - a)) = _
  exact normalizedStepPathLaw_apply_rangeInOpenInterval
    ν scale hn hscalePos ha haOne

/-- A normalized-step functional limit gives the `liminf` bound for centered
strict tubes of every positive width. -/
theorem measure_centeredSkorokhodCorridor_le_liminf_strictTube_of_functionalLimit
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ) (hscale : ∀ᶠ n in atTop, 0 < scale n)
    (limit : Ω → CadlagPath unitInterval ℝ)
    (hlimit : TendstoInDistribution
      (fun n => normalizedStepCadlagPathIcc scale n)
      atTop limit (fun _ => iidSequenceLaw ν) P)
    {width : ℝ} (hwidth : 0 < width) :
    P.map limit
        (Skorokhod.rangeInOpenInterval (-(width / 2)) (width / 2)) ≤
      atTop.liminf (fun n : ℕ =>
        iidSequenceLaw ν
          {increment | InOpenHorizontalTube (1 / 2)
            (width * scale n) n increment}) := by
  have hcorridor := hlimit.measure_skorokhodCorridor_le_liminf
    (-(width / 2)) (width / 2)
  refine hcorridor.trans_eq ?_
  apply liminf_congr
  filter_upwards [eventually_gt_atTop 0, hscale] with n hn hscalePos
  change normalizedStepPathLaw ν scale n
      (Skorokhod.rangeInOpenInterval (-(width / 2)) (width / 2)) = _
  exact normalizedStepPathLaw_apply_centeredOpenInterval
    ν scale hn hscalePos hwidth

/-- A normalized-step functional limit gives the `limsup` bound for weak
tubes through the corresponding closed corridor. -/
theorem limsup_weakTube_le_measure_skorokhodCorridor_of_functionalLimit
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ) (hscale : ∀ᶠ n in atTop, 0 < scale n)
    (limit : Ω → CadlagPath unitInterval ℝ)
    (hlimit : TendstoInDistribution
      (fun n => normalizedStepCadlagPathIcc scale n)
      atTop limit (fun _ => iidSequenceLaw ν) P)
    {a : ℝ} (ha : 0 ≤ a) (haOne : a ≤ 1) :
    atTop.limsup (fun n : ℕ =>
        iidSequenceLaw ν
          {increment | InHorizontalTube a (scale n) n increment}) ≤
      P.map limit (Skorokhod.rangeInClosedInterval (-a) (1 - a)) := by
  have hcorridor :=
    hlimit.limsup_measure_skorokhodCorridor_le (-a) (1 - a)
  refine Eq.trans_le ?_ hcorridor
  apply limsup_congr
  filter_upwards [eventually_gt_atTop 0, hscale] with n hn hscalePos
  change iidSequenceLaw ν
      {increment | InHorizontalTube a (scale n) n increment} =
    normalizedStepPathLaw ν scale n
      (Skorokhod.rangeInClosedInterval (-a) (1 - a))
  symm
  exact normalizedStepPathLaw_apply_rangeInClosedInterval
    ν scale hn hscalePos ha haOne

end ProbabilityTheory.RandomWalk
