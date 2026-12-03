/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Brownian.PathLaw.Skorokhod
public import BranchProc.Probability.Process.Stable.Brownian.Basic
public import BranchProc.Probability.Process.Stable.PathLaw.Basic
public import BranchProc.Probability.Process.Path.Representation.Cadlag
public import BranchProc.Probability.Process.Stable.PathLaw.UnitInterval
import BranchProc.Topology.Cadlag.Skorokhod.Evaluation.Measurable

namespace BranchProc

/-!
# Brownian path laws as stable clock-process laws

Brownian motion on a finite horizon has the stable clock-increment
specification needed by the random-walk functional limit theorem. An
everywhere-continuous selected version uses the direct continuous-path map;
Mathlib's almost-surely continuous Brownian process uses the generic
rational-coordinate realization for càdlàg processes.

## Public declarations

- `IsPreBrownianReal.isStableClockProcessLaw_cadlagunitIntervalPathLaw`:
  a pointwise-continuous Brownian version induces the exponent-two stable
  clock-process law on $D([0,1],\mathbb R)$.
- `IsBrownianReal.isStableClockProcessLaw_cadlagunitIntervalProcessPathLaw`:
  the same law statement holds for Mathlib's almost-surely continuous process
  via its measurable càdlàg realization.
-/

open _root_.MeasureTheory
open scoped _root_.NNReal

@[expose] public section

namespace ProbabilityTheory
open _root_.ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Skorokhod law of a pointwise-continuous pre-Brownian process is the
standard exponent-two stable clock-process law on `[0,1]`. The explicit
pointwise continuity and coordinate measurability hypotheses select a genuine
measurable path-valued realization; Mathlib's `IsBrownianReal` records
continuity only almost surely. -/
theorem IsPreBrownianReal.isStableClockProcessLaw_cadlagunitIntervalPathLaw
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P)
    (hcontinuous : ∀ ω, Continuous (B · ω))
    (hmeasurable : ∀ t, Measurable (B t)) :
    IsStableClockProcessLaw 2 (gaussianReal 0 (1 : ℝ≥0)) unitInterval.clock
      (cadlagunitIntervalPathLaw P B hcontinuous hmeasurable) := by
  let path : Ω → CadlagPath unitInterval ℝ :=
    cadlagunitIntervalPath B hcontinuous
  let pathLaw : Measure (CadlagPath unitInterval ℝ) :=
    cadlagunitIntervalPathLaw P B hcontinuous hmeasurable
  have htime : Monotone unitInterval.toNNReal := fun _ _ hst => hst
  have htimeBot : unitInterval.toNNReal ⊥ = 0 := by
    apply NNReal.coe_injective
    rfl
  have hinterval := BranchProc.ProbabilityTheory.IsPreBrownianReal.hasStableClockIncrements (hB := hB).comp_time
    unitInterval.toNNReal htime htimeBot
  have hclockEq :
      (fun t : unitInterval =>
        ((unitInterval.toNNReal t : ℝ≥0) : ℝ)) = unitInterval.clock := by
    funext t
    rfl
  have hinterval' : HasStableClockIncrements 2
      (gaussianReal 0 (1 : ℝ≥0)) unitInterval.clock
      (fun t ω => B (unitInterval.toNNReal t) ω) P := by
    simpa only [hclockEq] using hinterval
  have hpath : HasLaw path pathLaw P := by
    exact hasLaw_cadlagunitIntervalPath P B hcontinuous hmeasurable
  have hpathEval : ∀ t,
      (fun ω => path ω t) =ᵐ[P]
        (fun ω => B (unitInterval.toNNReal t) ω) := by
    intro t
    exact Filter.Eventually.of_forall fun ω => by
      simp [path, cadlagunitIntervalPath_apply]
  have hstable := hinterval'.law_of_pathMap_ae hpath
    (fun t => Skorokhod.measurable_apply t) hpathEval
  simpa [pathLaw] using hstable

/-- Mathlib's Brownian process, which is continuous only almost surely,
induces the exponent-two stable clock-process law on Skorokhod path space.
The path-valued random variable is obtained from its rational coordinates;
the measurable embedding theorem makes the construction valid after
completion on the exceptional non-càdlàg set. -/
theorem IsBrownianReal.isStableClockProcessLaw_cadlagunitIntervalProcessPathLaw
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    IsStableClockProcessLaw 2 (gaussianReal 0 (1 : ℝ≥0)) unitInterval.clock
      (BranchProc.ProbabilityTheory.IsBrownianReal.isStableLevyProcess (hB := hB).unitIntervalPathLaw :
        Measure (CadlagPath unitInterval ℝ)) := by
  exact BranchProc.ProbabilityTheory.IsBrownianReal.isStableLevyProcess (hB := hB).isStableClockProcessLaw_unitIntervalPathLaw

end ProbabilityTheory

end
